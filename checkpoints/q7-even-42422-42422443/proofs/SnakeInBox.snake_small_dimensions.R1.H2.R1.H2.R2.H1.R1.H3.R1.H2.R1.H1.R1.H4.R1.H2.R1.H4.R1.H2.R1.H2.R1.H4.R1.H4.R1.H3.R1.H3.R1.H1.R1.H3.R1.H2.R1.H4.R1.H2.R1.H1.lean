import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s30364 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3547567) (lf 7969840217733447778360) (lf 90117)) (node (lf 10847144904496058220550) (lf 102258474123292) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 98531217821732469624815622) (lf 1035930176930496570) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909421) (lf 140752723509296) (lf 909421) (lf 909421))) (node (node (lf 1006739467) (lf 3375481) (lf 1006739467) (lf 1006739467)) (node (lf 130304812916909) (lf 1080987063388209180) (lf 130304812916909) (lf 130304812916909)) (node (lf 1062963875027697860) (lf 1135020364117508174) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1974385) (lf 8560081960708442816524) (lf 1974385) (lf 1974385))) (node (node (lf 14161207443) (lf 95666571739182) (lf 14161207443) (lf 14161207443)) (node (lf 12550824083) (lf 9371981911925203976236) (lf 12550824083) (lf 12550824083)) (node (lf 119311441649815) (lf 9371972930014716657754) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781975) (lf 1153018271562596372) (lf 16577781975) (lf 16577781975))) (node (node (lf 1946378253) (lf 15436144742) (lf 1946378253) (lf 1946378253)) (node (lf 4094009373) (lf 14630469684) (lf 4094009373) (lf 4094009373)) (node (lf 15101206689) (lf 1022424877485293588) (lf 15101206689) (lf 15101206689)) (node (lf 3162383) (lf 7969840204539308245024) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335431) (lf 3211601) (lf 1153030368875036732) (lf 1335431)) (node (lf 3825606697) (lf 1035930175722176540) (lf 3825606697) (lf 3825606697)) (node (lf 5973286981) (lf 126457528238156) (lf 5973286981) (lf 5973286981)) (node (lf 1958091) (lf 1022431477373730878) (lf 1958091) (lf 1958091))) (node (node (lf 81000833945388945089052676) (lf 3383707) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 34637770743823) (lf 138546787581980) (lf 34637770743823) (lf 34637770743823)) (node (lf 131405666967695) (lf 138553095848026) (lf 131405666967695) (lf 131405666967695)) (node (lf 132506789224625) (lf 1153003977508569102) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1252047976952643590) (lf 113258623778868) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 16577405095) (lf 8043708253324154880046) (lf 16577405095) (lf 16577405095)) (node (lf 1008925627905540248) (lf 1080987063925211232) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 14020088513050675347516) (lf 7305631311597431685142) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12819112087) (lf 1135024762768031830) (lf 12819112087) (lf 12819112087)) (node (lf 12819325103) (lf 1135026961187029044) (lf 12819325103) (lf 12819325103)) (node (lf 107598678076773038304280644) (lf 1022405086678351898) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293463) (lf 1153035864554209312) (lf 3293463) (lf 3293463)))) (node (node (node (lf 122887) (lf 3539291) (lf 122887) (lf 122887)) (node (lf 3959791659) (lf 963883575726948380) (lf 3959791659) (lf 3959791659)) (node (lf 5302231115) (lf 8486529206778466173004) (lf 5302231115) (lf 5302231115)) (node (lf 7315497005) (lf 1044959922616074328) (lf 7315497005) (lf 7315497005))) (node (node (lf 7600842263877932630150) (lf 229383) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8781505959783715651750) (lf 1008900880973856812) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132505178595529) (lf 16107110512) (lf 132505178595529) (lf 132505178595529)) (node (lf 111830139851395718072385586) (lf 6789077440436839301140) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3825475609) (lf 102263507845178) (lf 3825475609) (lf 3825475609)) (node (lf 8120639513) (lf 8855401021365870575662) (lf 8120639513) (lf 8120639513)) (node (lf 6510190621) (lf 1022407284762116108) (lf 6510190621) (lf 6510190621)) (node (lf 17249067247) (lf 6936714446720102334490) (lf 17249067247) (lf 17249067247))) (node (node (lf 1318945) (lf 125353386246244) (lf 1318945) (lf 1318945)) (node (lf 4094042145) (lf 1144052852273938484) (lf 4094042145) (lf 4094042145)) (node (lf 108203214782563847118798918) (lf 1022424878290599968) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227943) (lf 6789194543922755797030) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1187975) (lf 3359083) (lf 1187975) (lf 1187975)) (node (lf 26941055082509) (lf 17046683676) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 8265105228598277226574) (lf 1679437) (lf 1679437)) (node (lf 8523735143) (lf 1153006176397639692) (lf 8523735143) (lf 8523735143))) (node (node (lf 10805715085) (lf 138547391594524) (lf 10805715085) (lf 10805715085)) (node (lf 132503030849681) (lf 126455380754476) (lf 132503030849681) (lf 132503030849681)) (node (lf 14430134467) (lf 9371954913417183887446) (lf 14430134467) (lf 14430134467)) (node (lf 8389599349) (lf 7969714097152671875092) (lf 8389599349) (lf 8389599349))) (node (node (lf 50031738707979) (lf 1144027563506122757) (lf 50031738707979) (lf 50031738707979)) (node (lf 9224218816401005428890) (lf 1144009971320422446) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2089179) (lf 1022418280012775438) (lf 2089179) (lf 2089179)) (node (lf 3416479) (lf 7010555469509138186272) (lf 3416479) (lf 3416479))) (node (node (lf 8338730055520019054755) (lf 11543085084) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1613893) (lf 12483231802) (lf 1613893) (lf 1613893)) (node (lf 66528037642343) (lf 140752723410980) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211577) (lf 7010609521500759752752) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 155659) (lf 3342661) (lf 1153025970560024632) (lf 155659)) (node (lf 11745419427) (lf 123151745187868) (lf 11745419427) (lf 11745419427)) (node (lf 127008023109831) (lf 9372080998813587701818) (lf 127008023109831) (lf 127008023109831)) (node (lf 892971) (lf 1022425979412856888) (lf 892971) (lf 892971))) (node (node (lf 10403029131) (lf 3473785) (lf 10403029131) (lf 10403029131)) (node (lf 130303739076749) (lf 1035953265466703900) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062962225558880396) (lf 123159664394326) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13577312605488510795824) (lf 1153024868095590412) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1220629) (lf 963865986829303854) (lf 1220629) (lf 1220629)) (node (lf 31339638464533) (lf 927837185984856110) (lf 31339638464533) (lf 31339638464533)) (node (lf 16577650887) (lf 1135026961187274842) (lf 16577650887) (lf 16577650887)) (node (lf 13872496543863466164312) (lf 8560136008302017871892) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2214830101) (lf 16912523388) (lf 2214830101) (lf 2214830101)) (node (lf 68723570810925) (lf 16107044916) (lf 68723570810925) (lf 68723570810925)) (node (lf 141302345441441) (lf 1044959918052671508) (lf 141302345441441) (lf 141302345441441)) (node (lf 3293455) (lf 7674701306558673305632) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335443) (lf 3424599) (lf 1153049060572987452) (lf 1335443)) (node (lf 11879653543) (lf 1144016568389681180) (lf 11879653543) (lf 11879653543)) (node (lf 7047159881) (lf 139651667968076) (lf 7047159881) (lf 7047159881)) (node (lf 1663147) (lf 1022425980218163268) (lf 1663147) (lf 1663147))) (node (node (lf 918813498284261508) (lf 3506559) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 91277957943850287122137102) (lf 7600842279266732589100) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8781587041621250719886) (lf 131956428636256) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8892402629997261095088) (lf 7674566188674247294990) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1237139) (lf 119855693643828) (lf 1237139) (lf 1237139)) (node (lf 16577257623) (lf 9298086850338686091310) (lf 16577257623) (lf 16577257623)) (node (lf 123159866572952) (lf 9371981942711529554020) (lf 123159866572952) (lf 123159866572952)) (node (lf 1153060609606975724) (lf 1153018271696814102) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1564833) (lf 1026943869269082208) (lf 1564833) (lf 1564833)) (node (lf 140200551866543) (lf 1080987063388209204) (lf 140200551866543) (lf 140200551866543)) (node (lf 130307766132901) (lf 1022424877887946778) (lf 130307766132901) (lf 130307766132901)) (node (lf 3244315) (lf 7674593222366639472676) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1171591) (lf 3490145) (lf 1171591) (lf 1171591)) (node (lf 3959775243) (lf 1080977167783411740) (lf 3959775243) (lf 3959775243)) (node (lf 5302214667) (lf 9371981929517390020684) (lf 5302214667) (lf 5302214667)) (node (lf 16175177901) (lf 5903624713299868942348) (lf 16175177901) (lf 16175177901))) (node (node (lf 3288473615) (lf 119852807454727) (lf 3288473615) (lf 3288473615)) (node (lf 8781505959233624260750) (lf 112161729380396) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 132506252353741) (lf 17046683768) (lf 132506252353741) (lf 132506252353741)) (node (lf 2007219) (lf 6789095454835348815892) (lf 2007219) (lf 2007219))) (node (node (lf 10805780631) (lf 13690830855) (lf 10805780631) (lf 10805780631)) (node (lf 34638710399003) (lf 8265123225404600696878) (lf 34638710399003) (lf 34638710399003)) (node (lf 17114603739) (lf 1022424876948422668) (lf 17114603739) (lf 17114603739)) (node (lf 141304359002337) (lf 1153022670011826202) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 6509830169) (lf 126452763656294) (lf 6509830169) (lf 6509830169)) (node (lf 1441185969645944864) (lf 8855355991966666555450) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 135805324288199) (lf 1044959918857977888) (lf 135805324288199) (lf 135805324288199)) (node (lf 3391789) (lf 7969822193439333613606) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1187973) (lf 3285391) (lf 1187973) (lf 1187973)) (node (lf 90673421184014633310388236) (lf 1080981565829988380) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 5167996941) (lf 8265123242996786741326) (lf 5167996941) (lf 5167996941)) (node (lf 8523735087) (lf 7010483400919983849484) (lf 8523735087) (lf 8523735087))) (node (node (lf 14027071633) (lf 94566925893676) (lf 14027071633) (lf 14027071633)) (node (lf 1080961229026328720) (lf 8043744281021662281772) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 981902380672499858) (lf 8855473100950141190230) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8389566517) (lf 6789140490831622602772) (lf 8389566517) (lf 8389566517))) (node (node (lf 14698111123) (lf 14362001415) (lf 14698111123) (lf 14698111123)) (node (lf 4094124077) (lf 927853678659469364) (lf 4094124077) (lf 4094124077)) (node (lf 2089167) (lf 1022431474152505358) (lf 2089167) (lf 2089167)) (node (lf 3178761) (lf 8560081971703559094304) (lf 3178761) (lf 3178761))) (node (node (lf 88253503491431971867082756) (lf 1035922479140667420) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11953940559313576148996) (lf 963872582892437562) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66527500738633) (lf 1022421580158320678) (lf 66527500738633) (lf 66527500738633)) (node (lf 3359035) (lf 7969840213335401267248) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548899) (lf 3260743) (lf 7969930289725995352120) (lf 548899)) (node (lf 1384489) (lf 8053489692) (lf 1384489) (lf 1384489)) (node (lf 8486466157489772093574) (lf 8855365009061525962828) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 811051) (lf 140752723574840) (lf 811051) (lf 811051))) (node (node (lf 11476787339) (lf 3219847) (lf 11476787339) (lf 11476787339)) (node (lf 8707655931444491223180) (lf 1144039658134208540) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12322920481182758551622) (lf 14362280022) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 141303419363537) (lf 1153049057351761932) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 83572884127876) (lf 1026916381478387758) (lf 83572884127876) (lf 83572884127876)) (node (lf 93091568025198314593337364) (lf 8264979110216524578862) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 66526963769431) (lf 8855464099248444571744) (lf 66526963769431) (lf 66526963769431)) (node (lf 1040507) (lf 1153035863748902932) (lf 1040507) (lf 1040507))) (node (node (lf 1946329101) (lf 981902372551442437) (lf 1946329101) (lf 1946329101)) (node (lf 16912982202) (lf 981902372551442484) (lf 16912982202) (lf 16912982202)) (node (lf 827491) (lf 1022407285433204758) (lf 827491) (lf 827491)) (node (lf 3227925) (lf 7674728328156437577760) (lf 3227925) (lf 3227925)))) (node (node (node (lf 106501) (lf 3227993) (lf 1153035866970128452) (lf 106501)) (node (lf 12416524453) (lf 981896874993221660) (lf 12416524453) (lf 12416524453)) (node (lf 15638012103) (lf 8265123241897275113548) (lf 15638012103) (lf 15638012103)) (node (lf 8389533805) (lf 140752723673156) (lf 8389533805) (lf 8389533805))) (node (node (lf 1171471) (lf 8925904924) (lf 1171471) (lf 1171471)) (node (lf 97318524477583) (lf 8264925065921484406828) (lf 97318524477583) (lf 97318524477583)) (node (lf 53331750412361) (lf 126459138850916) (lf 53331750412361) (lf 53331750412361)) (node (lf 974965) (lf 6936768483318561112078) (lf 974965) (lf 974965))) (node (node (lf 1253401) (lf 131950321729588) (lf 1253401) (lf 1253401)) (node (lf 1107986675349635222) (lf 123156980039726) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1126020317460381850) (lf 1144040757646000230) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1139548161054703804) (lf 1153049058022850582) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 12819062927) (lf 1135030260326170720) (lf 12819062927) (lf 12819062927)) (node (lf 4228358201) (lf 1080989262411497524) (lf 4228358201) (lf 4228358201)) (node (lf 134706081079461) (lf 1044959918455324698) (lf 134706081079461) (lf 134706081079461)) (node (lf 3277089) (lf 7010555471708161441828) (lf 3277089) (lf 3277089)))) (node (node (node (lf 139271) (lf 3424613) (lf 139271) (lf 139271)) (node (lf 11611234443) (lf 14362001436) (lf 11611234443) (lf 11611234443)) (node (lf 14698520779) (lf 123159127523406) (lf 14698520779) (lf 14698520779)) (node (lf 16980484301) (lf 7010429357724455305228) (lf 16980484301) (lf 16980484301))) (node (node (lf 5435957261) (lf 126450682527751) (lf 5435957261) (lf 5435957261)) (node (lf 3288719401) (lf 113261241024556) (lf 3288719401) (lf 3288719401)) (node (lf 8265082710607389065360) (lf 8855419057754612645974) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2056419) (lf 1153006176934510612) (lf 2056419) (lf 2056419))) (node (node (lf 12416393365) (lf 1080976069815566412) (lf 12416393365) (lf 12416393365)) (node (lf 94905178115550791936065562) (lf 9298140893534214635566) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1843415) (lf 1044959917515800588) (lf 1843415) (lf 1843415)) (node (lf 141304291885280) (lf 6936714450018637217824) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 15100813457) (lf 131950456012912) (lf 15100813457) (lf 15100813457)) (node (lf 4765294659) (lf 9298086856935755857978) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266394310) (lf 1022420480512458788) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3359023) (lf 1153049059096592422) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1253521) (lf 3457393) (lf 1253521) (lf 1253521)) (node (lf 97318390292645) (lf 1026940568519524380) (lf 97318390292645) (lf 97318390292645)) (node (lf 5167947789) (lf 8412724217184495861838) (lf 5167947789) (lf 5167947789)) (node (lf 16175194319) (lf 1153009474932572172) (lf 16175194319) (lf 16175194319))) (node (node (lf 1812111379) (lf 1008900883457245228) (lf 1812111379) (lf 1812111379)) (node (lf 3959857203) (lf 8265123224305089069100) (lf 3959857203) (lf 3959857203)) (node (lf 12618104419557713788998) (lf 9372081014206750490710) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8523817079) (lf 6494001592850987663380) (lf 8523817079) (lf 8523817079))) (node (node (lf 981886983751221386) (lf 14630469639) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 33539064504349) (lf 1035940071326974004) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510288929) (lf 1022399588717477908) (lf 6510288929) (lf 6510288929)) (node (lf 3293449) (lf 7231952427191074488352) (lf 3293449) (lf 3293449))) (node (node (lf 774711505958748292) (lf 1144008871808172060) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8412634141899923931268) (lf 9298140900131284402234) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132506789404901) (lf 1022418282294476848) (lf 132506789404901) (lf 132506789404901)) (node (lf 3506491) (lf 7969849220534656024624) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335429) (lf 3408207) (lf 1153049060304551992) (lf 1335429)) (node (lf 7046766631) (lf 927843783054671900) (lf 7046766631) (lf 7046766631)) (node (lf 5436416071) (lf 117661435084876) (lf 5436416071) (lf 5436416071)) (node (lf 1941731) (lf 1044959920737026108) (lf 1941731) (lf 1941731))) (node (node (lf 7453250302387237781643) (lf 3441021) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1433647) (lf 1144040757645852700) (lf 1433647) (lf 1433647)) (node (lf 114912858300559) (lf 125358956118106) (lf 114912858300559) (lf 114912858300559)) (node (lf 141303419347153) (lf 5903633721598635327502) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1237015) (lf 1135002772535476270) (lf 1237015) (lf 1237015)) (node (lf 12819308711) (lf 8043699246124900122670) (lf 12819308711) (lf 12819308711)) (node (lf 12691792317210438467608) (lf 8855473106447699329120) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2089211) (lf 6493974572352735019030) (lf 2089211) (lf 2089211))) (node (node (lf 10805797007) (lf 1008923973201428566) (lf 10805797007) (lf 10805797007)) (node (lf 4228341807) (lf 1135024762163740724) (lf 4228341807) (lf 4228341807)) (node (lf 1859779) (lf 1022425977131155478) (lf 1859779) (lf 1859779)) (node (lf 3162391) (lf 8560181050895361425440) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1155205) (lf 3391835) (lf 1153049061244076102) (lf 1155205)) (node (lf 15637881001) (lf 1080976068271767580) (lf 15637881001) (lf 15637881001)) (node (lf 14564335817) (lf 8412724216084984234060) (lf 14564335817) (lf 14564335817)) (node (lf 7315693645) (lf 140752723689542) (lf 7315693645) (lf 7315693645))) (node (node (lf 9961593105863934074886) (lf 112155286536199) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 96218744414351) (lf 837764092583641132) (lf 96218744414351) (lf 96218744414351)) (node (lf 101553901350691461164236816) (lf 139653278580836) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 974931) (lf 1153024868229808142) (lf 974931) (lf 974931))) (node (node (lf 5972893719) (lf 12483338298) (lf 5972893719) (lf 5972893719)) (node (lf 3825639449) (lf 138550143057966) (lf 3825639449) (lf 3825639449)) (node (lf 8389353549) (lf 1022398488668962828) (lf 8389353549) (lf 8389353549)) (node (lf 1720444884832141374) (lf 7231844337501482516506) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1237135) (lf 1035953267547095140) (lf 1237135) (lf 1237135)) (node (lf 4228325409) (lf 126451891093556) (lf 4228325409) (lf 4228325409)) (node (lf 8707908163813707907236) (lf 1022413883174158368) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3260709) (lf 7969840206738331500580) (lf 3260709) (lf 3260709)))) (node (node (node (lf 335897) (lf 3408231) (lf 335897) (lf 335897)) (node (lf 12550758563) (lf 15435874332) (lf 12550758563) (lf 12550758563)) (node (lf 13893197963) (lf 13825409102) (lf 13893197963) (lf 13893197963)) (node (lf 7584211047) (lf 5903651734897633214476) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731956877) (lf 131948911755271) (lf 9731956877) (lf 9731956877)) (node (lf 7583703081) (lf 117659287601196) (lf 7583703081) (lf 7583703081)) (node (lf 8855446076609772716176) (lf 8412724221582542372950) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1859763) (lf 6936696429023057936404) (lf 1859763) (lf 1859763))) (node (node (lf 14564139161) (lf 1144026464598868044) (lf 14564139161) (lf 14564139161)) (node (lf 103916399648923) (lf 9371954891426951331886) (lf 103916399648923) (lf 103916399648923)) (node (lf 14698602703) (lf 1022405085873045518) (lf 14698602703) (lf 14698602703)) (node (lf 3162371) (lf 8560027928508030550048) (lf 3162371) (lf 3162371))) (node (node (lf 11208532131) (lf 139646903238776) (lf 11208532131) (lf 11208532131)) (node (lf 13624729795) (lf 123157785346106) (lf 13624729795) (lf 13624729795)) (node (lf 1908841) (lf 1022431475628900388) (lf 1908841) (lf 1908841)) (node (lf 3391797) (lf 7674674293757002055728) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1646745) (lf 3424627) (lf 1646745) (lf 1646745)) (node (lf 103915460059277) (lf 1135026961187029020) (lf 103915460059277) (lf 103915460059277)) (node (lf 112713566560397) (lf 9371954909019137376334) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911023) (lf 6789194529629104635916) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013707411) (lf 1080958476085460999) (lf 12013707411) (lf 12013707411)) (node (lf 1532083) (lf 8855446056262632734764) (lf 1532083) (lf 1532083)) (node (lf 14564384967) (lf 9371954915616207143002) (lf 14564384967) (lf 14564384967)) (node (lf 8523800663) (lf 7010555462912068419604) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214830107) (lf 15033491552) (lf 2214830107) (lf 2214830107)) (node (lf 68723570860061) (lf 1008919572671742004) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101272273) (lf 1022408384810631188) (lf 15101272273) (lf 15101272273)) (node (lf 3244301) (lf 8560118000500578123808) (lf 3244301) (lf 3244301))) (node (node (lf 1026915284316102788) (lf 1035923578652311580) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1630279) (lf 9298167921729048674362) (lf 1630279) (lf 1630279)) (node (lf 8855486620552901755048) (lf 1022424879364341808) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3408193) (lf 1153035865627951152) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 155653) (lf 3178821) (lf 1153024871048380472) (lf 155653)) (node (lf 10847144907794660253702) (lf 112155286732828) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 127008023060679) (lf 1080966173204283450) (lf 127008023060679) (lf 127008023060679)) (node (lf 893027) (lf 140754334122032) (lf 893027) (lf 893027))) (node (node (lf 1812045835) (lf 3408249) (lf 1812045835) (lf 1812045835)) (node (lf 130304007577741) (lf 123153356161052) (lf 130304007577741) (lf 130304007577741)) (node (lf 936861435992506508) (lf 1144027563506466894) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129454063665) (lf 1153018271025725452) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013756563) (lf 918829990421299246) (lf 12013756563) (lf 12013756563)) (node (lf 31339638579237) (lf 9372026947921477763116) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804250415255) (lf 1035947769116541018) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023655) (lf 7010591491709087449108) (lf 2023655) (lf 2023655))) (node (node (lf 4093878299) (lf 16107217008) (lf 4093878299) (lf 4093878299)) (node (lf 8389107757) (lf 15033172020) (lf 8389107757) (lf 8389107757)) (node (lf 17248821409) (lf 1022425976996937748) (lf 17248821409) (lf 17248821409)) (node (lf 3211535) (lf 8560136014899087638560) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1204363) (lf 3244369) (lf 7969930291925018607676) (lf 1204363)) (node (lf 7046832169) (lf 1080966172666970140) (lf 7046832169) (lf 7046832169)) (node (lf 7047028805) (lf 131955086458956) (lf 7047028805) (lf 7047028805)) (node (lf 1958059) (lf 1044959920871243838) (lf 1958059) (lf 1958059))) (node (node (lf 81000834017453136398098436) (lf 3408255) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 34637770711055) (lf 139646433427484) (lf 34637770711055) (lf 34637770711055)) (node (lf 13893198023) (lf 139652607492186) (lf 13893198023) (lf 13893198023)) (node (lf 141303419117745) (lf 6493974567954688507918) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10268893331) (lf 425989) (lf 10268893331) (lf 10268893331)) (node (lf 16577405079) (lf 8265069182209072152622) (lf 16577405079) (lf 16577405079)) (node (lf 123159866687640) (lf 1144037459111116896) (lf 123159866687640) (lf 123159866687640)) (node (lf 141304224719037) (lf 7969714098252183502870) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1319063) (lf 1026940568519524357) (lf 1319063) (lf 1319063)) (node (lf 1564859) (lf 1144034160575987764) (lf 1564859) (lf 1564859)) (node (lf 107598678076773038304280612) (lf 1022413882771505178) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326231) (lf 8560262115688654241824) (lf 3326231) (lf 3326231)))) (node (node (node (lf 188423) (lf 3277149) (lf 188423) (lf 188423)) (node (lf 3020251147) (lf 981897974504865820) (lf 3020251147) (lf 3020251147)) (node (lf 6107537483) (lf 1026932873280389196) (lf 6107537483) (lf 6107537483)) (node (lf 16175177957) (lf 140752723837016) (lf 16175177957) (lf 16175177957))) (node (node (lf 1187857) (lf 1105948) (lf 1187857) (lf 1187857)) (node (lf 8781442908838841073806) (lf 1035922479140732972) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 123709085573265) (lf 138554572243056) (lf 123709085573265) (lf 123709085573265)) (node (lf 2023669) (lf 7969669061156398088212) (lf 2023669) (lf 2023669))) (node (node (lf 5972959257) (lf 1135009369605242938) (lf 5972959257) (lf 5972959257)) (node (lf 11511308765289616048152) (lf 963865985822670894) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 8389402653) (lf 1022408384273760268) (lf 8389402653) (lf 8389402653)) (node (lf 17249067199) (lf 6936768489915630878746) (lf 17249067199) (lf 17249067199))) (node (node (lf 2214830097) (lf 1135032459349426276) (lf 2214830097) (lf 2214830097)) (node (lf 3825606689) (lf 7600977394952135344186) (lf 3825606689) (lf 3825606689)) (node (lf 108203214782563847118798886) (lf 1022425977802244128) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260711) (lf 6936768496512700645414) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1253511) (lf 3391851) (lf 1253511) (lf 1253511)) (node (lf 33538124849165) (lf 981902372551442460) (lf 33538124849165) (lf 33538124849165)) (node (lf 5436448843) (lf 8412679181188222074958) (lf 5436448843) (lf 5436448843)) (node (lf 7449927759) (lf 6493974566855176880140) (lf 7449927759) (lf 7449927759))) (node (node (lf 11879456909) (lf 138546786828295) (lf 11879456909) (lf 11879456909)) (node (lf 132503030833321) (lf 131952938975276) (lf 132503030833321) (lf 132503030833321)) (node (lf 14430134419) (lf 8486529212276024311894) (lf 14430134419) (lf 14430134419)) (node (lf 8121131109) (lf 8560009907512451268628) (lf 8121131109) (lf 8121131109))) (node (node (lf 10404224881745549475850) (lf 1144027563506122759) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 9224227823600260169882) (lf 9372080992216517935150) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17114521807) (lf 1022420479036063758) (lf 17114521807) (lf 17114521807)) (node (lf 3514795) (lf 7305703374689027883040) (lf 3514795) (lf 3514795))) (node (node (lf 1351717) (lf 963864884028997660) (lf 1351717) (lf 1351717)) (node (lf 55530505183301) (lf 138550948364346) (lf 55530505183301) (lf 55530505183301)) (node (lf 66527500755017) (lf 1022413883576811558) (lf 66527500755017) (lf 66527500755017)) (node (lf 3227961) (lf 7231970450385677025328) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 548875) (lf 3162439) (lf 7674728341350577111096) (lf 548875)) (node (lf 15503515811) (lf 125351036878876) (lf 15503515811) (lf 15503515811)) (node (lf 7896134315035445444742) (lf 113263388508236) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909411) (lf 1022431476971077688) (lf 909411) (lf 909411))) (node (node (lf 11476770955) (lf 3506553) (lf 11476770955) (lf 11476770955)) (node (lf 130304812884109) (lf 1080989262411497500) (lf 130304812884109) (lf 130304812884109)) (node (lf 1062963875027648652) (lf 125358687682646) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 13577312605488242360368) (lf 1153025967607234572) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 83417800140907063963435012) (lf 981880385204600878) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33538661720085) (lf 11677368366) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430036119) (lf 1144034160576233562) (lf 14430036119) (lf 14430036119)) (node (lf 13872496543863466164280) (lf 1153024868632461332) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 33537319477261) (lf 16912539772) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570745373) (lf 983092) (lf 68723570745373) (lf 68723570745373)) (node (lf 141302345375905) (lf 140752723279892) (lf 141302345375905) (lf 141302345375905)) (node (lf 3326223) (lf 7969849211738563002400) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597587) (lf 3490135) (lf 1153035866567475262) (lf 1597587)) (node (lf 12416524455) (lf 927853678659469340) (lf 12416524455) (lf 12416524455)) (node (lf 13490512069) (lf 8043744298613848326220) (lf 13490512069) (lf 13490512069)) (node (lf 9224444023323630321834) (lf 1022431477776384068) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 7527046280383705464964) (lf 3539327) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318524510375) (lf 95669054717996) (lf 97318524510375) (lf 97318524510375)) (node (lf 1712209) (lf 15033368672) (lf 1712209) (lf 1712209)) (node (lf 9445818464107209818288) (lf 1153009475066789902) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14429642899) (lf 123154228576308) (lf 14429642899) (lf 14429642899)) (node (lf 855785096216887446) (lf 9371873826633658515502) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1794139) (lf 1144039658134372452) (lf 1794139) (lf 1794139)) (node (lf 9445872513900345131196) (lf 1153022669743390742) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10403111055) (lf 1026943869403299936) (lf 10403111055) (lf 10403111055)) (node (lf 1564847) (lf 123153356161076) (lf 1564847) (lf 1564847)) (node (lf 134705812644037) (lf 1022425977399590938) (lf 134705812644037) (lf 134705812644037)) (node (lf 3178785) (lf 8560036937906308562980) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1237127) (lf 3514795) (lf 1237127) (lf 1237127)) (node (lf 11745468587) (lf 113257751363612) (lf 11745468587) (lf 11745468587)) (node (lf 6107521035) (lf 1144026463994839116) (lf 6107521035) (lf 6107521035)) (node (lf 16980484325) (lf 6493920523659648335884) (lf 16980484325) (lf 16980484325))) (node (node (lf 5435957263) (lf 123151744991239) (lf 5435957263) (lf 5435957263)) (node (lf 1450033) (lf 7896125292435443646508) (lf 1450033) (lf 1450033)) (node (lf 132505178579089) (lf 139654889193596) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023651) (lf 6936669407425293664276) (lf 2023651) (lf 2023651))) (node (node (lf 12416393367) (lf 1026932874152804428) (lf 12416393367) (lf 12416393367)) (node (lf 94905178124558541550665770) (lf 8412697177994545545262) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1843419) (lf 1022425976460066828) (lf 1843419) (lf 1843419)) (node (lf 141304358904033) (lf 1153024869035114522) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 6509830161) (lf 126452897874022) (lf 6509830161) (lf 6509830161)) (node (lf 1441185969377509408) (lf 918836586618650682) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 135805324288167) (lf 140752723378208) (lf 135805324288167) (lf 135805324288167)) (node (lf 3440941) (lf 8560118003799113007142) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1253509) (lf 3375473) (lf 1253509) (lf 1253509)) (node (lf 90673421238059478307651596) (lf 117655797940252) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436448837) (lf 8486484171881704013902) (lf 5436448837) (lf 5436448837)) (node (lf 7449731119) (lf 7231844329804901122060) (lf 7449731119) (lf 7449731119))) (node (node (lf 14027202705) (lf 918828890909671468) (lf 14027202705) (lf 14027202705)) (node (lf 1080961229026295952) (lf 8265105209906579554348) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1761367) (lf 1035945570093285462) (lf 1761367) (lf 1761367)) (node (lf 7852564533) (lf 6936714443421567451156) (lf 7852564533) (lf 7852564533))) (node (node (lf 12550627467) (lf 14362402902) (lf 12550627467) (lf 12550627467)) (node (lf 4094124061) (lf 13690830900) (lf 4094124061) (lf 4094124061)) (node (lf 1144037465285902542) (lf 1022435872199081998) (lf 1144037465285902542) (lf 1144037465285902542)) (node (lf 3211529) (lf 1153018272367902752) (lf 3211529) (lf 3211529))) (node (node (lf 88255274378863047984037892) (lf 1080958476085461020) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11953940561512800755716) (lf 9371909862027747311674) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 66527500738601) (lf 1022424878693253158) (lf 66527500738601) (lf 66527500738601)) (node (lf 3391803) (lf 8560136023695180660784) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 1153035866164822072) (lf 77978150488493595035746308)) (node (lf 2751782949) (lf 138546787024924) (lf 2751782949) (lf 2751782949)) (node (lf 8486466157489704943750) (lf 927853681478058060) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 614443) (lf 1022424880169648188) (lf 614443) (lf 614443))) (node (node (lf 13624270987) (lf 3375485) (lf 13624270987) (lf 13624270987)) (node (lf 8707709976289488486540) (lf 1080990361923141660) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12322920481182758551566) (lf 138552827412566) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 141303419363505) (lf 6124985643284297842702) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 83572884127876) (lf 1035923580733145134) (lf 83572884127876) (lf 83572884127876)) (node (lf 93091568025196665124454420) (lf 8855274920576303972398) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 66526426882121) (lf 1026943868396666976) (lf 66526426882121) (lf 66526426882121)) (node (lf 1007707) (lf 1153049057888632852) (lf 1007707) (lf 1007707))) (node (node (lf 4093878293) (lf 981902375437156438) (lf 4093878293) (lf 4093878293)) (node (lf 138551150198956) (lf 1008923970718318644) (lf 138551150198956) (lf 138551150198956)) (node (lf 843875) (lf 1022408384944848918) (lf 843875) (lf 843875)) (node (lf 3277077) (lf 7969876233336327274528) (lf 3277077) (lf 3277077)))) (node (node (node (lf 172037) (lf 3277145) (lf 1153049061109858372) (lf 172037)) (node (lf 15637749925) (lf 1008918473160097820) (lf 15637749925) (lf 15637749925)) (node (lf 14027399365) (lf 8855419052257054507084) (lf 14027399365) (lf 14027399365)) (node (lf 7584194637) (lf 1022431477910601798) (lf 7584194637) (lf 7584194637))) (node (node (lf 43433863553039) (lf 9060122652) (lf 43433863553039) (lf 43433863553039)) (node (lf 131403519221927) (lf 8486285994806401679404) (lf 131403519221927) (lf 131403519221927)) (node (lf 62128917192783) (lf 131956697071716) (lf 62128917192783) (lf 62128917192783)) (node (lf 958547) (lf 7674638246268285353998) (lf 958547) (lf 958547))) (node (node (lf 1677910037) (lf 8926462004) (lf 1677910037) (lf 1677910037)) (node (lf 1107989974287171734) (lf 125356003328046) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 6510305357) (lf 9372081028500401651824) (lf 6510305357) (lf 6510305357)) (node (lf 2089087) (lf 6493974574551758274586) (lf 2089087) (lf 2089087))) (node (node (lf 1269903) (lf 1135030260460388448) (lf 1269903) (lf 1269903)) (node (lf 4228358193) (lf 125352379449396) (lf 4228358193) (lf 4228358193)) (node (lf 134705543946405) (lf 140752723329050) (lf 134705543946405) (lf 134705543946405)) (node (lf 3326241) (lf 8560081973902582349860) (lf 3326241) (lf 3326241)))) (node (node (node (lf 204817) (lf 3457381) (lf 204817) (lf 204817)) (node (lf 11745452195) (lf 14630469660) (lf 11745452195) (lf 11745452195)) (node (lf 13758980235) (lf 125358150811726) (lf 13758980235) (lf 13758980235)) (node (lf 16980484269) (lf 7674512144379207122956) (lf 16980484269) (lf 16980484269))) (node (node (lf 3288604689) (lf 126452897726492) (lf 3288604689) (lf 3288604689)) (node (lf 3288719377) (lf 8043708252224643252268) (lf 3288719377) (lf 3288719377)) (node (lf 8855378520966094717072) (lf 981902374564741206) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2056403) (lf 6051252713483388846100) (lf 2056403) (lf 2056403))) (node (node (lf 14563877013) (lf 112159112495180) (lf 14563877013) (lf 14563877013)) (node (lf 94905178124557991190806554) (lf 9371927869829187059758) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 17114603727) (lf 140752723214348) (lf 17114603727) (lf 17114603727)) (node (lf 1157564759124345056) (lf 7010501426313609642016) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 123156108083344) (lf 1135039056419192944) (lf 123156108083344) (lf 123156108083344)) (node (lf 13356277955) (lf 9371873833230728282170) (lf 13356277955) (lf 13356277955)) (node (lf 9076870068535266394278) (lf 1022421580024102948) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457327) (lf 6936804530807277813808) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1384593) (lf 3482023) (lf 1384593) (lf 1384593)) (node (lf 97318390292621) (lf 1035947767908483100) (lf 97318390292621) (lf 97318390292621)) (node (lf 7315496973) (lf 8486511193479468286030) (lf 7315496973) (lf 7315496973)) (node (lf 16175194287) (lf 6789140486433576091660) (lf 16175194287) (lf 16175194287))) (node (node (lf 1812127763) (lf 1026915281966759980) (lf 1812127763) (lf 1812127763)) (node (lf 3557187619) (lf 8855419034664868462636) (lf 3557187619) (lf 3557187619)) (node (lf 12618104419557713788950) (lf 8412724223781565628506) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8121147495) (lf 7010510426915794632724) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143888236565) (lf 15033171973) (lf 18143888236565) (lf 18143888236565)) (node (lf 68723570860085) (lf 1080976068271767604) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510223393) (lf 1022401787740766228) (lf 6510223393) (lf 6510223393)) (node (lf 3326217) (lf 7305739403486046912544) (lf 3326217) (lf 3326217))) (node (node (lf 8412490009117514285188) (lf 11677319196) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026930679425286276) (lf 8412724206189379584058) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132506789404841) (lf 1022420481317765168) (lf 132506789404841) (lf 132506789404841)) (node (lf 3522875) (lf 1153025970023153712) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597573) (lf 3457359) (lf 7969849227131725791292) (lf 1597573)) (node (lf 3288670245) (lf 12482723868) (lf 3288670245) (lf 3288670245)) (node (lf 5973286983) (lf 119860458373196) (lf 5973286983) (lf 5973286983)) (node (lf 1941707) (lf 140752723607612) (lf 1941707) (lf 1941707))) (node (node (lf 1155085) (lf 3473789) (lf 1155085) (lf 1155085)) (node (lf 34637904994343) (lf 131949449314332) (lf 34637904994343) (lf 34637904994343)) (node (lf 14027448519) (lf 126458467762266) (lf 14027448519) (lf 14027448519)) (node (lf 141303419347121) (lf 6124994650483552600078) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1252013892092182534) (lf 102263507337268) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 12819308695) (lf 8265060175009817395246) (lf 12819308695) (lf 12819308695)) (node (lf 12691900403601495359512) (lf 1035951067651424352) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2056411) (lf 6789122477532624715798) (lf 2056411) (lf 2056411))) (node (node (lf 12819112091) (lf 1026938371710943318) (lf 12819112091) (lf 12819112091)) (node (lf 8523341883) (lf 1008926169741606964) (lf 8523341883) (lf 8523341883)) (node (lf 1859747) (lf 1022431474689376278) (lf 1859747) (lf 1859747)) (node (lf 3211543) (lf 1153030366995988512) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1220741) (lf 3440987) (lf 8560262142076933308496) (lf 1220741)) (node (lf 1400875) (lf 112158239719452) (lf 1400875) (lf 1400875)) (node (lf 15638077641) (lf 8486511192379956658252) (lf 15638077641) (lf 15638077641)) (node (lf 7315693613) (lf 1022435876628267088) (lf 7315693613) (lf 7315693613))) (node (node (lf 13892722831) (lf 113254932381703) (lf 13892722831) (lf 13892722831)) (node (lf 105015105872015) (lf 918828887084269612) (lf 105015105872015) (lf 105015105872015)) (node (lf 123709085573325) (lf 131956831289446) (lf 123709085573325) (lf 123709085573325)) (node (lf 974899) (lf 1153025967741452302) (lf 974899) (lf 974899))) (node (node (lf 2214797333) (lf 12483354682) (lf 2214797333) (lf 2214797333)) (node (lf 8120639541) (lf 139649654702126) (lf 8120639541) (lf 8120639541)) (node (lf 6107537437) (lf 1022399588180606988) (lf 6107537437) (lf 6107537437)) (node (lf 1720444884832075838) (lf 7674566195271317061658) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1564823) (lf 1035953267681312868) (lf 1564823) (lf 1564823)) (node (lf 4228259873) (lf 1144040757645852724) (lf 4228259873) (lf 4228259873)) (node (lf 9003074083391570215076) (lf 1022418281220735008) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3309861) (lf 1153024869706203172) (lf 3309861) (lf 3309861)))) (node (node (node (lf 598041) (lf 3424615) (lf 598041) (lf 598041)) (node (lf 12550758539) (lf 16107044892) (lf 12550758539) (lf 12550758539)) (node (lf 14698504387) (lf 138552290541646) (lf 14698504387) (lf 14698504387)) (node (lf 8523751535) (lf 6493947545257412608012) (lf 8523751535) (lf 8523751535))) (node (node (lf 10805715087) (lf 8926461980) (lf 10805715087) (lf 10805715087)) (node (lf 7583703057) (lf 119858310889516) (lf 7583703057) (lf 7583703057)) (node (lf 1728595) (lf 8486511197877514797142) (lf 1728595) (lf 1728595)) (node (lf 1728691) (lf 7010483405318030360596) (lf 1728691) (lf 1728691))) (node (node (lf 1269787) (lf 13825515598) (lf 1269787) (lf 1269787)) (node (lf 103916399583387) (lf 9371972905825460846638) (lf 103916399583387) (lf 103916399583387)) (node (lf 17114554583) (lf 1022407284896333838) (lf 17114554583) (lf 17114554583)) (node (lf 3187075) (lf 7969741125347505913888) (lf 3187075) (lf 3187075))) (node (node (lf 11476967587) (lf 94561490010140) (lf 11476967587) (lf 11476967587)) (node (lf 14161600707) (lf 125356808634426) (lf 14161600707) (lf 14161600707)) (node (lf 62129454243941) (lf 936838890701586468) (lf 62129454243941) (lf 62129454243941)) (node (lf 3424565) (lf 7969822198936891752496) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1646761) (lf 3473779) (lf 1646761) (lf 1646761)) (node (lf 103915728511141) (lf 1144034160575987740) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724033677) (lf 1026933972792016974) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718415) (lf 6936768482219049484300) (lf 17114718415) (lf 17114718415))) (node (node (lf 14161191059) (lf 94566926450732) (lf 14161191059) (lf 14161191059)) (node (lf 1466531) (lf 9298167914032467279916) (lf 1466531) (lf 1466531)) (node (lf 16577667287) (lf 8486529214475047567450) (lf 16577667287) (lf 16577667287)) (node (lf 7986798679) (lf 7231916391796985692180) (lf 7986798679) (lf 7986798679))) (node (node (lf 15944730714125) (lf 15301910628) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094074925) (lf 1080977167783411764) (lf 4094074925) (lf 4094074925)) (node (lf 17248821465) (lf 1022413882368851988) (lf 17248821465) (lf 17248821465)) (node (lf 3260685) (lf 1153022670414479392) (lf 3260685) (lf 3260685))) (node (node (lf 1368103) (lf 95665565057052) (lf 1368103) (lf 1368103)) (node (lf 56630687948871) (lf 9371954898024021098554) (lf 56630687948871) (lf 56630687948871)) (node (lf 1049465172316979368) (lf 1022425978875985968) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3440961) (lf 1153040263674527792) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 548869) (lf 3195205) (lf 7674701319752812838968) (lf 548869)) (node (lf 11745435815) (lf 426012) (lf 11745435815) (lf 11745435815)) (node (lf 127007486173379) (lf 1135009369001230394) (lf 127007486173379) (lf 127007486173379)) (node (lf 1007725) (lf 1022420481854636088) (lf 1007725) (lf 1007725))) (node (node (lf 1812062219) (lf 3424633) (lf 1812062219) (lf 1812062219)) (node (lf 103915460010125) (lf 1135030259721961500) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707800064226900869260) (lf 9372081009808703979598) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13577312605488510992464) (lf 6936804511016068513804) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14161240211) (lf 927837189676056622) (lf 14161240211) (lf 14161240211)) (node (lf 33538930286629) (lf 1144008871808794668) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430134471) (lf 9298194960918998990938) (lf 14430134471) (lf 14430134471)) (node (lf 2023639) (lf 1153022669609173012) (lf 2023639) (lf 2023639))) (node (node (lf 18143888187405) (lf 1089656) (lf 18143888187405) (lf 18143888187405)) (node (lf 8389107741) (lf 15301640244) (lf 8389107741) (lf 8389107741)) (node (lf 141302345441489) (lf 1022431474555158548) (lf 141302345441489) (lf 141302345441489)) (node (lf 3244303) (lf 1153024869437767712) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335435) (lf 3342673) (lf 1153035866433257532) (lf 1335435)) (node (lf 7046897705) (lf 102262634922012) (lf 7046897705) (lf 7046897705)) (node (lf 5973352521) (lf 13691191372) (lf 5973352521) (lf 5973352521)) (node (lf 1859787) (lf 140752723623998) (lf 1859787) (lf 1859787))) (node (node (lf 112711552835723) (lf 3441023) (lf 112711552835723) (lf 112711552835723)) (node (lf 91277957943850287122169894) (lf 1144052852273938460) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13893165199) (lf 125359358771296) (lf 13893165199) (lf 13893165199)) (node (lf 9445818464107210014928) (lf 6789122473134578204686) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 118207768879251) (lf 1089588) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819161239) (lf 8855364992568851546158) (lf 12819161239) (lf 12819161239)) (node (lf 119311374549144) (lf 1035953266674679908) (lf 119311374549144) (lf 119311374549144)) (node (lf 141304224653501) (lf 1153009475603660822) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12819112079) (lf 1026940568519524359) (lf 12819112079) (lf 12819112079)) (node (lf 17114325179) (lf 1026943867054456884) (lf 17114325179) (lf 17114325179)) (node (lf 107598678076771388835266596) (lf 1022418280818081818) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162395) (lf 1153040262600785952) (lf 3162395) (lf 3162395)))) (node (node (node (lf 319495) (lf 3318163) (lf 319495) (lf 319495)) (node (lf 3959808043) (lf 1026933971449659420) (lf 3959808043) (lf 3959808043)) (node (lf 5302214723) (lf 9371972922318135263308) (lf 5302214723) (lf 5302214723)) (node (lf 16980517101) (lf 140753059471464) (lf 16980517101) (lf 16980517101))) (node (node (lf 1140973581) (lf 117656804573212) (lf 1140973581) (lf 1140973581)) (node (lf 8781505959783715651726) (lf 1080958476085526572) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 132505178595473) (lf 139654083887216) (lf 132505178595473) (lf 132505178595473)) (node (lf 2007267) (lf 5903651739295679725588) (lf 2007267) (lf 2007267))) (node (node (lf 5973155865) (lf 927853682484691020) (lf 5973155865) (lf 5973155865)) (node (lf 12416516248) (lf 9298122879135705120814) (lf 12416516248) (lf 12416516248)) (node (lf 8389238813) (lf 1022413881831981068) (lf 8389238813) (lf 8389238813)) (node (lf 9445881521099734106302) (lf 1153018271965249562) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 53328528777233) (lf 1144039658134208519) (lf 53328528777233) (lf 53328528777233)) (node (lf 1441185969646010416) (lf 112162668904506) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 108203214782563297027211302) (lf 1022431475360464928) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3309863) (lf 8560081975002093977638) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1384583) (lf 3457387) (lf 1384583) (lf 1384583)) (node (lf 90671650296583557193433100) (lf 1026938369496236060) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535388921869) (lf 8486466157483194499150) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449927727) (lf 6789122472035066576908) (lf 7449927727) (lf 7449927727))) (node (node (lf 14026940557) (lf 139646903238684) (lf 14026940557) (lf 14026940557)) (node (lf 797232803100295312) (lf 11543707692) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14698569923) (lf 1026938370838528086) (lf 14698569923) (lf 14698569923)) (node (lf 8121131061) (lf 1153009475469443092) (lf 8121131061) (lf 8121131061))) (node (node (lf 10404368996933625331722) (lf 14362001413) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1548349) (lf 12482723892) (lf 1548349) (lf 1548349)) (node (lf 1761487) (lf 1022424877082640398) (lf 1761487) (lf 1761487)) (node (lf 3547567) (lf 7674638256163890004000) (lf 3547567) (lf 3547567))) (node (node (lf 55528894308389) (lf 981879282806915100) (lf 55528894308389) (lf 55528894308389)) (node (lf 11953832472922519257092) (lf 139650460008506) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66527500754985) (lf 1022418281623388198) (lf 66527500754985) (lf 66527500754985)) (node (lf 3277113) (lf 7305757426680649449520) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 286739) (lf 3211591) (lf 1153029269094957112) (lf 286739)) (node (lf 15503581351) (lf 126450682724380) (lf 15503581351) (lf 15503581351)) (node (lf 8486430125394151096454) (lf 8043708269816829296716) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909387) (lf 1022435875017654328) (lf 909387) (lf 909387))) (node (node (lf 13624254603) (lf 3539321) (lf 13624254603) (lf 13624254603)) (node (lf 6936768500368374268044) (lf 125352379449372) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1695823) (lf 126458199326806) (lf 1695823) (lf 1695823)) (node (lf 13577312604388730732592) (lf 1153029266142167052) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10182728842672787832836) (lf 1008901982968873006) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 93089501971846011145191444) (lf 1008901980485484590) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9076770979996205891734) (lf 9372081016405773746266) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13872496543863466033208) (lf 1153025968144105492) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 2214830093) (lf 17046741118) (lf 2214830093) (lf 2214830093)) (node (lf 139100906021037) (lf 16912449588) (lf 139100906021037) (lf 139100906021037)) (node (lf 1153045214162190496) (lf 1022401787874983958) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3178773) (lf 8560145022098342395936) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597603) (lf 3178841) (lf 1153040264614051902) (lf 1597603)) (node (lf 15637749927) (lf 13690830876) (lf 15637749927) (lf 15637749927)) (node (lf 14027399367) (lf 8265105227498765598796) (lf 14027399367) (lf 14027399367)) (node (lf 1941613) (lf 1022435875822960708) (lf 1941613) (lf 1941613))) (node (node (lf 918828891447050372) (lf 94566925828124) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318524510351) (lf 7895990184446622285868) (lf 97318524510351) (lf 97318524510351)) (node (lf 53331750412365) (lf 138553498501216) (lf 53331750412365) (lf 53331750412365)) (node (lf 9445818464106941382832) (lf 7674584203072756809742) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14429642899) (lf 123154362794036) (lf 14429642899) (lf 14429642899)) (node (lf 1107989974287270054) (lf 117659421818926) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 6107586587) (lf 9372081021903331885156) (lf 6107586587) (lf 6107586587)) (node (lf 1153060609606975676) (lf 1153024868766679062) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12819062935) (lf 1035951068523839584) (lf 12819062935) (lf 12819062935)) (node (lf 17114325167) (lf 1135030259721961524) (lf 17114325167) (lf 17114325167)) (node (lf 134705812644005) (lf 1022431474957811738) (lf 134705812644005) (lf 134705812644005)) (node (lf 3211553) (lf 6789194542823244169252) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1368199) (lf 3375461) (lf 1368199) (lf 1368199)) (node (lf 11611234467) (lf 1135020364117164060) (lf 11611234467) (lf 11611234467)) (node (lf 13893214411) (lf 117661569302606) (lf 13893214411) (lf 13893214411)) (node (lf 15906676941) (lf 6789068428839538032652) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214731789) (lf 125353386082332) (lf 2214731789) (lf 2214731789)) (node (lf 3288719405) (lf 8265060173910305767468) (lf 3288719405) (lf 3288719405)) (node (lf 132506252353681) (lf 8265123247394833252438) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023635) (lf 7674539170375017906196) (lf 2023635) (lf 2023635))) (node (node (lf 14563877015) (lf 1026932874287022156) (lf 14563877015) (lf 14563877015)) (node (lf 94905178124558541550665754) (lf 8855419035764380090414) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101255887) (lf 1022431474018287628) (lf 15101255887) (lf 15101255887)) (node (lf 141304224686305) (lf 6493992592248802672672) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 10625756950164750401552) (lf 1135033558861054054) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1441184869865881632) (lf 113262180548666) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 128108608413863) (lf 1022413883442593828) (lf 128108608413863) (lf 128108608413863)) (node (lf 3457325) (lf 1153024869840420902) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1384581) (lf 3408241) (lf 1384581) (lf 1384581)) (node (lf 90673421238057828838834188) (lf 1135024762163740700) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535388872717) (lf 981897976518230094) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194343) (lf 7674566187574735667212) (lf 16175194343) (lf 16175194343))) (node (node (lf 1204243) (lf 11543814188) (lf 1204243) (lf 1204243)) (node (lf 1080961228892078224) (lf 8855401020266358947884) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 48934106587207) (lf 1135024762164019286) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980549861) (lf 7231862348601457147924) (lf 16980549861) (lf 16980549861))) (node (node (lf 14698111115) (lf 14630469637) (lf 14698111115) (lf 14698111115)) (node (lf 8389107771) (lf 1008918473160097844) (lf 8389107771) (lf 8389107771)) (node (lf 1843297) (lf 1044959917650018318) (lf 1843297) (lf 1843297)) (node (lf 3227913) (lf 6936804522011184791584) (lf 3227913) (lf 3227913))) (node (node (lf 88255274414891845003001860) (lf 94566053412892) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125907840311491) (lf 8855419042361449857082) (lf 125907840311491) (lf 125907840311491)) (node (lf 66528037642313) (lf 1022431475763118118) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440955) (lf 1153024870511509552) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1138821) (lf 3342663) (lf 8560262128882793775160) (lf 1138821)) (node (lf 3288670247) (lf 139646432870428) (lf 3288670247) (lf 3288670247)) (node (lf 1646665) (lf 9298086866831360507980) (lf 1646665) (lf 1646665)) (node (lf 109412288176133264657432618) (lf 1022425979681292348) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11476885643) (lf 3391869) (lf 11476885643) (lf 11476885643)) (node (lf 8707709974640019669132) (lf 126451891093532) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12322920480632667160590) (lf 139652339056726) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 141303419347177) (lf 6493920524759159963662) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10000416900) (lf 1080959577006932014) (lf 10000416900) (lf 10000416900)) (node (lf 93091568025198314593222676) (lf 112161863598126) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 66526426882073) (lf 9298185957018279116896) (lf 66526426882073) (lf 66526426882073)) (node (lf 1007675) (lf 5903651740395191353366) (lf 1007675) (lf 1007675))) (node (node (lf 4093878285) (lf 981902372551442439) (lf 4093878285) (lf 4093878285)) (node (lf 16912982188) (lf 1080981565829988404) (lf 16912982188) (lf 16912982188)) (node (lf 1876195) (lf 1022413882503069718) (lf 1876195) (lf 1876195)) (node (lf 3293461) (lf 7674737335355692335136) (lf 3293461) (lf 3293461)))) (node (node (node (lf 303109) (lf 3342681) (lf 7969930297422576746566) (lf 303109)) (node (lf 12416589993) (lf 1026932871938015260) (lf 12416589993) (lf 12416589993)) (node (lf 14564270277) (lf 981896877006602316) (lf 14564270277) (lf 14564270277)) (node (lf 7584194605) (lf 1022435875957178438) (lf 7584194605) (lf 7584194605))) (node (node (lf 9961448974183116652550) (lf 102263507337244) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 105015240155279) (lf 783720901215895596) (lf 105015240155279) (lf 105015240155279)) (node (lf 62128917192781) (lf 15301804132) (lf 62128917192781) (lf 62128917192781)) (node (lf 958515) (lf 1153018271159943182) (lf 958515) (lf 958515))) (node (node (lf 2214797335) (lf 138547391594548) (lf 2214797335) (lf 2214797335)) (node (lf 1107989973884518550) (lf 131953073193006) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 8389402715) (lf 124805308178464) (lf 8389402715) (lf 8389402715)) (node (lf 1720444884832141422) (lf 6789122479731647971354) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1564827) (lf 1144037459580928096) (lf 1564827) (lf 1564827)) (node (lf 4228358177) (lf 1144039658134208564) (lf 4228358177) (lf 4228358177)) (node (lf 9003074085041039229124) (lf 1022407286104293408) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3178789) (lf 1153018272636338212) (lf 3178789) (lf 3178789)))) (node (node (node (lf 335889) (lf 3539301) (lf 335889) (lf 335889)) (node (lf 12550791339) (lf 15033171996) (lf 12550791339) (lf 12550791339)) (node (lf 13893198019) (lf 126457662455886) (lf 13893198019) (lf 13893198019)) (node (lf 15906480301) (lf 8559955859918876213260) (lf 15906480301) (lf 15906480301))) (node (node (lf 5436088337) (lf 131948911755269) (lf 5436088337) (lf 5436088337)) (node (lf 7583703087) (lf 8265069181109560524844) (lf 7583703087) (lf 7583703087)) (node (lf 8855446076609906966672) (lf 9298140915524447191126) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2056371) (lf 6493974571253223391252) (lf 2056371) (lf 2056371))) (node (node (lf 12416458905) (lf 112159246712908) (lf 12416458905) (lf 12416458905)) (node (lf 105016045559979) (lf 8855446057362144362542) (lf 105016045559979) (lf 105016045559979)) (node (lf 1843407) (lf 1022398488803180558) (lf 1843407) (lf 1843407)) (node (lf 141304291786976) (lf 7231862355198526914592) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 1335331) (lf 1144046255673950320) (lf 1335331) (lf 1335331)) (node (lf 13624713411) (lf 117660227125306) (lf 13624713411) (lf 13624713411)) (node (lf 9076843046387410583718) (lf 1022424878559035428) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3309873) (lf 7010591507102250238000) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1646737) (lf 3359091) (lf 1646737) (lf 1646737)) (node (lf 103915460059301) (lf 1080983764853276700) (lf 103915460059301) (lf 103915460059301)) (node (lf 100344827885064449117683724) (lf 8855446074954330406990) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 17114718439) (lf 6936714439023520940044) (lf 17114718439) (lf 17114718439))) (node (node (lf 10134659219) (lf 1035922481221517356) (lf 10134659219) (lf 10134659219)) (node (lf 3959840803) (lf 9298140892434703007788) (lf 3959840803) (lf 3959840803)) (node (lf 12618104419007622332438) (lf 8855446081551400173658) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8121147479) (lf 6789194534027151147028) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143888236557) (lf 15033475168) (lf 18143888236557) (lf 18143888236557)) (node (lf 33539064438813) (lf 13825065012) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332287299617) (lf 1022405086275698708) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178765) (lf 7674674284960909033504) (lf 3178765) (lf 3178765))) (node (node (lf 1026913085091496068) (lf 1008901980485435420) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1026932878448541828) (lf 8486511182484352008250) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1080992019110461640) (lf 1130506872374657072) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3350935) (lf 1153029268558086192) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3490127) (lf 1153025970828460092) (lf 1138823)) (node (lf 3825541157) (lf 1008908577555300380) (lf 3825541157) (lf 3825541157)) (node (lf 7047028807) (lf 123158993305676) (lf 7047028807) (lf 7047028807)) (node (lf 1941675) (lf 140754334220348) (lf 1941675) (lf 1941675))) (node (node (lf 42334217805837) (lf 3539325) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941189316623) (lf 1135039055815114780) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858267791) (lf 131956025983066) (lf 114912858267791) (lf 114912858267791)) (node (lf 141303419314385) (lf 6936651389728249266190) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10256777027746147745798) (lf 102263641554996) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16577454265) (lf 918829989548884014) (lf 16577454265) (lf 16577454265)) (node (lf 12691900407449987383320) (lf 9298194964217533874272) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2056379) (lf 6936696430122569564182) (lf 2056379) (lf 2056379))) (node (node (lf 1319067) (lf 1035945570965700694) (lf 1319067) (lf 1319067)) (node (lf 8523341871) (lf 1080983764853276724) (lf 8523341871) (lf 8523341871)) (node (lf 1876069) (lf 1022435872735952918) (lf 1876069) (lf 1876069)) (node (lf 3227927) (lf 7969930276531855818784) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1351813) (lf 3473755) (lf 1153040265822011472) (lf 1351813)) (node (lf 3154485291) (lf 1144026463994478620) (lf 3154485291) (lf 3154485291)) (node (lf 15638143177) (lf 8855446073854818779212) (lf 15638143177) (lf 15638143177)) (node (lf 8389501005) (lf 1044959922079203408) (lf 8389501005) (lf 8389501005))) (node (node (lf 11745222795) (lf 229381) (lf 11745222795) (lf 11745222795)) (node (lf 131403384938639) (lf 11543150636) (lf 131403384938639) (lf 131403384938639)) (node (lf 132505178595533) (lf 15436021862) (lf 132505178595533) (lf 132505178595533)) (node (lf 811059) (lf 1153049057485979662) (lf 811059) (lf 811059))) (node (node (lf 3825410069) (lf 1026922978548154426) (lf 3825410069) (lf 3825410069)) (node (lf 66524279119913) (lf 8043744282121173909550) (lf 66524279119913) (lf 66524279119913)) (node (lf 8389353501) (lf 1022401787203895308) (lf 8389353501) (lf 8389353501)) (node (lf 14093884496544902529086) (lf 8560009910810986151962) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1564815) (lf 1080989263820882020) (lf 1564815) (lf 1564815)) (node (lf 4094107697) (lf 131949449314356) (lf 4094107697) (lf 4094107697)) (node (lf 1892455) (lf 1022420480244023328) (lf 1892455) (lf 1892455)) (node (lf 3162407) (lf 7674701308757696561188) (lf 3162407) (lf 3162407)))) (node (node (node (lf 598057) (lf 3457383) (lf 598057) (lf 598057)) (node (lf 1417261) (lf 983068) (lf 1417261) (lf 1417261)) (node (lf 14698504331) (lf 139651802185806) (lf 14698504331) (lf 14698504331)) (node (lf 7584211023) (lf 6789095450437302304780) (lf 7584211023) (lf 7584211023))) (node (node (lf 11879456911) (lf 9060679708) (lf 11879456911) (lf 11879456911)) (node (lf 91882494582086001678942224) (lf 123156845821996) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6107619411) (lf 1008923972329013334) (lf 6107619411) (lf 6107619411)) (node (lf 9224480056518695862450) (lf 7231844334202947633172) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 32437539397651) (lf 963883579015348302) (lf 32437539397651) (lf 32437539397651)) (node (lf 9224227824150620029098) (lf 9371981913024715604014) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1794263) (lf 1022408384407977998) (lf 1794263) (lf 1794263)) (node (lf 3195139) (lf 6789194540624220913696) (lf 3195139) (lf 3195139))) (node (node (lf 12013838499) (lf 837764092583575580) (lf 12013838499) (lf 12013838499)) (node (lf 14161633475) (lf 126456320278586) (lf 14161633475) (lf 14161633475)) (node (lf 66527500755045) (lf 1022435873675477028) (lf 66527500755045) (lf 66527500755045)) (node (lf 3473717) (lf 8560118009296671146032) (lf 3473717) (lf 3473717)))) (node (node (node (lf 7379454317793767374980) (lf 3539315) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318390243469) (lf 1026943867054456860) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323533) (lf 9371972923417646891086) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114718383) (lf 7231916387398939181068) (lf 17114718383) (lf 17114718383))) (node (node (lf 10403111059) (lf 1135001673023848492) (lf 10403111059) (lf 10403111059)) (node (lf 1466515) (lf 9371954890327439704108) (lf 1466515) (lf 1466515)) (node (lf 14564384919) (lf 1026940569861783642) (lf 14564384919) (lf 14564384919)) (node (lf 17114783975) (lf 7674638249566820237332) (lf 17114783975) (lf 17114783975))) (node (node (lf 33537051025429) (lf 15301927012) (lf 33537051025429) (lf 33537051025429)) (node (lf 4094074909) (lf 1135020364117164084) (lf 4094074909) (lf 4094074909)) (node (lf 15101272225) (lf 1022418280415428628) (lf 15101272225) (lf 15101272225)) (node (lf 3293453) (lf 7010609512704666730528) (lf 3293453) (lf 3293453))) (node (node (lf 10846892702916925472774) (lf 1135002771930857500) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 98530627489893313900199942) (lf 1026922977675739194) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1080992019110232232) (lf 1022431476434206768) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3473729) (lf 1153049059767681072) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 155655) (lf 3260741) (lf 7969849224932702535736) (lf 155655)) (node (lf 15503532199) (lf 119852807651356) (lf 15503532199) (lf 15503532199)) (node (lf 127008023044291) (lf 1144016568390189114) (lf 127008023044291) (lf 127008023044291)) (node (lf 893003) (lf 1022424879901212728) (lf 893003) (lf 893003))) (node (node (lf 9597722763) (lf 3449251) (lf 9597722763) (lf 9597722763)) (node (lf 130304812884133) (lf 1144037459110920220) (lf 130304812884133) (lf 130304812884133)) (node (lf 1062963875027697804) (lf 119861129461846) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 13577312605488510992432) (lf 1153022669072302092) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7748434236364146507923) (lf 11678031918) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538930286613) (lf 9372080991117006307372) (lf 33538930286613) (lf 33538930286613)) (node (lf 14430134423) (lf 1080983765390327898) (lf 14430134423) (lf 14430134423)) (node (lf 66527500640313) (lf 7010609506107596963860) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 33537319477269) (lf 1106040) (lf 33537319477269) (lf 33537319477269)) (node (lf 33538661785629) (lf 15435874356) (lf 33538661785629) (lf 33538661785629)) (node (lf 123709622460577) (lf 1022435872601735188) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260687) (lf 7305766425083811184672) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597579) (lf 3359063) (lf 1153040264479834172) (lf 1597579)) (node (lf 11342766245) (lf 1135009369000722460) (lf 11342766245) (lf 11342766245)) (node (lf 7047094345) (lf 138552156323916) (lf 7047094345) (lf 7047094345)) (node (lf 1859755) (lf 140754334236734) (lf 1859755) (lf 1859755))) (node (node (lf 774698310208405636) (lf 3473791) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 91277957943850287122169870) (lf 783720896652492844) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131405532684431) (lf 126458870415456) (lf 131405532684431) (lf 131405532684431)) (node (lf 9445818464107210014896) (lf 7010483402019495477262) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1253527) (lf 425991) (lf 1253527) (lf 1253527)) (node (lf 16577454247) (lf 927837188803641390) (lf 16577454247) (lf 16577454247)) (node (lf 1008925627905540248) (lf 9298194966416557129828) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 139104664527037) (lf 6936768487716607623190) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1319055) (lf 119855693889626) (lf 1319055) (lf 1319055)) (node (lf 12819325103) (lf 1035951066443415604) (lf 12819325103) (lf 12819325103)) (node (lf 134706081112293) (lf 846761398985261082) (lf 134706081112293) (lf 134706081112293)) (node (lf 3195163) (lf 1153049058693939232) (lf 3195163) (lf 3195163)))) (node (node (node (lf 581639) (lf 3440993) (lf 581639) (lf 581639)) (node (lf 3959775267) (lf 1035941170838618140) (lf 3959775267) (lf 3959775267)) (node (lf 6107553867) (lf 1035940072535146572) (lf 6107553867) (lf 6107553867)) (node (lf 16175177933) (lf 5682263784414951669772) (lf 16175177933) (lf 16175177933))) (node (node (lf 2214731791) (lf 119852807454725) (lf 2214731791) (lf 2214731791)) (node (lf 8781505959783715618958) (lf 102266124582956) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 132505178579145) (lf 16912449656) (lf 132505178579145) (lf 132505178579145)) (node (lf 2007251) (lf 6493947549655459119124) (lf 2007251) (lf 2007251))) (node (node (lf 10268893333) (lf 13691297868) (lf 10268893333) (lf 10268893333)) (node (lf 1531963) (lf 9371909855430677545006) (lf 1531963) (lf 1531963)) (node (lf 1567320846488928284) (lf 1022418279878557708) (lf 1567320846488928284) (lf 1567320846488928284)) (node (lf 141304359002353) (lf 6936804518712649908250) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 6509830173) (lf 1080990363332509798) (lf 6509830173) (lf 6509830173)) (node (lf 1441185969646010400) (lf 8265060181606887161914) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 131407277777063) (lf 1022435873407041568) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375405) (lf 1153018272770555942) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1646727) (lf 3506539) (lf 1646727) (lf 1646727)) (node (lf 90673421238059478307651620) (lf 1035945568885194780) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 42336231399437) (lf 9298122896727891165262) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523735119) (lf 6936696424625011425292) (lf 8523735119) (lf 8523735119))) (node (node (lf 11879587985) (lf 783720902088310828) (lf 11879587985) (lf 11879587985)) (node (lf 1080961229026328744) (lf 139649520484396) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14698569875) (lf 9371972927815693402198) (lf 14698569875) (lf 14698569875)) (node (lf 8389566565) (lf 6493992585651732906004) (lf 8389566565) (lf 8389566565))) (node (node (lf 12550627475) (lf 14362386518) (lf 12550627475) (lf 12550627475)) (node (lf 4094124085) (lf 1008908577555300404) (lf 4094124085) (lf 4094124085)) (node (lf 2089175) (lf 1022425976594284558) (lf 2089175) (lf 2089175)) (node (lf 3383707) (lf 7969786161343779700768) (lf 3383707) (lf 3383707))) (node (node (lf 55528894341157) (lf 1008900880973791260) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681079912863791333380) (lf 8043744288718243676218) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642341) (lf 1022420480646676518) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309881) (lf 7674692308155511570480) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 548883) (lf 3227975) (lf 7969885253729721565240) (lf 548883)) (node (lf 8486285992611741450374) (lf 131948911951900) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466154191170060422) (lf 8412643151291691417676) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909355) (lf 1044959920468590648) (lf 909355) (lf 909355))) (node (node (lf 10403045515) (lf 3187075) (lf 10403045515) (lf 10403045515)) (node (lf 8707709976289488486564) (lf 1135032458745249820) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535523106831) (lf 131955757547606) (lf 44535523106831) (lf 44535523106831)) (node (lf 141303419363561) (lf 1153035863212032012) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10182836929063844724740) (lf 1008901983103090734) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93091568025198314593337380) (lf 102266258800686) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1777753) (lf 8486529217773582450784) (lf 1777753) (lf 1777753)) (node (lf 1024123) (lf 7674728321559367811092) (lf 1024123) (lf 1024123))) (node (node (lf 4093911069) (lf 17046757502) (lf 4093911069) (lf 4093911069)) (node (lf 12685099180) (lf 17046683700) (lf 12685099180) (lf 12685099180)) (node (lf 1859683) (lf 1022405086409916438) (lf 1859683) (lf 1859683)) (node (lf 3195157) (lf 1153025968949411872) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7158066364012550996100) (lf 3211609) (lf 1153049060707205182) (lf 7158066364012550996100)) (node (lf 11879653541) (lf 963882476215304220) (lf 11879653541) (lf 11879653541)) (node (lf 14564270279) (lf 963882478497087564) (lf 14564270279) (lf 14564270279)) (node (lf 7584194661) (lf 1044959921273897028) (lf 7584194661) (lf 7584194661))) (node (node (lf 918828891648401540) (lf 95666437472284) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 105015240155303) (lf 8043564137036567134252) (lf 105015240155303) (lf 105015240155303)) (node (lf 62127843434573) (lf 139653010145376) (lf 62127843434573) (lf 62127843434573)) (node (lf 9445818463007429755056) (lf 1153012773601722382) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1761431) (lf 125353251864628) (lf 1761431) (lf 1761431)) (node (lf 1107989974287270038) (lf 119858445107246) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 12765696388194831515674) (lf 1135033558257041510) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1153060609606910140) (lf 1153035863883120662) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1269911) (lf 1035951068658057312) (lf 1269911) (lf 1269911)) (node (lf 2089151) (lf 1144037459110920244) (lf 2089151) (lf 2089151)) (node (lf 128108474179749) (lf 1022435873004388378) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244321) (lf 6936768495413189017636) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1630343) (lf 3391845) (lf 1630343) (lf 1630343)) (node (lf 12550774955) (lf 1144027563506122780) (lf 12550774955) (lf 12550774955)) (node (lf 13758980291) (lf 119860592590926) (lf 13758980291) (lf 13758980291)) (node (lf 15906676909) (lf 6936642381429482881036) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288473613) (lf 126452763508764) (lf 3288473613) (lf 3288473613)) (node (lf 62125695688749) (lf 918828890037256236) (lf 62125695688749) (lf 62125695688749)) (node (lf 8855446076609906966728) (lf 8486484176279750525014) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2023603) (lf 8559982885914686996500) (lf 2023603) (lf 2023603))) (node (node (lf 10805780629) (lf 1035940073541779532) (lf 10805780629) (lf 10805780629)) (node (lf 94905178124558541550600218) (lf 981880384332185646) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 17114603735) (lf 1022435872064864268) (lf 17114603735) (lf 17114603735)) (node (lf 141304291885296) (lf 6789140497428692369440) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 15100813465) (lf 1135033558995271782) (lf 15100813465) (lf 15100813465)) (node (lf 1597507) (lf 8265069188806141919290) (lf 1597507) (lf 1597507)) (node (lf 131407143297191) (lf 1022418281489170468) (lf 131407143297191) (lf 131407143297191)) (node (lf 3522861) (lf 1153025969352065062) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1646725) (lf 3441009) (lf 1646725) (lf 1646725)) (node (lf 90673421238059478307602444) (lf 1144031961552699420) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5436448781) (lf 9298140911126400680014) (lf 5436448781) (lf 5436448781)) (node (lf 17114734831) (lf 8560009903114404757516) (lf 17114734831) (lf 17114734831))) (node (node (lf 1543675923) (lf 963864887183458348) (lf 1543675923) (lf 1543675923)) (node (lf 1466419) (lf 9298122878036193493036) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 1144031961552978006) (lf 48934106488855) (lf 48934106488855)) (node (lf 16913440996) (lf 1153011674492731412) (lf 16913440996) (lf 16913440996))) (node (node (lf 14698373275) (lf 14630821978) (lf 14698373275) (lf 14698373275)) (node (lf 33539064504365) (lf 1026932871938015284) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510288977) (lf 140752723230734) (lf 6510288977) (lf 6510288977)) (node (lf 3260681) (lf 7010591498306157215776) (lf 3260681) (lf 3260681))) (node (node (lf 125905692565667) (lf 1135001672419213340) (lf 125905692565667) (lf 125905692565667)) (node (lf 918844288368394372) (lf 981886981401952314) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108807456308923179341512744) (lf 1044959919260631078) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3473723) (lf 7674701315354766327856) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1204357) (lf 3457357) (lf 1153040264211398712) (lf 1204357)) (node (lf 3825541159) (lf 918836583665713180) (lf 3825541159) (lf 3825541159)) (node (lf 4899528773) (lf 9371873843126332932172) (lf 4899528773) (lf 4899528773)) (node (lf 1958125) (lf 1022431477239513148) (lf 1958125) (lf 1958125))) (node (node (lf 13624369291) (lf 3416479) (lf 13624369291) (lf 13624369291)) (node (lf 8707709976289488437388) (lf 1135033558256893980) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912858300615) (lf 123159932829786) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507057856721) (lf 7010429358823966933006) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10201768068) (lf 95666438078510) (lf 10201768068) (lf 10201768068)) (node (lf 12819308723) (lf 7896125293534955274286) (lf 12819308723) (lf 12819308723)) (node (lf 66526963769417) (lf 9371972933313251541088) (lf 66526963769417) (lf 66526963769417)) (node (lf 2072827) (lf 6125039690877872898070) (lf 2072827) (lf 2072827))) (node (node (lf 10805797015) (lf 981902375571374166) (lf 10805797015) (lf 10805797015)) (node (lf 1564735) (lf 117655797940276) (lf 1564735) (lf 1564735)) (node (lf 1892579) (lf 1022424877619511318) (lf 1892579) (lf 1892579)) (node (lf 3326229) (lf 7969885240535582031904) (lf 3326229) (lf 3326229)))) (node (node (node (lf 565253) (lf 3359067) (lf 1153035867104346182) (lf 565253)) (node (lf 15637815465) (lf 1035940071326973980) (lf 15637815465) (lf 15637815465)) (node (lf 15638012101) (lf 9371927886321861476428) (lf 15638012101) (lf 15638012101)) (node (lf 8389501029) (lf 1044959921408114758) (lf 8389501029) (lf 8389501029))) (node (node (lf 9961593089371192508422) (lf 112159112134684) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 131403519221903) (lf 9371729710346070769708) (lf 131403519221903) (lf 131403519221903)) (node (lf 101553310987325458780586000) (lf 138553766936676) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974947) (lf 1153022669206519822) (lf 974947) (lf 974947))) (node (node (lf 3825410071) (lf 139646903238708) (lf 3825410071) (lf 3825410071)) (node (lf 1515577) (lf 11677925422) (lf 1515577) (lf 1515577)) (node (lf 6510305309) (lf 1022395190134030348) (lf 6510305309) (lf 6510305309)) (node (lf 14093884496544902529086) (lf 6936696432321592819738) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12819030159) (lf 1144037459715145824) (lf 12819030159) (lf 12819030159)) (node (lf 4228325425) (lf 1080990361923141684) (lf 4228325425) (lf 4228325425)) (node (lf 9003074085041039229092) (lf 1022408385615937568) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195173) (lf 1153022670682914852) (lf 3195173) (lf 3195173)))) (node (node (node (lf 598033) (lf 3359079) (lf 598033) (lf 598033)) (node (lf 11745452171) (lf 15301640220) (lf 11745452171) (lf 11745452171)) (node (lf 14698537163) (lf 131955220676686) (lf 14698537163) (lf 14698537163)) (node (lf 1957999) (lf 1153002877862707212) (lf 1957999) (lf 1957999))) (node (node (lf 5436219409) (lf 131950321729564) (lf 5436219409) (lf 5436219409)) (node (lf 7583703085) (lf 8855364991469339918380) (lf 7583703085) (lf 7583703085)) (node (lf 8855446076609906933904) (lf 9371927891819419615318) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1859795) (lf 6789122476433113088020) (lf 1859795) (lf 1859795))) (node (node (lf 14563942553) (lf 1135019265209892940) (lf 14563942553) (lf 14563942553)) (node (lf 105016045559963) (lf 9298167915131978907694) (lf 105016045559963) (lf 105016045559963)) (node (lf 2089185) (lf 1022399588314824718) (lf 2089185) (lf 2089185)) (node (lf 141304157569248) (lf 7969732118148251156512) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 2617548835) (lf 138547391594616) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 119859250413626) (lf 14161584323) (lf 14161584323)) (node (lf 9076870067985174806694) (lf 936838889090973732) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375413) (lf 7231952435987167510576) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1384601) (lf 3391859) (lf 1384601) (lf 1384601)) (node (lf 95119232770189) (lf 119854821228572) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082829) (lf 1008919574282502222) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040911055) (lf 7674584201973245181964) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403094675) (lf 1080958477495304236) (lf 10403094675) (lf 10403094675)) (node (lf 3959840787) (lf 9371927868729675431980) (lf 3959840787) (lf 3959840787)) (node (lf 14564384979) (lf 1008926171352268890) (lf 14564384979) (lf 14564384979)) (node (lf 8523800679) (lf 6936768486617095995412) (lf 8523800679) (lf 8523800679))) (node (node (lf 33537319477275) (lf 15033171975) (lf 33537319477275) (lf 33537319477275)) (node (lf 68723570860077) (lf 981897974504865844) (lf 68723570860077) (lf 68723570860077)) (node (lf 1585320401054597152) (lf 1022407285298987028) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3195149) (lf 7969822190140798730272) (lf 3195149) (lf 3195149))) (node (node (lf 1026915284114751620) (lf 1026916379263352860) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1026932878649892996) (lf 1008908579166224442) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1080992019110461608) (lf 1022421580829409328) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3375425) (lf 1153030368069730352) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204359) (lf 3178833) (lf 1153029269363392572) (lf 1204359)) (node (lf 7046766629) (lf 1026922976333217820) (lf 7046766629) (lf 7046766629)) (node (lf 5436416069) (lf 125358016593996) (lf 5436416069) (lf 5436416069)) (node (lf 1958115) (lf 1022424880303865918) (lf 1958115) (lf 1958115))) (node (node (lf 80999653353768227677749252) (lf 3359103) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 34637904994319) (lf 1144046255204073500) (lf 34637904994319) (lf 34637904994319)) (node (lf 14027448463) (lf 14630715482) (lf 14027448463) (lf 14027448463)) (node (lf 141303419314353) (lf 7305586271203111387150) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1252047977019793414) (lf 112159112134708) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 12416508055) (lf 113261375242286) (lf 12416508055) (lf 12416508055)) (node (lf 123159866687688) (lf 9371981940512506298464) (lf 123159866687688) (lf 123159866687688)) (node (lf 2072701) (lf 7010483406417541988374) (lf 2072701) (lf 2072701))) (node (node (lf 10805764239) (lf 117656670634070) (lf 10805764239) (lf 10805764239)) (node (lf 69823216705583) (lf 119854821228596) (lf 69823216705583) (lf 69823216705583)) (node (lf 57731139018789) (lf 1044959918186889238) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277079) (lf 8560226086891635212320) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1613957) (lf 3490139) (lf 1153049061915164752) (lf 1613957)) (node (lf 3020251171) (lf 13825064988) (lf 3020251171) (lf 3020251171)) (node (lf 1663051) (lf 9371954907919625748556) (lf 1663051) (lf 1663051)) (node (lf 8389500973) (lf 140752723771472) (lf 8389500973) (lf 8389500973))) (node (node (lf 13892968591) (lf 1089564) (lf 13892968591) (lf 13892968591)) (node (lf 7010555477762724118670) (lf 981879282806980652) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 123709085573321) (lf 139653412798566) (lf 123709085573321) (lf 123709085573321)) (node (lf 679987) (lf 5903633724897170210836) (lf 679987) (lf 679987))) (node (node (lf 5972893717) (lf 1080966174076698682) (lf 5972893717) (lf 5972893717)) (node (lf 8120639529) (lf 8265105211006091182126) (lf 8120639529) (lf 8120639529)) (node (lf 8389402701) (lf 1022405085738827788) (lf 8389402701) (lf 8389402701)) (node (lf 17249067255) (lf 1153009475872096282) (lf 17249067255) (lf 17249067255))) (node (node (lf 855771900466610318) (lf 125353252028516) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 4094107681) (lf 139646433427508) (lf 4094107681) (lf 4094107681)) (node (lf 57731273252903) (lf 1022421579755667488) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211559) (lf 7674728330355460833316) (lf 3211559) (lf 3211559)))) (node (node (node (lf 79791760605869320014184452) (lf 3211625) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 26941055131685) (lf 16912449564) (lf 26941055131685) (lf 26941055131685)) (node (lf 8043708269824413548682) (lf 8043744299713359953998) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584210991) (lf 6936669403027247153164) (lf 7584210991) (lf 7584210991))) (node (node (lf 14026940559) (lf 138546786828293) (lf 14026940559) (lf 14026940559)) (node (lf 132503030849709) (lf 125355869110316) (lf 132503030849709) (lf 132503030849709)) (node (lf 6107586579) (lf 9298167937122211463254) (lf 6107586579) (lf 6107586579)) (node (lf 2007157) (lf 7674566191972782178324) (lf 2007157) (lf 2007157))) (node (node (lf 50031738724379) (lf 1026933973664432206) (lf 50031738724379) (lf 50031738724379)) (node (lf 9224227824150620029082) (lf 9372026949020989390894) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1794255) (lf 1022413881966198798) (lf 1794255) (lf 1794255)) (node (lf 3326211) (lf 6936768493214165762080) (lf 3326211) (lf 3326211))) (node (node (lf 12013854883) (lf 918828887084204060) (lf 12013854883) (lf 12013854883)) (node (lf 8338874188302428700867) (lf 131953878499386) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273498665) (lf 1044959919126413348) (lf 57731273498665) (lf 57731273498665)) (node (lf 3178809) (lf 1153022671488221232) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1138699) (lf 3252619) (lf 1138699) (lf 1138699)) (node (lf 103915728511117) (lf 1035951066443415580) (lf 103915728511117) (lf 103915728511117)) (node (lf 130305886822541) (lf 9371981930616901648462) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040714415) (lf 7674638245168773726220) (lf 16040714415) (lf 16040714415))) (node (node (lf 12013723795) (lf 95666437521454) (lf 12013723795) (lf 12013723795)) (node (lf 12550824099) (lf 9371972904725949218860) (lf 12550824099) (lf 12550824099)) (node (lf 135804250415303) (lf 9298185953719744233562) (lf 135804250415303) (lf 135804250415303)) (node (lf 2089207) (lf 8560081965106489327636) (lf 2089207) (lf 2089207))) (node (node (lf 1946378261) (lf 15436128358) (lf 1946378261) (lf 1946378261)) (node (lf 8389107765) (lf 14362001460) (lf 8389107765) (lf 8389107765)) (node (lf 17248821457) (lf 1022420479438716948) (lf 17248821457) (lf 17248821457)) (node (lf 3326221) (lf 7674692299359418548256) (lf 3326221) (lf 3326221))) (node (node (lf 88859811084653856798556166) (lf 1144009971319816220) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217785703672605851654) (lf 9371972912422530613306) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1080992018976014504) (lf 1044959919931719728) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3522881) (lf 7010609525898806263864) (lf 3522881) (lf 3522881)))))))
set_option maxRecDepth 524288 in
private def p30364 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44960bd8da08fa344943e85051a0a20f1a832c24520c946167728e7102f63cfa861c66d0d4d227e39090c3113d206e439881a8f97079c3e5518385e20c3a8c0c30f10a7214c43987dca2ff00e401e82df04960a423e5c6eb0b2218ec166823d06f6168c1338851110e1f2a8b8c2cd22e1458e8b1805ea2fb0ab415a8362a2f7017c8b180a2a2f309541d082c8a2ef01a403682e4a2eb19bc3a25019807200f4353862305213de680c8fb70b3e40327b8cf790b3e3dc28b9d07b0fed45c611e82a4a2df0be4196516d90e6214a3adc0410eb545ae33085c08edb21fc3b6805e8f6720940e687f50f65453602f914d03d145a60a5807c855f0abc1075167905a1e66447879890ef225c43b86c092bb123c277895ca2ab07348aa879c905f20bc3c7c8910f1d4596210851ca2c7454c3b551618a6a14e460e515f81de04728aecca1216732b42998c268eef42cc3bb515b8096013419a51598dd621e644388790d811f6644b87d8a2af1eac3c0c88f0f0120c6418915590fe1eba410c82122a722443bb515183760cc28a7c04b009a0cc28a6c7b70ed51dbe02f876f1065452e02482c8a293037c03e5147a0a20f128a2c15900f9450e16f91418ce60b1289fc137028a13ca89dc34f227614ba89ec30105fe43c2882c7190cfa441289dc7f31002210286dc7190dfa19d43a24829910e20a2430c6150d0a436c430481d9096207287ec65b0df243f289cc8010fe52176439885c854f0b34153489f913e1fa439bc7110e6e1aec1a55137a0f6224a89ac68705960b02899c07b05d9435631a90d4a183164c86051318dee198439a512f8c4a1b5c298512d87f61702895c5f7225308d41a251278a160cd2892c8a10fed448e1c19121859a0f2287ac43700f9412e38e904906c2412c17f830121e941d638e872d0e5e1b2483a47a5911e1e9288fc76f00bd412638e862904b2096c82447e386861ebc43f87e28fcf21143f3511d89ba13ca88dc5cd0bf51d9e3b387c6912b196c39a486590ca18523b0c761112944662578688a22f0be4865511582f20f22889c15b0a3d444612a862aa21f43c43154837914220da39dc7110e75443620484faa217199c39d4849912a225c3fc47638ec62122831c71d20c5439612d816b0a470e8c872451f8e3a0be41d1835e85d3147c03c852285cf0ba403982e688b31c14097833488ab116422a802ea2131c4437b86610e6d17162c985c4a20f1d1c3a2510587521d12881c3ad0e89440611682270b6d43fe2cb859b041d43f682c8734a1f71d9c4308614a1f3185444988a110c120fe3b1883ea1d7056c38e90eaa1ef225c41c50f588ba116c01750f3849e431e38e82f9218d43c6229844f005d135626a8838a1df0e34329828ea1db0b5c34350eb874e0d8a874c85b1149439e2cc859b005d439638e82f906c5438e37c8734902f21cc40b50e18ca21cba86fc895112e21b23adc75b0f0202da86ed04f10d5436e450886aa1b3195484f50d78e221cda86ac2d70d11434e2ca86ed0c9616da868cf8f1e1a061474550cf817e09541d382c4a19b1654327909ea1971c14097832ea193430c44f473d8e221cf242dc88710b5218e4318614a1830fec2e2473d847a0e74166873d21820a92863c3a306b941de83b873c8e6b1c4439a50c582b20d12861c8a111251f4e43987d2a1831f4c43988a6a17f03d4089476f90d21dba85ec2fd0dba040419750bb87a610322e3c04d0b8e0acc10750b9807a089c0ec81f4a16f039c0e940a7807209fc05350b58f1e42ce44887aca08b03ec07c86dc822300ec17e811089f71c0c82244f789ee13ec36e4f959f2a3e5c20c8f9ca16342c47d184271f3942c621484251f3d3e5620d84251f2942be01d815100f942b62cb85cf0c5542ae0ec81f0a153013c1ec844d08150936026824b049a083a853c5950b320fc2852cdc308323712851c4a307b2102a850c42b085a120284fc71d049e18aa84ec039051211f4055509b809a08ac03e509981ee0544088509784961954284c4510c55141628485050db94256216849b09ad424e027843100f93e9e7d386831f41424613f82eca11f0a14844508d81ee0442845d0890152195414750898072029a3dbc8910f6d202e447880aa10f1c5c32586ed0e55421621d807c90eb224c3b387e910ea0d2c30886c0a107180c30486c1069621e444387eca10303d408a507f80e2148283ec16902da00ba83dc8a10fd113563b088a2899f133c03a84d4a09b0b3482650798e220e7c33482450e7641de835834e8b4b1644375863b0b4941d630e835c8b6b16542da50738e0a1b72838c71b08a214c2837c7170ca2114439886c70a611ffe45583c90ecb1d943ff506d85f21b72833c6e90c7e0e2439050618e3a0be41ae47eb8e22419c3b3889320c21fac3b088a30e721cec35886010e4141861a686b520c141ae4519069912e1faa833c7110fd2227c1a686bb0e714196178834aa0c70be412a835c8b4b079c2d25061869e1824390505f886e17f282ec781111e207a82dc7110cd208f439b90598c2a228c431c89710c5415e28886f520ab1b9419d870ca0a70b34334839d078a1cdc828c7f7209f228444f504d838e0e041e4504b8a621b6c1b050498a62411e27284e7005d41162cb8679041a175a821c3d90825410622083fb092117de038807705d917d62fa807b0bed) (ReplayFast.packedGroup 6 0x121421583f2a47f348c2ee8d16a47b137465147d18fa20f12432c6f7221243a443250538856414a91dd1b3247320d4452523783ae07a291ac27d03e548ce1b3837b06fa2772918c6ed07e61202917c38306da0dfc55c522d807e00e424244f587f213d2839c71d05f241ca915c153022d48a63648360a44f0be49075225877a3dea848d0910589488e07080aea4431e3c3cd521f8cee18aa90ec0d9015d486e33490d6a43318741b0521785f20cba90ac21f223d44161d48255220a1b3c1b1520385f20e949019204a4270bc41b3834ca42301c4175520f874209541b1520d8de21ce2905c8330a35482664785111981481e1068334a40b1bfc1d28744a407188c1b1472b8ca61caa900c1e30b45102633b8701081217428ffc1e70dd6168a8fec61306a547ee1b98868a3f319a439d48738dfe19f443951f78de621e28fac2fb041d47ce12582c4a3e3092c31551ef88aa18aa8f6c087005d403e335900ea3d717642e951e98eda1e128f3c07b23cb01dc29451e389ba323a8f0c0e10909477e2ec85b6a3bb01c426c51db850e18aa8ecc36923af09041a751d58cfe18aa8e9c24f06b947460459088a39f18fc1c18720a39b180439a51cba2da1682864d0c90e4147260ee81f0a38f0f4c20551c58cea1bf42eb85d1045a17fa8e1cfa11f36123c75551c1901a1ef41f351bf87ca1fd402f51bd8c961bb43944827904e22028ddcfa51f3613bc79251078c96441a8dcc761110546de0ac8528a36b08e42fc51b38dc6177438551b1847217f28cec76b0f8a07f28bec2190ed945ee0a88112a2d709541ae4f5b9eb616fc7d1515fa08a044a89dc75d0f0544b608e87990ebd441e37685b4a2071944394487b895a21ea87ec6510e5542ae11b85f8a123036c03e508b8a221c22841c24506a5419611b85fca01f08f44284fc99f9216fc807505387a6103a820c03122f5228638a913a912f1c4487e48918b2a4672447c03d2155221e01c908a910b1814841487f8e22414a43ec6fb22591cf6334873c90f7198c82048738e32440a438c71d22f921a638a906490cf010c8af48658b2645aa157c04d055d215e38c9106909f038c848434f8e2a0d3a2d0c5910b41042e019810a8b83164c2e041eb806a07aa0f6c03503d907a601a81e887cf00dc1f343e5806e0f921f4c03707d1027e018809e814300c405040a38062028a08ec043023904860218120823f010c08f411b8086046a087c033021d02d602080b4816f010405b40b9808202e20ffc04503fd0806022820083fb01140fe43eb806e0faa101c04504050436019810c87ff011c1ff4401808e10021fec04707f91ce638887388b87164c2e147c9912e1f22425c897109d209e450885690232284413480790d2201a3e1c8690f851ee643487b88ef721a43bd478790d21e1a407c86910211f0643f87c08f3b21fc3ce479190fe1e42400c87f101d1f3e40087ce9057212c415485190e62192422c87310e120d644388848fb7221c3ed4809910e21423fac7f5101120963fa8834902b1fd441248058fea20523eac8450fa91f1642287c48f7721143dd475d91221d723dec89110091e9e44887a68eb3223c3ac4773911e1ef2360c87d0d811dc643d86c08c2b219c30a405f8ee6017a3b5c77100bd1da63b5805e8ebf1da402f40138ebe004a3aec75d002541de1cf86690e22057c12290768fe71fcc40091af9156435a41cc8a3112e20e4297510b8e22442a1a5c71506950d4e38a8352869b1c541a643518e2a0d42297c7130a5d168e2c885a2a347013c8d151758e3245d28c7c647231d461e3239186a287092c8a145c78452171a053c0e3014d44062ca9100a17f00ec85f50bb809e42ea877c24f21dd433e33f90cea1c31c5c87051ad8cce438a851c04f2145426601d9098a11b00ec846509d81ca4272107c04d041d103e027840e8827013c209440d809e1032205c04f081510460278410a087013c82147458e321d120f9c03d03e50d8e38e83628a631c6c298472d8e2e1cb2056c039015902a601c80a883c3166c0f043df8b320f7a08ac03b0229030602480c08baf165c2eb508180764202055c039015502be01c80ae822700ec08941178076045a2dbc5950b6d17562cb85d48ba7165c2e945d18b2e17420f8c03d03e107e601e81f883eb00f40fa41f7807a07da1f8c03f07e10fbe01f83ee87eb00fc1fa43f3807e0fca1fbc03f07ed0d7638e835c86bf1c741af43618e3a0d82833c70f20cd16e62ca85b88b7716542dd47318e2e1cc2397c7170e5d1cae38b872a8e531c5c3944021807a00828bfc64922fd44be38d912ea1ff013487f50a7807e429a3acc7590025024e049862a87b7103c2cc83db0db946ae36e8107234d138627084e3005d46a67c290250aea409a8d3c6270c4a02648735151a2a20cb28d2cf8520060f0c7f651a387b21032161c049009a0b0a8d0c63b03ce099a8cfc2f9074611628cec59b0c4e07d41484fcf9d760a747e7519b9e8a05d474151999e0a05cc7a4519782ae074a8c8d191184d0086032802103e9465673481911db53a9e7c38ea7091e3e228c9c19d0b19464652f853b1941463e33884bd0d55227e827884c8fd31c3c44f47678ece1fa28c6c6e70c6e1c863878720892f125c856518b861e099c3eec7dd0f9b21cc3e651899f763c2c1849002a30f00e401f84c90915)) (q (ReplayFast.packedGroup 6 0x4daa4e0c59527262a6c29b89cb13a2176c4e0938719f9274668389d1270d272e2cb8d0313964e1a54dc5950b2e2a3454d85db15294e4e2cb85950bea37242b885731c8238f42b48567087241fc26b539182a2045a9c7c5950b2e4e3652d938b94b2176c52b53898b2a165c5078a0d0bb6282a9c3c169225d4e1621980e508f613621a6c8a320d20d329c1c11301ea0cc29c0cdc902f2062466e8db11b12018c846537f8312063469c537b83124dea9bece0f078637fa9bcc5950b324de29bdd3751af94de621a83f2a6eb05e40c483c326e94dde6e7859f1c0d4dd66bd908d1b454dce9b98d3f02f2062469e93511a714dce0c68181032236849a88d749a4334840aa806903a54dc63ed9069062205fc9094cf38c4a1b5c2ca859717e62e9453e8d0f2212228c834921302b6057c2988cf2a6df05e40c48daf2132361a66ec17919b905b607284d082d305b40b490e6a6db08c40fa536b9b7636d41848d74a6d31b149b3c6530e51348e6e58e1107863802690cbab258d346e16f86a69a271b143944cf7875e1d1266ecdb1031206346c48d5118ef03dc5fbc08921cd2eae03980e701c22242541c07303a5104e1c686c50ca62eac5418bf70826348439485971a36189436b87471a461bdc1cd866121ae228c834921302b6057c2988cf68827165468985971a361a042ed85f50826165c2ca86810bea346c68985db0eaa3912209c5971a3616642b4856718ee104c66e83fb1c6d4d9607584d6a6c71bb4398511b8cb61bc486b4eb78862446a750c0431d6e3a823b7c76f0a314d8620d83d10802146c4078832a23708b488d535f87a60fca9aec80710654d6e0a68ebb8a0210bc2924eb79d6e068c7554eb7808a3abc192831f1d760ee475b53598f5a1e3c085535781c64222278c4dd09e14d5617c8703065d4d4e17f825906b93d062dd82330b693bae7a08e7502f63baa9a8c15321194c263719308a69f038c0758484a3c303a48f0534d81c2121a9a5c0e7232d4d260ad934789ba14ba980d301110107e611881f8a68b1914397534382b64d06297933f907e22a48d646afa1921cd2356c6af0c2e1ab299ec64709921a9243ec59310f94cee3a39204a67319bc90253338db64cca99bc761254d4cd68e790df21d93e267b28f89076e3dd2999c4e509ce05bc1b1825904b600ba998c5e70e114cbe3298730a65b0f842d0506d8e3a41b2995c20f06594ca637f866f075e215a985c63b0676079c98553278bb61964876532582de147a991d0d70c1e0d2a990c70b263f20d4437531d85ae099a8c1c33b230543b631a90ec8ee321443b8531ba472435a98cc74d22054c5e32d839b24e54c561fd91ad114e206c2485313a2e60f12988c24106954c3e38186dca5fb196c37885e725fa435a981d303114d212e425886ca4c34984452530d8bce4c2e2d193070e154c262f385a0a60f212c44151cba3962222900d16d24014c1682790d6a60721143435301a09e1cd297fc6e906e61c8286ed0dd0e694bf686e8684a52f4a5c1f752fb854607f297cc30903d1487e207840b2152487a97bc10101fe1b7297ac44d0cfe4af23c5c8050f154bce06580a10ef2200424783fca5e319e416052efa5c21d7a245c0ef021d120e245861b09051ece06a87b3096d4bb617f825906c14bae20b83d1021a4aec1f252e9829e044a973c2bd25794b962df81fea5c7193c2db52e18f32046a96fc03101a21d7a27fc5c909fe103a96ec61d0c52121a051c18501454b6e078817302194b5e21e85fb25ae16ea96cc1e507d14b5e2fe86430bf54b5602e8059091e0ff408f92d3900a1e8a968c3d107c91f561848b8485bb1dac3ea82dc8eff0f943fa877ea59f03ac26c52cd81ca135a965c07b00ee1482908c07724214b2608d800d03f94b1e0aa81d2a58b055c95c92c380ea074a960c6170c42121a95fcae50a222b6295ec65523e14aee3fa8796a573055c29352b7a0f64ad63fb83c6a5671dd43c080b4a56301ec03984d68eb702143ad52af81ce0bac03b81d2a55b03848cb52ab883a1db2954c0eb09ae01ec17552a78c621ba41bf8720a54b1c0c33c820d0ba54a8e30d8629051d4a8623b847d0c550cce10e8035008604dc88f432b86661b3c195529f827e03bc94ec4ef02394a6e24e80c0a533040c044835902e14a5e29084bb08154a5608186dca52703bc0865291846600a482287958b5a07d23bec05b00ae01740f487bb0f2a1df40858009013d4a3e2758520a51b16bc1f9528b8936142c2055289811202a2943c10d0f1a4a163cc8866a5071dcc3da52818f1a1dcc100527f810202dc0508783a2a61e0a93ec2fd005d493692687848f5303cc0b2811d0f3a1ea293dc4f9081549e62d583f28e6f413c83d8736a4ef1fe43fb9069209e1cda93ac6d90d960cc2939c71524de49c642887ef114e1cda937c6b70d7a49b686b926ba0d60d2a934c22f03e9499e11881f2a4cb04d492880f30f0a1e7408e50f5807e43d2007d11f00be1e7c402811d001e0ff2931c5af07ed498641a870aa4bf1bac3718b8a89e31bd428884f0a4bb0dac50a525b8c02435a92cc6bb0695495e079811aa4ab03240638f64a4a705441a25251810a02da927c0d501963a8a926c79d02353bb60198037006a3bb2925c7030bad49261b59076a48f19a412287e8a48b109471e524383ae0802920c5950b32) (ReplayFast.packedGroup 6 0x33ce17883650b2e1d1c68f839b078e1fec9b887f897e724ac3298d21082624b46e487bb071a16542ee8d111b9633cc5f9492d8b2a165c11c85fb00f20d12495c7bb08260e341b28653125648fc49649ab8b2a166c9b6492d88261eec4958a81135624b2540c5950b2e27d653f85dd14f924b60e09373031a353c3838d46925726ac9bd87bb0826194c6a889f51502383c19d892d125633745044a81846a494c6c4818514a927d631385950b360a449b6937c93574dec0e087bb08260e343298039050a09fc4d593ab1bfe0eec7228e23270247943a383ad15020b544fa53ab86ca48fa9bacd111a1e179c68c4d118bba1784688523f8b2a1b1439493750bba17845f98d1119e71d1c91f839b19e54dd619b85950b2e2fd46878ba714fe1b8c2f38d190e8e347c1cd82f1031205e41889213214f41ec3eb49ab8c3e165c9be89ab0bba179c5d38a7f1a320cec9ba86a926ee01e485349ab8b2a2e9453e89ab067606240bc8d7d18ee36929bdc7bb08260e342ca85970ca64eac2fd8079068a165c2ca85f50bb21b14394869f0e8e4dea9d5c5970b2a17d436286530e521d1c11b823900ee104c2ec87bb071a4dee8f29375a6f64dd40bc908d1b4947962ca859714fe29f45048a87143a1bcc371839b13ef0cec93091089123008c05447bb8b2a165c3dd89f7087222448f285faa71312742064e0b8b3e37026eec33b2711288685c9274943f04d408e48918b2a166c3dd89f70872104c294807703ea0564915859907e6287c36286530e523774510889126ee35f40c48a569bbb37246c489d11bb922462cc859507e61894448848904fe288419d8ddd078635ea6eec189140928862ca8dc11b6a4dac2cf8b84912316642ca83f31122189c26c86a3052202a40448a211b8235d46da8da126d6167c0bf8a0a94430cec0e38a0493ef287c3dd84130b2a166c6ee807900f610ec219834503ea045c4fb8e0b0e0e2882853c47b214d4ea60548023022537762cc859507e6287c32987bb1122104c30f86271bba01b403b93a90a224eac7058707191a27e42b88dc11b76426c11a8231063636dc6dc8db51b7e0b042cf829b16654eae3dd85950b2e4eaa9d4ca1f0f76104c2ca85971b8e4ea472093ab8bea1a744e553a980ee045c6c385950b2e06249d2ca590bba295a6eec5990b2a0fcc2cb859b03ea17ec9d28dc71c5a3774720859f038e295a9d2c5110b2e16542fd8e0b0e0e28846468345029627e2646c5950b2e32342ee8c8a9c1715c46e44a218ae236ea50fc6530f76224420985950b2e166c2cc8d21232e074c03c80770292053c0fa85fb07e627e44fb8511191a2dfc64585dd13a127de4fb8e4093f31b2c36b85970b32143424d840c93ef16547168ddd1c1a361c2cf87d48f77104c2ca85970b36194c3dd8d2113822eac8cb81d300f201dc0fa85fb0c4a16542cc83f3090227dc4fc8e2d1bba38ec235859f183d27e6383856f1c1527de71e856f1c811eee209865327461eec4fb8dcb0b2e16542fa8a1f1c8927de30f85950b2e1a9435582e3087a17ea3ddd3a308260e341b2861f0b2a165c32987bb16e2429450f87470d520b7c165827f26e627dc54c8a0d144227e41cd86690676091493b83c4943f4e940e393a693ef17743798a0b1522287c4fb86610736435c8358868a74f16542cb8a930bba2a2a9d2c5950b2e17842f381c7151142962b98e3c96e316542cb843d0bf601dc11c822d0a4e13f493a47bb8b2a165c12e8dc5274a341c8528dc3008e2dc42fa869f273e17ec6dc8db500ee084411c822d01ae00d42938dbb1b6e13f40eb8d8f026e1dac19d87bb03d12dc69d285950b3237249d38dbb07e6371431284811b8211ac19d8b70a74f1b2c30f86d902b20d14293822b046a13f419a86a90e861d525b8c5950b2e2dc42ee8b6ea74b371431285950b3601e403d843d086a0d140fa8dc9090237046dd8db50b3e11ac19d8b6ea7474e849ced39d1b8d4e862b985711c754e7e2ca859b046607d29ccc5950b320fca448c06900e6039407588909a0f165c2cc84f9081d22ce14e82dc916322c4459807c9423390c71f85751b95272e039807705c608e40e98d2291b710cc1f8452d85c608e4353441388260e3436286530e52236c3a393990a5a272c1b2852d05c6150429b8a1100ee071c6dd8db9076e340c8468d75032234fc142936b1715340e6df86250dae165c2988b9f1a16340c5f7910911460eac8348869169d2846171807300da187c31286d70c4e165411c823127021aa414881c71b6a28442988cfd186a167c23d8dc094230224054847b1a0d14b631286d70b1e16542cb8aa3142228945468a950e220e6c17886eb0dee442445288a310f241a4909815b0a6214b453b49cb8b2a166c0fa93990b2e16644e5834500f201ac2fd938107e6071c683c5951b6a341c6e049cba732272a8a7c6cb0db2453a9cec56f1b8931de01d8c7693972e2c2ca859b03ea189436b89cb022a03dc298939b8a6e327a9cccd21272f27045d5939583a601dc0a493938d961b642cb859b065e0cc41d5820e91b71b143298729082616542cd88db1a4227045d581d300ee053c0fa85970b2a17d46608cb5171632f42ed89d0a70f1b2c36c83af065d341e2cf8cb493a3377c6c483091c1d2706034806b03a5236e3aa89c100da00f401d806b1266236c1a289cb838e))) (q (q (ReplayFast.packedGroup 6 0x1d7c3cc928f023949ee21c849b24f546fe02383d1237d4f6611c85faa7af0f4c829840b25b719dc2e9408d82764b6a045c08b011a18aa9eac439029a13f4290528d886e4a329e9c2a30169223e113888ea7a3123c05b53cf853a02d291fc033247d4f36019813f084a48fa9e5c3d10b7e0ffa9e4c0d92111128601c80e100f9126624c84a10c554f1e1b3839910d146463708720a2bb0e6c12087368a7314e48ae8c970a7e306a29cd16122b90ade8c882b714a6151460d42b78a7a14e451642ad855a0adc31553c581e205fc97553c3882a01d440192d108c202a2137c0f10612042a132c2650c1209ba9e0c4310b9a468a418c1cd106214629dfc5ad21714ef60eb80450ed21dac3db87c503d20b340fe53bb8f8a08029dcc0350272010c2149214a76f04d4079915502354ed6078817f276704fc086882f0a314ec6252840aa0ff01d483f53af8426075c0f65221a4420432002c80f223e00141fe53ad89ae134432384888123024415680c0a757062485ac1cd216a04329d3c42b094a471a842c0eb21094e5e01b8421223d4e0e04280b4a7031bb40fa537f89de367a051c0cd0145381604790e69afb031c9324bf7997a2fda6bbcd771b9e38141858d7ca6f7031c6b45377a09e1ce29b9c6831b894dc68408d8ea6df1784658536982664bf6077811aa5f31b2c36c833522b604a48d352c38d961b640d2819f0669311e2ed8c46a567177465d4d199a3238bc20f8e3ca50b0c2c91b52698d3e17d291fd11f0f26043291dd2850ebd479601e8039052946d606691678106027a8a6d14d1c0a0f046f8514d877e0f0c6f950bf8b2a166c9344e0f82a614a26eec079258536ce073814f03a535fe0d382c89aef36cc6bf83051aed36ce18383091ba135e688f87e5068535c607081d29aa701dc08b4d219b7636f41de8db88827194c36284130e61347e01b80351ba9346621384231c55341e0eb914c9a0716542cc83f499e7033406a8d4c99d328dc2ee8a34991b32346484ce3806600dc6c04cbd803a01840544cb5838e4e3a601c087018122ce34188b28f7710bc683441388261eec2bd93689803447c3d881cc97fb1e7c08e4bf59b8205cc6d447bb8d8a194c3dd872897e71a848da4bb99b0613bc6b84a8980e601c41a247bb8f76104c2cb859915122ebc2a8840e975f01e403d834495131eec5dc84130e9a1d242bf8551125a2a244d585950b3209745fa8db51b92370c10f8baf1b6e16fc0eb8bf3040213bc3df8d8f0f6e052c0f583450b3e01ec1f98dc0975f24b46e4831f1b1e13bc5d74bf5925a2a2419b85950b2e30045fe84ef17ea29ac5338a6514de1bcc91d913097eb24b45448c0109de010c601909917e9300e544841b028626ac12e937f007209fc9c08bf30b7e06242cb859b1b0a35ec6bb8d7901aa088c34180350456083c14c82dc97fb38dc9c78bfd031242646c14c01925a187c3138c01271e367c0a5831f06360d146f78e23046a37fc160829b13e53006600909926fe00e40448c03009603f48734c03831235c2600c18902f235cc8408d8c97fb05e46d54bf5831205e49c88d7297e716542cb8ce319d6179c6744bbd8c5e4bf2544c5950b2e371c720936f15112ee6209858326d12ebe6468bae976f162c39447bb8d8a194c39487bb0b06104a5d9c19b032e0cba5d8c14f022d2ebe2ca859719822e9665a85db19792a6e6128c210bba307a432c11d22ce14623ddc41310ca1eec6dd85950b2e17d47078ba515132a6c9d385e10bce2a225d2c18d031205e46a38d7d14163692495c74d0e511eee20987bb10cb1d349b447bb974a21943dd83c312564dfc13f81891af52e9643287bb082616542cb8dcb1aea1d3449581911a7e0a1413f936b1b722e945dc8bb30bb62ef25d2c5950b2e1c1c6e385851b8a1a0c5d885dd176d21963dd8413071a0d944328dcb0e9a1d244958ba71b42060469f827f1b722e943838baba456371a5d2cda1125616542cb83b71a06057c6008bfd0bb6300a432c7bb08260504432874d125605e41e1818d174a34f45d3c0f702292e9613f8da3141742340318c769257377454d4865882615b4362825d2206045c08a8071004603dc0548db31aa605d450547bb8f7639143dd8dc90282104c2b686530e9a1d24432803b270224ac5d2827f26f92e96313825d05223544066803b141636c484680f700c64844873829900fe023c04f92b31ad9282e0668083013e272e3bb81cc925716542cd90b903ea01dc85f927490cb37242ca859b1b12062443289d103ea08bc9be48658b2a165c5078a0d141628541e183b90cb2442431793028f77104c2ca859726d21d342fa44138c4a16542cb86530f7624ac5f98ba5272e372420985fb087610dc6e28dc1090211ac60e441392562e943298bf3272e372436586d900ee08b49c1892b0ca6104c3dd8bf3174a4e5c6e4939f1b6a08b46db81d7008a08dc6dc8dbb043a00d42cb85950bea2e9c12e8d7526d604f497c87b50f6e0edc4e587730d3a1d1c0fe8dc5175e0b4c43284190ed12e965f9892b0f76104c2ca859b0b32194c5d28dbb13822eac0e9807900ee07d41f9937719492e962ca8597174e177419d8ba4974f0cec5d34bf392561eec209838d0c3e16542cb8653066e34844d58db5125a37245408bf317ea343c5d386e30bce167c68c8dc119e61a94688c4332731) (ReplayFast.packedGroup 6 0x8c00f8017064248fc7f180c300fa424c21d8fe51fce4bac068846127f1487e6f98df5027e04f47f48fd327ee130e28193be867b00ac02380451fca3f0c09684310b9a103a091c2931e4e007c00b833d09863f9c21d812300f9130e1498f2701fa3d0c77b921f1fd2053421e84c2a43f03540b9813b01da487a19ecef705263c9c07e8f4302e604ec15c80ed00ea01c4061833d1fce130c7f4921f8aea42d2261c2931e4e13f4292433d818603f47a181730276016407680df1d62010491f42b985263c9c0158415067a3f941908fe30842107c7f48fe7029a14049ee840b09861482149c02b05723f941908fe30526108420f8fe924f63f9a401c15701d24f722d7c75f0f3216a6076811a85270ae47f283211fc63bdc01485af03e24b542d4859d086204cc021803300b203b4011802b1be637d496c83eb10061ef43cc8769052609dc054921f25bf13ac08e42939cf60a4c06880c504963f9c94d8eb0a5b3008c23080a908e239ea96ac133008600cc02c80ed01864bba948c071094203a473d846d1fcd4a360688fe68feb04cc076802907a207d42ce940c8f2b03b43c685cb8f324a7215cc2b9067b105c1908fe285733bdc09980430066016415c8fe9087a0c847f183d1067a017c3fa85af0b3a0fa22d7c02903e90cf600f8017018601f40ab8f5f019a03540638e7b1fce3ac42bc849f02da06cc23093c51e850c9e2bd86aa86474b4c200432180564a3215cc02900560c9c9c0405d8266010c02c8023087610dc7f38fe325be4f0c73d40598052084402e83231e4e0c847e9821d044a3ebc7f58059086210f421b8fe51fd23f8c15c8ef7064f07d42ce848a85730c8c79383211fa608947f5805908623f9421e8fe909de10dc7f183d108763f9c10e8faf042e3f0c6f98df525220c9c7f092d51d62069c9ff405986423f4c1128feb043a3ebc10b8fc306463c9c02e805900aa08440768029005637cc6fa833d01ee03ec9488f430d86172c96c82990e0a17ec207859d0b5216bc7f28fe307a2046c3cd879f0f7a1e1c1f3938308c23ac415c93e3052607c219ec3211fa608947f5821d1f5e085c7e183231e4e01541088029005637cc6fa8ef7251a3f8c0fa87950b3a0cf410782fd26c2503c36e8705261d503e14c83211fa6085c7e183231e4e016402a80ed1be637d43668105217a3d0c15d8eb1281749349c1536186423f4c17e82251fd60c8c793805d005637cc6fa8fe909163f9428285ac89170f44a05929e867b00ac1908fd3043a3ebc1128feb251a3f8c77b82171f860c8c79380590b7a17347f2940f1fd2122c277833d26c1503e01583211fa608747d782251fd64a347f182171f8617347f283d1005208442e585bd0f2a3bdc1918f2700aa37cc6fa940f0a4a0ba40ab856d1ebe504c36e81052821504e1918f2700aa040ca08cf4302e64edaa07c3231e4e017402c80ed09d64d7620088050f4604729acc15709414c3e29282e902ae15b49d58f5ea5b300a410782fd261d122e1e8805d00b24b64245859d0f26201c1f452d989de017402c848b0f1a1e4c3cb880b100e209496c85188b63008c84445a7a6ba1462251d3590399125e2ba8fe7085a126c20543219bea37cc24b8faf04263f0c19082fd004600a400b801f0056087c7f585b10b9a16b427086dd1d6e16ac2d386ed086210342ac854d0936128c24085388b63125c7d7821f1fd616c4a02c15927c116c67f285b11fd14b6602e821107a20ff420083e50b7a12b42fd843b1fcd16c607683231e4e0164277811d0f361ef43c784971f5e084c7e18321043e3fac17e94051fc60f442d8805d00b24b642455405805637cc6fa843707e616ac82294050db9501e0bd93ec8b6710dc1f9449786463c9c02c80ed0056125c38183210e0a3f0c10c8feb277e3fa42d68fe509de04743cd87bd0b654e069468fe28b670174108802903ea16742d78fe307a20fa22d8d3911ded16b6218840e892f0bf41918f2700b2084407680291be637d4a0386dd03ea4e042ce85b31fc6125c275811d218a1e8c412879b0f7a13ac02e80591fd20fac28c84610ada3fb429c855b0ea1125e6fa8df305fa16b4a0386dd005208440fa85b31fc616747f582191f860c8c793805d00b203b48628fe9281e3f9408d8029042207d42d98fe30b3a16c40f8805d005637d43cd87bd07d611ac2388fe71cf610b413b840f092e102aa07c3d1281b13bc08e940b8f3650263de83e8a80f03eca02c1051dee3d0c1918f2701da05fc97e53bf82b210f429252e1a5c21e322d6cdf31bea4a4477b82fd06463c9c10880ed005207d42d686dd020a3d0c9df81551ebe05cc97e53bf84220d12191c2111be637d49df8fd3063e0c8c7e1821904263fac9fb8faea77f37cc6fa8217043a08947e18faf1fd60ca49df540388c20384054540182e63d7a9dfd3bf25ed4ffe1dc8f5ea7fb038484453fb88c211b49fcc0a91cf54fde014879525ed4fd61f78fe2a7e70f4c21583eea7e311ec26853ef81a211b405053ed810602829d5c13b2755455609a915502394bf6099922125f94fae21a807ca7d3020406280b6a7cf190c35353e5818e06f475853ab81de4eaa9f1c08701b202a218ec31d062e1b729efd1530f7a4f7a9f0c23906894f7e238818d07ca002c05052ab808e4aaa9eec017003e01f29edc07100ea14a2947c0430266)) (q (ReplayFast.packedGroup 6 0x10a402e8ef700b203b40158f270086040c91f928709d613bc7f28201840210b415e8fe684070434417851a82073c9c02180111fd602ec7f4842900ba3bdc019805901da040c7f284ef052e3f8c10180c322590a5e05d8fe900223fac2148ef70fea3ebc2cf848a84073bdc01182031fce0a5c190c47b0151080e0088feb01763fa402e8ef70852016410141039e4e008c0818075085a10ac7f38fe327f60c8415ec0d5057a3d7a190c0bb1fd23bdc02180111fd610a402e803300b200a43b487bd09420faa101c0430066080c1908f5e840703541014321808600cc91d82bd81961722081cef70312040c7af42038aea1dba081c10309d63c9c02180111fd602ec7f4842900ba3bdc019805901da007c00b811d0f3e1e8c88f88250186080c03e41039e4e040c015804300223fac05d8fe90852017477b803300b21e7c100911e840705547e987070a350806205849b27623f9c0658eb082073c9c02e85a8817700447f582031fce109c0818f5f01aa08047f2842f00ba3bdc0198059005613e4205848d057a3c9c07e814d1e864f7405d8eb1008247a492842bd81aa0c8215cc05901da0a4e02192ee840708047f2802b24f5080602e80111fd63bdc019805904023f9c21c82031e4e05349ee80c325561ebc14993d48407008c77b81031ebe08047f38189087201740088feb00b203b400f8017005237cc6fa82b901860334063807d1cf6046c75881590f421e6c7e987c50f1e042c1848faf213a07c413b849918060a6419e82bd04050cf621c92a109a613442c286a685733bdc0088feb083a011c02e82b884073f0c2df82028403040c7af8201029a0cf479342019dee00cc02380111fd6107402c805d02063d7c06a87690f7a008c014820127ba10d47f183d127f60f9c250c59d0b3e07d47d7433d808e01640088feb083a017477b803301aa16ba100c05900223fac02e8ef70066040c7af80d525561ebc03a8201031215b40e68f5e852715b40818f5f00ba3bdc14981cc84030804793812d0a4108060088feb083a3bdc0818f5f01aa00cc02c80ed251d040e02e80111fd63bdc0198059067a3f9c0818fe5033a069c7a18eb10196021424792ab0f0a02da081c42f02ae13e42be852080bb3bdc098805b027604cc09f8f5f1e4e3fa407e8f4300ba39ec0bd808304023f8c75d8fe507a2040c7f3833d8872200a100c435024704b4292410388da1dfc9f7405d9dee04cc793813d1fa604fc7f4813b1ebe016c09880111fd6008c00f84a1085e10d421c8fe51fc63f9c1e8805d2806040c40687bd07c9040e9e5831f1f85017624781b91d61004677b801f0206004409d813f1ebe221c7f4401182060cf402e81231f5e3bdc0198059003e005c0088fe9087a221c7af820100fa149406180d901ca13ac7588fe70986219c79380fd0a023d0c7f28085083247a49e844c38f321eac0e6856d0a5108060a681591e4e3f4c18480ed25c2042a008c10300ba3bdc02c80ed021a1e343c98773100e16ac23084c31fc6108496883eb07ca3f942ce801108623adc2fd8fc30b7a08022d5cef700ba0cf4081889100b203b406180e5279a3f9a261c0ed021a1e5c412833d00b2007c23d8fe7279a1094065856f01860354758851921ea3d7c27581491e4e049627793a71fc9040e77b805d067a39ec08184c31fd204fc90f80ed021a1e4c02c802b024a1e5491f93cd272e106c7f38fe31fca16ac20585ff097a0fc290fc05901da105421d928d247d04962758e7b00ba03b477b810309863fa409f810d0f1a1e6490f93dd024a0474793521f81da04fc0868793067a016401580c3279a4e5c7f38fe30b5617fc26583f0898703b4015843d24f23f8c2618f27026604343c68799026616a2261c43d067a0164076801f002e053403e80c3098648fc20b935b1fc9130e07e8f430106005c21e801f029a01f402d813b027a3d7c7e988032522036c9df8fe71d6213ac2808fe507a24bca081cef71be637d40818133027e04f47938fe91fa6130c97b41039cf6040c3cac0cd018a3d7c2e4c1a71d61040e73d805d01da3bdc19e8059005648fc20a810308c2172421093f48b933bdc02e8e7b0206118419e80ed00b248fc20a810d0f1a1e640158fe927ea10540158df31bea105c7f284ff25ee16a479343e388c210542ce83e307e23f8a081c33d01da016491f8415021a1e4c3bd801f002e00ac6f98df50142020c0408f431d6203f408281031e4e1b742e48fe909fe3f9420c8fe71006037c7af807d02b23f4c1dc81b11fc117260768059247e1054086802b279a1e547f38fe5093a1724206433d80860cf47934503a5ee140c2924887887a4d6202ecef700ba172e0c48f5e8643010c15cc03300b216ba126c79f0235017677b805d05263c9c091824d052f064473d428d851a187414b424d82663ebc02c80ed0046007c25080e12112055c0aa888704ba3fa47e98309021e1e343c987990f7248dc7e1824d0b9a4a7c7f24293803e03f47a1817302f63d7c73d81490941017603a8415086210ec21e84371fca3f9c7f48fe3027e017479380fd052650047a1405d887a3fa409f84311fca105407685cb00b90a4e0198059004603f47a1817b1cf6067c0548eb108c20ae2091cef705263c9c07e8f4302fe048a15cc0cb237d048e77b82931e4e487c19e81231ebe052415c805901da) (q (ReplayFast.packedGroup 6 0xb1e92880f324990afe1638623057d1726228865102061b1c39845ab8c964d8a281c8ab0e7513fe0a78113211a03ec29842b98112422202ec05d0a6e14d452f42978dc21aba103c0a50133094404c420194aa151460e41238cda1742081c19d0a61040682791ac81ff079c7d740f981de4bf202eca550a7a32b202cc13325250046008807b00ee017427585ab00b2106c07f8fe480b3048c07c8f2701ea3bdc02c80ed02023f940238201052e48fa080c05d00560404008807b09d6103c103801100f600ac02e84eb081e1c0c15c4101805603e4793801100f60174275840f0b7a048c07a8ef700b203b4116823304723f0c7d78fd303ae0c24940810e80bb048c07c8f2701ea3bdc019801100b203b401581031fca03fc0808feb045a08cc11c8fc31f5e3f4c0228309021e01743c94101840204047f481031fca03fc09180f91e4e03d477b803300220164076802b021a080c3c987071fa608ac7e1804500bb017488f43e38e0e0c245cb41018206140c7f240ff81f23c9c07f8101002201dc03d802b09fe3f9c1f18feb0852108c7f48fe30a024a5a1f1c02b01f23c9c08080ff09fe3f9c02b812301ea3bdc07e8f43002201cc02c80ed004608b411982391f863ebc7e983090a063fa408787930ef61ee491b93af04ba0f8ca0384211cf63f8c23d80aa8a0703e49ad8f26820703e4793801100ee01ec0158df31bea040c20d8417083a3fa47f18feb24f2140a081c0f91e4e03d477b80fd1e8605fc07c8f2701ea3bdc0198059008e048c00881031f86089c7d7822b1fa603f47a1826f0f260a5c88f420181f23c9c07a8ef701fa05fc7a1410382063ac407c81b91e4d040e07c8f27020603e479380fd1e860214023812301ea3bdc01980590eda1e149e981bb1fc1048e07c8f2701ea3bdc008807700f604fc0918fe881f3004403b807b01f213ac10081390b55080607c801100f613ac03b82010b5714947f442b988164b6c2074105820a4a52100c0f909d6010c008807b00b203b401584ef1fca102c100849b1fce109415c8f4301ee3bdc01992ee8987020426142b981f213bc7f2802b002201ec275840b27623ac4246820101da493492840f9857203e47af85ab0b163fb22d7c58103a516ae008859d80ee2a0a261c0c501410ae67f382b902663bdc07c8bb11ebd0ae600882b91aa63bda190c2770c550ae601980430022016401582b90f720c84092911f1fc6109c7f5822d046608e47e18faf1fa6075c18481ed0b3a16ca190c0cb1d6203e40d38f5e85731e7c076811c81f303e47a180f71dee04d407681892442287a07cc0ed143e1e843e280f91d620ae47f38321093e004403980590046030414c93e51fc20ee47e9822b04623f0c7d784a183ae07f219ed2a101510c8615c8fe7008604d40768a1f0f3e05e407c8eb10f36454c008807b00b200ac8aa856d06423f8c01b911f082e108c7f28feb093a10342f992b0864315b4008807300f6127c268846108f64fb473d42b981da05e406a857322a9049601b841f223d03e60bc80c724ca12340768a1f0f3e1e1c3cd87bd22a6004403d802b22aa03e47f2840b09f215c47f440f98ada0214039807b0a363f9c2688461014239ec23d8fe307a2105c1f2401181da004407b80f51e863c9c2508f5f026a03e47f382b91d62031c04281251fd20c840728e7b02ea0cf450f87a922aa1e6c8a9853301410cf6275857920fd049619e84a11ebe0ae4758801101ea3c9c07b8f43024a3f94063813501da00ac0bc8571039a45543d584eb0f02102c24bc48d24a104962508f5f05723ac406380f91fce004407a8f27026a010c02c80ed253a106c3cf911f272e00c47f18e7b01ca049219ec4a11ebe0ae475880c701f23f9c00880f51e4e04d4021805901da10b421c84331fca3fa47f1929d272e1e7a15cc0f91fce00446f98df501be04947f183211fd20ae473d833d0f361ef424b8fe507a24f8c210846107c9125e06f8023005610b424e93e3081a300c23b8679257a422219ec01101f23f9c06f83211fd203d479384a11ebe04d4076802b023a4a7427580bb1fc90ae600880f91fce0c847f481251fc603d479384a11ebe04d407b8f4300860164076802b019a05d415c81cd272e1e7c08e929d09d6125c7f24321803e005c0a9843900f90ae60928fe3006e004407a8f2709423d7c09a804300b21ebc3d8876d272e10547f4815327b9049607c8fe7002203d479384a11ebe04d407b8f43004600ac21985ab1fd205e42b883ef0642118473d80cd067903e62508f5f002203d479380f71e8603ec07c805901da00ac06a84ff052639ec15c80371fc6130c06c85ab1fd215d40bc915509d604922d5c01f002e054c9f544c3802212847af80d501ea3c9c09a80f71e8603b475884c31fca493428d44c3857200dc7f1802b08560fbc15c80371fc610ac076801101ee3d0c07a8f2709423d7c01580f901f613fc06a813508c205e42b987b30986455215cc02b002203e407d84ff09423d7c06a80f51e4e04d415c45a9885e01f228dc08527a113fe20a842708323fac27f8fe4852700c406a8135052513fe6f98df5083e10947f18fe924f213fc36e44c3891a13ac20544a19762004219ec083057b272c05040118252004214bc1b91d62040e06381a31ebd02ee216849d081501762858200802300447f580bb1fd2) (ReplayFast.packedGroup 6 0x120aa12c3ab06554e5e952939709f5508e1de83c31f05460608281709fff01dc2ff46bb8c6a079c2f38fff0b461aec8c05421895e1a12425d28f10961a1292ec36724b947ae37d8878854b1f4c42282a50d0e07ec8f551358cb2179c31791b327a222240fd88452269507e0fd833706590a5630d86290529507601e8039051911962328688a837113424354198cbe43b2a0bc6bd10a114263238508a82b0274320826aa827038c05554118c82214222fc23505c90f561ea845ea81f06bc197540d888e14ba88cc65d2231500e2f08686a8030e0457a53ff86f60cec7e9447f88f211fc315530d849e148a7ffc62f26193f5604580a89edf3ffc7ea83c11edd4fee07180aea7f3185c3108480a7ef0e849874e518eca2232581cb03031239428cac65f0d0d418e1d090629d8f00ac08a4e51960605fc7994b5fa32a06240c68e5096073b1c0bc8ed4956f2d7c55b8b02a7eb013c203802e81ff0dec07f53ef85f2432c8cf822b041d4fae3618730a7bf039415c53278c5e176c993884b23fd4bc610692f096bf0b5c1668b5ea40f1c0c9034f67a7be0edc1dc8f66a7cb178469453df9fb60eec7bb53dd81d60bb21eec3dd09d12ade16a8ab686b31b6c1ac8530a7af082415f45b79e8201ec21b85b6a7ab456c0175101a202083a2dbc1f10b6d4f4637986590bc2170c413870aa79f18d413553cd8906121c01f90f0a797440482fc5b720be16ea9e4c5e125c93d062dd8f4103e14f0e37886f919214ec604480aca403179c371862f2606446c16588a724020a3a9cbc239086217fa9c0c20d0e064a9419685d9066e1c2a9b7c2d526054d8e129820903c14d8630790d6a6bf18ec166826b24b705d41e447f98de21b843fc87f70ec2413c92d87208f2b197c3ca49818b2e260487353598c5e179c8b68845251e11ac342533ba6061bc41de93218bce4c56930911aa607196c317911b0bce4c0a853c36703ce4b6c8538602a6270dec166823d23414c461be837b13c14c3e33c92a5041a176489a530b8ce6092c16f8649058242e414752799126183c93c5309849e418297fc24b0c9218aa97ec4fb254a4bde218840aa5e719a416a87ff0e754b969908686a5c302741c38e74a3f748e488d489d871208f4167906723421f3c44e50c9a192435a89bd2ff226e47ea96dc2f106de4c4296cc5e726dd49ee1b5927a8007010c00150598e224162002c41b0009354e2bc8d528b4f10842d350b5827642d2101c13f040546fe20b91bea5af1bac98552318ca248c21edc04f07b54a061b392809fc310a47f047b38c621eca3cac6310f2945761b4915ca2ab03cc8aa448b8836122a14bc6f1052d0a4e0798292a5ab03349ef52d1810a4f3a950c667262949be11c92d68c17182c93752418ca24902007c139001d3c9e2148f2684df04f4137451b8196146a94fc0cb27a14a7621193caa52f10ac9eb529582724a72942c21325092fde01c8bf68a5b1924296527f818a49fa949c21925c946ce37991b29fcf10c47f348878876221a103c453040d4a462bc93d4a51f18bc98451b582ea46d243ec66310f94a2e216928aa46b08bc91a525581964952927c0d7249d219e0998866855f08a415748578cde215a427c235109d4a3604393c8812303740484ea180823a82943c42b26bd300e06c8c02a38f10ac8e350bb885642ea931c67f017e0b2282cc59320b244228c1c36705aa4a02302c3a520c1180e372918289b7136c654862f194a18d456e8631195a295430286030c1216ac5c18365071a2f641789287195e32ac37292630ac2159c1a88c9719121fb426e86f510f14a1e26d8ca90c6232b43178ca5237a1ccc3aa528187324c4c9e35279a0f60d2a26dc4db195e49e42b09236a4c7057c931527989b64ca4657523780ba325a875c66f2675136e52a84db06fa2e0a26dc4db17b20e6c5c182f1246e4932823d3f30ba1136e26d9047183a18f43168caca08f411c4bc897500ba325c228816f0a620e8c999504789b618b61c690f289b72b7431f8cad24f21d1c6558caf0de229541c084db166221fc19d8b8289b719cc56e863f195a49e43a38caf19561bc431d8ca50b2a1c5c3208c1d0c0218b4304897912ea0e0426d8c9708a218ac12a825304ae2f641cd90d7114641a41a7815b208e14c226dcadd070219cc31f8cad24f21d1c6578cab0de218ec65285950e2e190460e86010c5a18244bc897524f62f6412a862b227a1cd445190f721d6182430086f124f62f642ca86ed0c0e14bc26d84dd20e6322293dc39b02be1fcc1a7527995ba18ec652863f237a32b2932c6ff0e89498e2b08c96a49b1804304926ca47710f4294512789f6083489352378de232aa8a2c2352289488621280d70ebd487e07280ae90bf1ef442f4bfd885a126c208400f89de03cc08e4005808e13bc001c00f000a000c5fe50f580f601d4175509d808604e43b650858432167c82ec1d703d5024e06e80c10122024a7f3c5cd08193f9621b92629fc703c409f817f02193f861128fc3828a1db2793c1450e0e147275dc0e305713ac682e84b68003000400181649beb03a40e94df3a2a6130a6a9c4f90a4d2e5e02e8a52950703a48cb49cb846e4212448c097012a18aa443c6a120c920be24f880381be13423fac671089a191c31545a78b4e0f923d9c2d7239e437c344479585aa1a1a3bfc42d0819))))) (q (q (q (ReplayFast.packedGroup 6 0x54368b191b4a86750cc18848798c8e21e2a85c0ef247d5426869888f0ba5214e2ca8852a9331c74a4c44e58a961392a0ac3812829425e38d90968fbb19343ee542d8e3650b2284c71b0a114dbe1ce936ea5a3032496852418c4a4902a1cc6432871541e37c94d8a45b461c91645c58dee1712a45c647291547c638b91f0a8cb189ca3251ff8c7647faa82c589269507760ee936ca5df011497753bd806a4ef2a81c0730bfd540632386a6a60f18ec2ee91ff260e46caa7fc13b247d53f621c84d0a8f71bf4a3d54fb8992121c24192c1089e16cc99e487989921aaa308c83b108221e489c861106a153e62558486a8df192ca3745f18be216e2a7bc07109a14c7e2f39331263e53d632e84b30d091ea604287a8a9e709141a551198c664462a78c36b06da2a92a77c36b06ce2812a76cc970a22321a187c367061d47f683490f723f935fe0d48d7e9a37176432486731a3553ae2598688a9d312d43198688a9cf196c34254518e36165c33c9096a87319b4a1c532d8d5212042ec932ca3df19c48f748658272219223ac68528a211d28fed1fd0a5d53962c886390e2a19a41228850a6631b8c99854e3906a2d62607c4b3096a303a5b4c4b516d10b3e38b82cea9c319fc8f954df849619cc16f82c08fe344e445587f1107e137486b860d8c1a14baa6ec5e110f9536e3338b7aa9b3199c86b54d78bb21ab2a6ac66d267950463339410a9a70fe424854d18c9a43c401783ed0901533e0da906ea99b493486454b5889a52d2167c67f23e109a611e82cf04d1532e88184510d8e06d4298484b8bce212a916c647007e00e4a45922ca993012c02481bea98f2c8c39a50478c8a1bb482354c588761342a61c2452645504638a824108825042a60c5e10b8152fe3338734912b1bc444a54bd89aa438aa5dc65b21c5505e1ba82410c6a505aa5cd06b2235214e2cb85f51c890c4e0f391ff10a60c4aa5bc4e10a1952d633884bd28364a1c24054b38e0a4112936c39f0cd2091493643038b460c0c38553d183f64f42991c66b088243ea93ec669052d16d632185b48d830bc43604d0fa09e41ec99145c58cc217125fcd06326a6083a542c5e71a1d1b763178850858752cc5b6428f85f649f20f7c6530e36092c33982df23e20b0c1478b550826194c38d86ed03de1b7417e94b4943b2fe45428a1c8fd70e6c3f54a8586da2a12a5ac62908b611748f2802ea9672ea42578b78a96345743e3487f86761bc443f50079ece401aa57d04f0f8d52b637894a6a9573fa41e19000a953199c2209272a94f0e7490d40ad815a4ec412d8522a08f19b48235489a9121cb2823c5f1208e16d2a47c0bf057d52263aa930b8c8a1cc25aac3ab26152be6a448af9059a2d525fcc38506d62fe25d6d48f175a0df454253d582de483a9bbc671097a1aa2360c7110d81139632883a305f21144a29816f04b60964298855f0d9a1394273922d27a92d9e9bb888090ef1c548348876941328241be8b66a94b44e4455920ca75b44bc9d68530a8c70eac9c0541b897a518ca0d4b238cd22c8aa51c5950dda41b2a50c65b0c6243229afc381047a4d7aa4fc71b0ce6425a43fc37b10fd2fee36482ef0e620d941a54b598fda2d62360c60b0d8221e489c8b59914a4c8a305c6110c152c465ac8bfb073a2c42a4ec04d0e3a191c339922704aa08240b39465221d2c8e3338b22a937526c5d6837b15f5526e1bf8383158152663399110a5ff19cc97f5497886a14a25acc39b07322d62a4aceb9018e4edaa49c7190cfa4442504c367141152460af88a094130dac5045265875e49928bac6ff075e45d2a47c38506fe2822a2cd45906c552361ad862a90ef1af443b54398be21aa29d6c4e509ce50e4315522d80de00fc01c8069275a48b2a0dc647097a506aa45c4bd089a1212a44c2d705aa2ac2a43c38d261152163a181bea90722343b283c6a30322448c0548185f20e94a3fc38d23a551f69ed91969ca339441e6546d859a4a0291dc33b28d93ffe91d843d1ffd51ee33a85d0a3e3194c20991f0a32b0b548ca5479875e0cb2a3bc43507ed4ade95b93c6a8eb192c2dd547185aa51c2a39c33b230551c632f8688a8df00fc01e85baa8db0dec35d51b7975e46da251c173094551ae2288486a8d3093ca29412d825a138c08354678e060cb28fbc5f12549164e2c991f69893177462454658d960be41d1852302d6456c0b390e6a8c74a342545461872a147aa0ac23d059a5052a2fc08b01595176069945b84463002a2cc24f0729505ea0b83508d7b184435e834aa8af109c60048218142109c410545584aa514e0b78522a8a317641f085b4a89f056c291475b896e1d6c40f42a9808a0104154544d89561eca92dc24105ae476492d93cea89717649525449809a013c2eb54478c520a42a22d43f12211f0e3e1879ea8071964a014821904212daa21c1d9041d510632c85e10de6170aa1fc64f0b71455e8ab81cc857b020c06681750579128e078813b094550f62f086f30e1550ee32685b88c0b093c30251eb8b2647aa822d04502294d8e17d9362a873095c129802ea86f057c94b54358756481aa19c173078d4a5e1cc8245069d168631d85a08fbb00b41f68f408c0709041b382670fba180a2eac88f0e064a5c2ea543181621252a17c613069d50b633f84570c5550ae37a870aa85302240b8542787e6) (ReplayFast.packedGroup 6 0x388a3f8c5950b2e17d43f84e11822603942d84e018b2a16642d94de18b2e1664aa64d8b90a62d762cb8b5c9a630b5c57347f18fe216542cb9326976b06841964b5d96ba179c2ed8d3096bb16542cb93e51a551fc620987f1229e33143a78e45176a2d7407a803b1c22362c6f092371b9609fc1dc8e25036e06b48d34de1832e06840cf8e25234e0ec413f8e1a9b1738446918e0103420edc7124b5d8d961b642ca85970b360cbc93a82af1c020b541d58b5b0bb62d725dac5950b2e39146f08e111b160c245da47f18d961b642ca90b9066204a42cd859503ee42e485f87f1050a468c69047f1807a453c2ca86cb0db242e4198832d0fe206dc8d347f18db21b2c3f84d21a29a3482a51c5950b3609eca2cc22f03e54fbe30f862707564e4c0cf82c4a3471b2c36c91a2a6e737249b98db8a46f386c70883bf1b95468e19681a10661467e31285950c321664219915b890e0fd28a4cdc11a9236a4066813b2a19381607e8e04a123187c313909121fd445e9ed843909ad2eee21d86b4976b2efc5da85dd177541ce5518a910bba2a625fccbf91e7e06047384bf982f206347304b97972e3b940c68e56972f0624ab347d181ce117a327c4392291096eab7825b0aa2193a12dc3a3222e05440ac9171233e08ac38282f922b604bc1b19459025a096ca5b464f8aba193c393d2370ddf2e5caa9464fa33e45c40b5870505f20e8c8ad864f09c2082488b822b025e55bc0ac8167296e2fe41b29577066e07ec2ae94872a821f44abe95788c9f1c14097956f00f20e8c88b8159233e0be48ad917102d6059ca5b822b17f205440aa807128ca0cdc2ae90730a1a15940d9840d2176468cab993ef0c9e521ca5187272a6e0ae4aa094990bee1bbc52e8a0514b24c1c52b46ef96be1bbc7729567832239c2377c3bb03123c02327c3950dde450c3279567056d52de382820b27ea52daabbc5670aba55daabec9f32af714dc597557995ba1f445985327971e32fc5738cc5264e32e2abbcca3195e55d629b8a60a8b3483c12c820e86bf51641af5573805a082c206556fa33e0e8cab755718aa21d42ab7d11704560d121c5c389071622c22e5c5cb1ded45c61d19117233e08ac03583448fa319a41ce82cd0fa245c281ec5730ae240f2ab6c2cd05ae2452aa0cadd2a822782a9bd19f0746445c115812f0e0a1b1c391850d0a3e4d4c5fc816b2a6d55062ae853715b554ee22092a0aa47199ca9152f38dc218c432d86f125e654ec1d883b325c954ee97986e10c62196c378911b262a54ec45352f38c621b84aa0919087b319e410683d923e121461be81c725e50a9e11e82a690930e0c31f839d24360b3411e8849114e1f340c6826a88e711cc2348850aad702a40578649011555a61e083bb203916a602785a8aacf0f7c84a8480a3af0dd48eb556595124b1aab1c2f92ac3489c12a8679041a481c0d582c8aabf0e6c96d4767a78e1d9c98951eb89ba47aa9b0c6690d6148a6329838d049e48a439851fd86ae0cba3f8c32d035a0cc21a9c4dd0fe247f41a988a326c1503626e940caabb1f6c5ac555b885a103aaacc74710e5430637d90c0a85f1104a7288a6a4d74b6c8359506a1f30e6c37c84dd06d6057c29787f1285d1b762c886dc8fd3164431b90f923191ad62cb85950bf51ac63f486b10d6a49aa358d0d70d621fa297bd0db041d185631887208c1f164431c84410c29175e41f88a9108244e430743d98bae174c1ec92f6a60b08cc0f9425985fe09641b151238116029a424c669224621243fb86b1260920de22792b28c1b413c41b84dd0c1a438aa66c2611a7d430633190c0a3bf1c948ef8686a107022401747f38d7e1ae41cf87f3210549e635f86b90d660db4926c39b249a533493c8720a9e353c4514838518113dde0e38f769a0f011468355578b22530c4359420aaab1afc297555380ba3282424d1cf1092448aaa8c53d1939553e29e8ca2aa8f551c665508b8dea422aa10c65d28415536218840ca01f164480754c38e2a530aaa5c5a304be1a1aaa4cff50b3e3ed2aa3c53d14c155169528bdca3f71bc48fd554386da0e6c86451fba3f64cc22e1c3970b85550632d86f1113622644498845106a413c343870b076e446aa10c5e7284154fe9528a58aa7b05bc838553b908a0ef43434b978a862e5aa9cc0d701a209aaa5ac647296954de0b393f4a4b3152c15b500f8c76403a91cc6f1112a48e499851f9873a47e2307c39b0c1d227e37c8a6a8c1f1cec39c860f24b1168644f85a0a4e31c44333844124e154d632d873a998f14d4663541f875e436a2e1c899106a226c42e86f30dbe1b2436185c3283e1c2a3abc5570ead14263398508aa6720d41d093808b8b011c02285c4a567191ca4c47f98ff20f1a88ac2d5222904060808880a4c31bc493088949657197432f8b2a996732cc9598cc0974b4b645d24795913621143ca5531885e103aa97c2d5223154b619d83c4aa570cec372870aaa53144482a552785ae4462a92c39d25e5548e3788734aa430b5411e93ceaa3f00940148170aa3b1aa435686450ea1341e1098d06a5931e743e092c8aa37020405a551984fe3aeaa8bc435007e012406e9144a39746cc2ee91caa0130eec80455158f26043aa89c0e305d9399673281911dad544622684bd090122462098890aa1f191c90786d9227a52628eac25523a9)) (q (ReplayFast.packedGroup 6 0xc48b1818a90f707ec5da42e183f6312202dc2170b2a165c20a8e3105c2312c6cb805b00ae10547178d1910f6107407586a30b0a38a426b848d093a359405c92c90f091f7e85f87de99c717747174c4b8b2a165c20a8c3705c238ba61bc41510f61074431cc4b1c511f7e6c0813d19c6085c0fd80451baa075c18481fd0f7e1dcc3db87df10c60d0c61b8c7d0ebe17a47174ce798fa38bc3838e2d0b1238c263ec5950b2e49a47184c3783f630dc6cb8c49976a37041dc80c71c3e06dc6b24bb5866e2ed2622c08726ad30de19b81fb023249d25ffc087014d0b8611b869f0bf1062ea5182e11c2609740c5809e87b70f6c7144bf3842e07f25ddc3c31b812ede3ff910896b7031c0698d5e960b08b45dd45db8bba176c6604b018d0e437c30a44c5898a013430f8627074e452c2624affa3d24e0a262c6d909892bf601d859b0b32023c07b802e950f06dc0834a119b26367c2df8d98938b2714719492d925a370a4ffc9ff0852109c71d49ffa48a39024e2ce3d0b7e37b24dbc155216d24b66db85bf1b9121ee21184291c59218e6ea93af1bd51ff630f86250c32132c9a786a88fe32984657854319951316262920e8cc708d49ee458f9c163722262c16702d6439a198c5950b2e10ec5f942e38c32344a08fc2e30fe2047c3fe858f0662072433143318fe20b8c3fe858f098a48dc08f841313e20724198869d1bfe372416683bb1c4627fa198c59505c6104c4f887f10b1e2a1c30f86190b361aa49828863066224b469043318c3e18643f886a910c60b8c2c793a10661218e3f882e30b1e2dc23fed2370fe21ff4351869f1c7a0b8c3a684c5023e2a1c0e485731b91133621e84cc8ffb186468982e2898b0b8c3f886190d8a24ac2624665a24a06140ba8d728b1f1d3430f86190d8a198c5db86aa898b48dc08f81c90b1e047c0e484c505c6104c2ca859b260a199419881c702f2063457e8c37057235146bb8dce86631fc4331869d1b8a32bc36586d90ade371c21e86b500ee08b429384fd066119963f8811f03921314331869d05c6104c2ca859b260a165c362892d24de32bc0e3939c8cc7187c30c86a70d56348c2f1c2391775131691b87f1098a1a8c3508e44898b047c0e49237098a13342c7cdc9038e26d44db8cdc899b08dc35a44c5823e48dc0e487f10c3e186426286a5087a2842262c06f00ce1fc434f8cdd1b910b862ca859b28b107269639394823f0b8c20987f10c3e163c2ca86190b2e166c2cc807500e601a406181f30bf6340417086a901ca133426580e9098a0fc468f8665138a34a457f8d2b1a2e311463e8cf90bc617940e486410cc6110488f94650f3e2ffc38a824110c6206443d8ce7023e04bc69d8d9504c23642332c5950b3201d41f8859b082601cc0f98597160231246e686651a82027483946658b3e2c12170c0750b2e1654039859b05c6104c0f986250c32038c07582e127324d3c62484730b3e11ac6ec44739a9211bc71542e18fe2165c2ca807301d60b8487f80dd01c6039c165859b05c6104c0f9858f1a522bfc5ad823d0cca362c69a8db51a7e35646db82630b7e0a8c6e183c924821ff42398c449b17165417187f100ea165c03985fb0c32187c07586a50e9a345c0e390729a5b0cec9404d0180ea165c2ca80730bf60b8c03080690fe2187c30c8d0101ce03ac6e486a50e9a34b466e8a869a5b01d42cb859500e617ec8524d0180ea165c2ca80730bf60b8c20987f10c3e18643548dff099a03a46808dc915fa071c4f84d218c4a186424093a1015e33e2680c5950b3601cc07281f31b150b8e1718cca925b16542cb82391a410b8e4968d2d06ca0b8c19b8d009a5b48dc70c837f070a2852680c5950b2e3402496c92d05c5348621b85fa9a0332e465f8cc91a024632508ca11195d34068dc91b299f334fc6dc82611b6929ee0cb833485c7189c30c95371a5a0b8c6908a7b05220e5253dcd2d05c6348453d8039229e1b2c36c859b0b320224017839101fa47f253dcd2d05c634841b28a7b0fe130de6d18da50786368253dc61f0c4a1b5c2ca86190a62551c6808d0d14f618dc373918d0a8a150c44d8c3719f245b4264932c9aef0f0ca668db4978308b410742e3aa6e48dc3f8914d05c642046bb8a1517820e1470d42e3aa6e1fc436586d9072a09fc171832d07460e42892d1251ae9418621e86b49a5b1fc42cb859b27de4534a5b8229041e0b7c6968393032e489a696c7f127de52dc2cb859b0452083c16f914d064a54dc91b862720c234b49178e1b9c321a7c70d4d2d8b2a2c1c5e08c0906d234b46e854b7a7de45345dac6cb0db22ed29f7c7f10b2e166c8d194b72a1a08b49f754b78d961b64aa6832f029227040e9807500e652daaa6c3250b3a4e4aaa0c07500e61ad26e7cdf11b9e09846a35537a46e1fc485f939f0c3e1864353875126fa3724a86c61f0c321a9c2c586a8a7df4fbc10754b7a29e468c19290909b9b37342cf8df8a7cb11ec1f84c4b8b2e1664280840e989331246254b0584c23522580cb050bba2c0291bc5951972165c8d3ccbf0bba33228a6c6cb0db2165c2cd832f055e49d2705ce0b1b690b8e313861905220b7c17190fe9b17377c1308d509a5b34b40f38b0696bb196432e8c7e8fe3165465c8cc9198a362c3a7841316ba1fc419b85970c5e1b8c6988cbf0cb21bcc9724e238756) (ReplayFast.packedGroup 6 0x1e4c051804b00fe381c09e80330b2a166c2618df9000e375401e8e051b5203c4085830721724e7c0fb8e131bd638bc12e828510f635248a9805a800f036c3c984c31bf20084715819f0146012c03f8e07027a00cc184826f021636a4003800d1c0a1da401c87b71a9209840f444c380fe381c85f8dd504de06ac6d4419f819603546b2819f1b81036e0108e2b0f72036c06b80cb188a37e4198cd651bd60b9611482b121fd036e0108e2b014601fc703813d0066187c30c911f008e01140208e291bd6359406d807b085e10c487f8e2d1c5e0ac43838df903171aa43418cc081b700cc0108e2b014601fc703813d223e01046b280471c52165c2cc84a50819028e20a84250832218c71640218042281202dc083019e027a010c05b1b5201fc70380a3027a042401986cb0dae1b6436885950b2e166c2cc86c506120c1c6ea8e13007a42fc0fa939f004207dc85c82851bf201ec717825d1bd63524067804522ce1de43b692ab186e38a49c491aa80b7016c6e080e90332072202dc05b018e0b9202dc07f1c0e04f401985970b360efc1dc83c31c62384c70f8df90d46528ca8c82af1baa35246f5830903ae016c14c82e704ba1df468340a38b2a165c1088225044238bc6fc86a1087617e203fcbb522a601fc0c58df9066237040c480d30146036c1dd83c11c3e384c1ab84c30572104c1c844c381b6062c6fc83311b820f0470983bb1c3e0d5c313861913560a441c740a381ca037c6a48d650146020404f433180fe03a4198418b80fe03ac0c581891b820cc60aa81d30333162c718418b81b62ed43c785950b36062c6a48039011248d4a8c8dd51c260c2c1988dc10276042c07680ef21ce012c6cb418b81b6062c06680c51b8206646b2418b81b62ed48a9818b013e0204172c1b31ac9062e03f825d0315036e5da91531b52036c6a4817b09860b946fc44c3819e028c8b342e585ca3704198c15522510b966d480db1a9201fc5da9153236a09740518df9031708d407582ed0d4638c206dcda90fbe01fc0c589ab1baa0b9406d821b043e37e41988e2e85cb01fc2cb8599082a015c2f18e2f186e107468c8e290f3e10343c3848d093a49446b2418b80fe03945da878f258e161c7f18e2c81b701fc0728da901e22ed43c78dc117ea04ec08589ab1baa0c2c70980db1bf208d413f82e5244e0e3a06dcdc1027636a401980d30eda1e1406d8d6527060a7414f8deb0632387a06dc03902121b5c36c859b0b320124043802f0372041a05cc4390a5101fe5da87b7021200cc36b86d90b36166405c8deb008a311403f8df9042a036c6e0813b0776387c0c5829d1aca012426187d10072021c543802e8fa3130c06d80b91bd601fc6fc8215008a31240198d4901464522261c07f1bf202e46f58033008a2ed43db8c45042a036c6e0813b0776387c0c5829d036235920c5ce2b1a2631243b687850c4a186416e825d014635249468d65270636a424093b081b7036c03f8df9017237ac0c58e1f0536187c31382c10c4a186424089f3034305fc0c88da92512352206dc07f1bf202e46f5818b176a1edc62291530d961b6407080db1a9235940518081013e05ec53d8da8831702e46f5807f1bf208545da87b7188a01146248033033636a40d081a51b2e359409991e925a1028e2ca859b04ba09849338dd480ff2ed48a9807f1aca028c6a4818b1b821f4468b84730985345e0bd819b1b511f460c58dc100fe35940518d4901022ed43db80b91bd631148a9861f0c4e0b243e8825d0322027a0c5c07f1aca028c6a48081176a1edc05c8deb188a01146248e2b22a600cc09d818b030a375426182130eda1ebc3c280b7095a0732051c07f1aca08d45da87b7017237ac6228045189200cc30f86270b2a166c362923501c6375410980a304fe213ca8c82e51b520a6416480851a2e370409d876d0f0a02d268bc15503a6488c1d393190725028e2cd8595246a375403f80b91bd62ed43db878f0c3e189c709830b250a09749ab80891b5203c40be810b027604cc6e08d970fa20c6c164407f976a1e3c02489ab1baa345c6e0813b00fe00e404390e701da2ffc709830b030e042a03fc0b91bd62ed43db8c451356312468b8dc10276454c6a4807f04ba11cc051407f9baa084c06e823505ca0a6403f4d1781724b0a622ce2b0b2a166c06b80cb01a237e46b28d4917fe48d46228e131baa097494240b9989238ac11590ff0172035c0658df905623592624c4151a2d02e605c831f1b2e04cc3ef8033223e1e7c9b440b9845643fc14c85950b3631243cf87871a3e37e41588d652a3602e46a4848d091e48d47148dd51bc2087c7174d1f8b2a086c85c8dd4976b1e6c6248bb49a33365c2cb8599082a345c2f18e2f083a38a420784eb10cd0f6e20a86cb0db21b442cb86c51c5a106c4fc83da9a2f16542cb93d91a31344e2ca85970d021a0c625c5f51c5d2ed66f58c4b1769340606a81cc98970c6c70f87bf189634040eb89ab1ba9340697d81b91ac9312e10a82191bf231f47174bb58f362ed2624c31f176b4da46cb487b808a08643b447df808a010c6f5831f1b2d0b860fd83372345016e718805b028205146e095051c59016e19b81fb00b649d203fc0451891016e02d87df0076085c022804b01ea439c03f82e110f637045da8c499baa347c0eb919c976b16542cd92351a92))) (q (q (ReplayFast.packedGroup 6 0x370c209818a87b736840c08d3e8013001c00483da8b5b018c0e945878b2a4a1a0c5c48f0bbd00260038597001242ec2b290528013001c06d84ff0012062c719400981b6001c07080090afa465a004c58701c2340c23085ad019610640d185f903a615b425b8823103e1e743c0851b253e36bc6c68009252917e603c93988bbf177c60a853d1819177e29d854518dd176e758851a8b0f161c2d6c4ff1b5a05fc6c2814f1ae216862c18e3e8b0f165c24690bb091e062e6d5818302fe38546c1814f27324de471a84ff0c3e186421b8e3702264e440118e09014e1c1c0c58dfa89ff16542cc843327c90f6e8cf939883d3161c54140fd8b2a001c2cc8ddd07e5039e02580fd0985036e0038d11033a001c9bc80b1000e187c312859501b64a1c25440db9b8a371c21280db1aea04fc07380cb000e1b2c36b85950b2e42ec6e1848f03d2130c07e850d1b1e13bc6318c651c0237242ef800283d3036c6ba81911a7d036e06d800681cf37146e380b10c3e1894025804f0662363c254895d1b85036e07b939900f2044a02dc783013d001e00380db0af638c2003c0db000e360407381e901ee36a402d817909fd016e71680071b0242046cb80e700b607a407b8da90046036c1ed84ff8b02370202dc4eb09de016a1edc0db0ada165c8aa80c301a603346fc8d490152132444385a083d3001c6c0908101ce0f6c6cb8e2d01b615b4089807913f2008471484ef03d236a4239c0f310c907a671680071b0242046cb80e7022601e44fc80211c5213bc9748dc103d22942073ce2d000e36048408d970272036c2b686250c3238ac24084ff1b82035407380f700fe07a45fb8d65039a35242398df30f59039e71586d709fe370406a80db0b1a18643128481000e36048408d971c5a15b46d4853102f20adc8aa874d01ce16869c78e2e89ff1864312848101b6001c6c086c509fe0adc2c1872886631b2c36b804b009e1432170c04923d909be35192ce83d3001c6c0818d14163522073c5970b3213ac27785ad1c51036e0738dc101b615741748e2d000e360401d86250dae166c2cc85310ae225e483e419f82a610e429340db84de32ac06d8537033e38c43a1826f01b61b2c2ca859703d22a5454688570bb6312a137c19f0b2a165c71882e10bea1a743a3826e85c338c40cf80db1c5e0cc417087431c3e001c6c086a3014637e41dd8dc08663001c6c08e2f066238b43838e0701b6187c30c82e10d52105611a92528663067c718874301b61b2c198843904de215c170426f81b6189430c826e8663001c7078d8084df120413742e1a71e14dc12f419f833e38c212fc5950b2e4dd20cfc19f0ea9068607a90e6833f067c0d0811f01b6097c29b853b00ba176431285950c32165c36284130e521a742408c3918762b3437185a12261097e31285950c32165c2cd86c505c2104c394930524d21a746ea8df91c56120412f857301ce370212fc5950b2e29f453f8a3313ce1b8c31c86612396118c12f83b720b10b86312861904de120434e8e30833f068406d85950b2e38bc0cf82e1150214d454785dd152d0b862ca85970a6e14f468e85dd1a2909be8b090b2833f38bc0d080db000e360431285950c32165c0cf8d49091209bc0518dc1031a0b8429989f485c316542cb8ce884df35240038d810c3e186471584730d5209bc6d98dc084df15cc0c68a32833f104c30f819f27f6487ca8e419f8826001c6c086190d8a1ca40d0862509021ff435190891bf2008c8bd8e07033e38b45418bba8343068471841e9998e32aa0d0c1a101b6001c6c086250c3232ac3a884130a6e14cc51d80e7090212246e084cb0d4642246fc8023078645ec70341a18eaa38c2073c0071b0200ec0a7819d03a6069c0d4807500e6018407080e721224be20cfc5950b2e1c1c71781998d3a17d206dcc970dde001c6c0841301b637042b885731c5a38ac0a981991c2235220ccc0db1b82063452940db8c32001c6c08625029e06740e98da901c203a48f08d4908e6060451840a3829e37d203fc04915f9016e71480218b2e1664aad400780fe381c02d8df91776036c0518d4901c2008400386250c32066424081a081b7028c6a480e10391028e03f8021000e05ec6d481851b821b2c36c8bb280b70084003805b0322352202dc07f1c0e00e407180a305c237ac026822900b645340cf81491c5601f40cc8ddc814700840038dc117ea061ca8c8e1280b7038c02d807f1c0e42fc6ea8309004204f401985970b360abc70f914d0146447c3f28343077237040a48ce703a5028e2cb8c37014638bc4438e2a80b701140208330804301fc7038221043a37e485f8dd4800f0084715807f1c0e04f40038d9701de036c6a481e90216016c06b914d1bf107a603f8e070b2a166c18483071baa384c14281f681b7001c6cb80ef004238ac03f8e07027a1654068805b02160c245108dd480b703bc0218e2b00fe381c09e80330b2e16643c687930f32447c20a84191c524b7c2074007804238ac03f8e07027a00cc2cb804b0146036c3f28793033e001c6b280410ed21edc02d8dd5061209bc0858da901da00340f481ed098635241308df9141a0d0c63e8ce28987166c2cc80392105016e0108e2b033e028c0038d6500fe42fc6fc80411c0e04f401985950b3642e49cf81f71bd638bc12e88b2800f0084715819f01b6) (ReplayFast.packedGroup 6 0x42c0a385871ace001c0e187b91ada166c2ca92351ab6167c0618d5d0b7e071411a861f0c4e35bc351866305d6104c16483ad0e9d07166b58d6d0b2a165c6b087071a49051e063810b0b0e359c00381c30f7235b42cd8595246a356c2cf80390186165c21c92910fbe35742df89bb0569039e063810b0b0e070c2cd8595246a356c01c87fd252200e4085859b0386165491a80c71ab6161c3fe804b091a359c00387b91ada167c02b80c301ce07146ae8229063e01f46b081470faa35520e2c00707a2167c40f929c81cf00e4085859b0386165491a80c71ab6161c3fe80e7091a359c00387b91ada167c31386d90b2e12fc26081c5063e213c6ae8d6306c24a742df880d17ba1edc9d7836f21090716063810b1ad6001c0e187b91ada166c2ca92351ab6167c6b080db0e0e071454647fd891a031c6b3800703861ee46b6859f0d961b5c2ca8d570ffa10e425f8d6b0a1a13bc66c81c514c91ff60638d57000e0f440e187b91ada167c02b87fd1ad613bc1fe881fa81220323fec0c7000e070c02a80c30fbe357494e85bf10261f1492147df809a0ad22c3c49b03410ad68a2914c82c312740d0410b82161b2c07381c30db20b942c3410b809200e404390e703860b943dc859b0b2a48d402880c30db20ad424f80c1053221c408581a1025203b400386250dae165c6c68d911b26366450881d707a24a4c5ee853102c21efa0d0c5970b321dfa085c1c3010e030c24f80c105320ad4024803921ce03b417287b90b36165491a805300aa367c6f78db11bbe06846c481731c8a1a8c3ef810b0f1a1dcc25047df9b12166c2ca92351bbe0c2c4e8884f1c31058600380370b2a165c0eb859f0eba058467d47b988760f6a15ac08701860ad424f80c08f230f441fe42b5810e012401c90e7056a03b43adc05302350ad60e182b50532021c05382e50b36165491a80550f421f143ad83b51ba612846f4475b9bce12846e841c381a62d6c3ad879103861ee40de8df68f730ee46f880f9272235ea3c8c0490072021c87381291b2906662ca859703311df607890b48013107488f4007800e4de400444ff8ed2454c25bc17527d901fe0b980f1247d00260038d11000e16542cc8619001218948ad40098012001c27f807f01aa034c1fa8dfd010e029c70b818f1c0213fc17285950b2e4a1c4e28a5880ff002400384ff274216542cb807f13fe1df4681846127324a1c03387b90fbe390471e8e371b1229643fe818b07f6039c25b8db110461e4404647fda7664ed407684c31b611f7e3dc87d18b2a165c52b8a590bba29723dcc0070efa4e640338595250e01fc004803f19ba1ee40bc81891ae51ee636b86cb01ce1434646878903122ee23c4c1891b0d1df63be81168343012c0d0477d8bf2001a3adc0d3019a35122d9c1411c1914768ab938287eb03549bd43f1994e177465242bb8d961b642cb859b041e0aec197418b9c824dfc71b40fd85ca4b0a004c0070316002407e85f90b06074a07ec5950b3201d407e407f9c02001a004c009000e16542cc8d590b6634446e483f11b6a087c01a8dc5084e0fd49bc8dc700fe36e49b980d70a3a42749b8451d81ae208c9bc8dc70ade12e4230846f27c634fa03fc3f51b8a012401f859b0b3214740688d3f010e00bc07a914d07ea01242cc859b007e371428e80d11a7e021c01780f51b1e4de46e3856f05ca037403f86cb0dae189c36c8597046a42bc2158dc3125a14342778cdb0aae06f408f8dbf06c619961cd8bdc8a3b0fc417283f51b6e01146e48dc5084e36d410f80350a3a1dac3e28db71b92087c2ca9287125a490a28ed3791b8e04e49b843f59b9237142138d750a3a34fc068866507ea04f409f8dbb2a2e371a1fac3f11b6a0b946db80451b92087c01a803f0b2a16643b491530eb636841fa94068eb70b946db80490b3616640478e05005e363c07692ee8ccb371428e8d3f01a235d46e4842707e236d410f8049007e187c313861926e61aa467c829111f219947028d8f032204cc2ca859920820fd623083f48ccb34fc33289ea8a3b35d428e813f0eb514766e2851d01ae1df46dc478385ca1b2c36c83348efb0b9402485990b3600fc043802f0d961b5c36c81b9020e161e0d883348a3b4f8c6e483f11b6a087c01a8dc5084e161c88f88330eda208c2309379084e16542cb8dc70ade12e496c851c8b0f165402385868eb74de46e343f19b9226ac6dd8d1126f2371c38390bf0c3e18649b986a91981062e004818b1b95097e11c90ae8317069c6b740fd87e2189430c80e92699036e12f8caa8013001c30f85950b2e166400480db091a42ec0c5939907ea16cc21985db01fa160c99e938e8ddf18bc42545db9c7a123c71b418b8b2e123485d8dc3091e176a06dc00901b6062a2c3d2871b85062e0038d110b2a166400385b30162187c3128587095238dc2ca85970315036e00480b1000e187c31285950b2e0fe406d8e011a2212a471e818b948e062c52246d18266542a31cc7c50f110f6e2ca859707b5177e20d8fc28bb734446e243db8d4242aa06dc3f90012036a0c5c5dd1495036e312861f016212ac2548a3e8013001c31286d701b600246d083db09fe3714065853126f2371c2b78425031611842ef8dc3091e176a2efc0cb0b2e42ec246875a831713fc6e280b10c3e18942ca859907e201d421580af0952)) (q (ReplayFast.packedGroup 6 0xf6c4bd440187364c0a1fac98907c62614036806b124a0d140f3803b007200f419d8ee91ce6064445f43e381fa25ea0a3c6e3018a1bc40a343db8dc60314378810b07361ce44528835028f1c2c8d985d9028d0dde29d896e85cb0e6c85342e188da404a15dc39525c10ad6833872106ee246a157c92f0bce24c212fc9c30bce274a0ffc0432259070e19d92e4834b190c2dd41a18b2245620cfcf4f06163db2062c98d018a21ca0b0c93d01fa250a0a3d2a512fd03161d689850cfa01b4037810b018a1d1c07e898312f617fc37185e70c5e4a944bf86f30cb244d4972824b05ae23b2085c33b124903164c485570ac225d429a896e81670e34059405b8102031402d951a820f164487d87c7234103f6376946e8167092c32991e480af0d9c3604053809a012431486210591004e06f80128043059c180920e802710b424e84d2801f1c5c38e8390801b003402b80e7001e363c06181d300f201dc35a400d801e003400383e10c4a1864009805701ce003c6c780c3232e003c6cf805701ce363c00680530186001c6ce8147004201446cc8413243e0ae42308d8d191a028c9e28bb880af039c0078d8f001a001c1f086250c321604009cd9b0196355c24093e2801f003c00985810186072400740518c4a1b5c08187268027003c00680c3000e0f8431286d70c3212049119289082614c415b400f801a039c36b86d9033e042c073819f1b4203cc07e800d01861b5c36c8013003e041c0288db90192356405980570876097c16980e7001a03f40cf8da101e6004c36b86d9020e030c0288db9019235640598db5003e015c0d08db703ae05846e18dbb17e61f143d0800f1755015e073800707c2163c02b41a1887608b485782ba81671b2c36c89ab037a0cba02bc6d70c4a14c42ca80570a7a326202bc59514ad01460118da1000e0f842ca859b246a1ee4053858f1b7a060c52b401381ce36840068039018616542cd80571ab203240428db9246a1ee46da80510026013c010842d056a051a028c59b00ae165c15781be8027001c0738dc307a237240288055006e36dc49681d700261d7440287bf253a02cc0ff419f801a039c00383e10b2a165c2cd819f1b8a06842618057009a013c6ac80c91b7248d43dc858f125a26ea0d0c0e7033e371400685950b3603dc0d98d59019236e491a80071aea0f842ca95190f7236f42c7819314ad067e07381a081fb039c07e819f1b8a068606580d71ab236e40d88782833f003406180fd0572104c073800707c216540cf80f71aea32dc52f81931b7a0a142c785e326d62e320cfc0e70b2e130c02b8067009a013c4e78d59125a03241ed8db881fb0034073805300aa030c00383e10b2a18642cd86c51b4203cc0cf81a100ae35640648db9246a1ee46da858f01fa104c39486a305ce0bb414c82291b6e046c3e184a081fb1ee42c380fc8343067c0738da1001a030c00383e10c4a1b5c0119089082614c40d281c3087206842c783db0bc6066469141c39b8e051c0108c9309de370a0d2c0e70046030c8448413050a36f40c18a5e834316545478cff0a6e15e468a419f81ce003436b86d90217371406580d71ab236e402b81072722453207ec5950b2e166c69381bf055e24b202bc0390b361664170400d8216003406780c51abe039c0d38db8801b45340cf810b018a039c061800d05ca4b1c6ac400da29a03f43dc81a1028e008408580c501ce014c02b80550186001c0d281c31b8e36dc4968dc307a213bc200935d102600349dd41c383864b0c6b741c3846a187c31386a31afe0baa0d2c10b018a039c36586d91b1e06946ab41478d961b5c0a3850c834b069419a41a1821603440d08e3f01a2039c6e280cf2a0a37f20d0c19f0186465c21c819f0216033c06280e7018635646dc849f09ae1a8c6e5419f8216067c2bc80d101ce37142c48e3e833f042c06880e70d961b5c0cf850d0a9a06842d08dc4833f042c073819f01fa0f8c0e185811b1d0f8e2c08dc68647001c1f081c58c4a186424441c38ada033c06280e700a6015c00385811ab236e46e187b905ca0f44277892d0802202c416851881fb042c06780c501a2039c07e419f8216033c06280d101ce008407ecdc51ad203f46fe410b8216352c0738d3f0f76069c69b80cb1a9a00840a3c42d13f1042e0738d3f0216069c69b410b821634ec0738d3f0186032c0648d4d1a8a16040a381d30f72354469c807902aa055c4fc90bf1a8e353c1f18d40828f032c6a680c91a8a039c69f858109de4d2c6a7410b828e3534065810b1a6d051e0738d3f029e030c2d7410b81ce069c69f40e780ae001c06680c70386039c6798d370f720b946a88d4302c2352c1e885bf021634ec0d98d3d01e6051c0cf840125a6287a0cfc1611a9613ac2778d4f0af2067a0a3c0e7019a042c69d805719e6031c69b81c305ca350c3dc8d5102c2352c2df8147000e0f4402480c31a7207142778d4f08720ad20e2c32310cd051e00385950b2e00f44dc859f1a81042e07380cd018e06e469b40e78386035407383f517fe385c08581b7076a3882085c0e703860fd417286cb0db206f419a40e78b36070c2ca9235018e001c2cb87b9021635b46ad859f0b0e359c07381471ad612fc02682af09160c7c6b081c50e0e31ec1fd812f19c9122e6b58d670382001c6ab848b1aaa31dc0df44bf818e) (q (ReplayFast.packedGroup 6 0x42e01c803d1f663a041318fea802f005c00c806d01661214107809d0dfe01b4035834502161ca40b0c6c928f1042e04e86ff0c2e33da00bc0170ac2027200bc16100d601bc00b89390e2a1c9404e8747003201b40598485041e1bfc1a280fd00d200e401f84e909ae120c1d7832d06560bbc0978469048a0e640858bfb137e27244cf89a70fda497c8f544e98ad20272242c09d01fa006c03784850e8e471427485038ad2102a274c567013912fe3179556821724944c1810b23051216a0f809c88d30584059890d121614cc481401780da01ac1a2809d08d21c8c0598017003601b437f82f9074a0cbc19690ff20da141c2b084e888d301b40358345013a02cc00c86ff240a0be41d2867526550f8e17c833486e73b540c88e62813b027449b809d11ca05844da81c700d601a40e9803b007201b44ec8345067639920b0c3e30166241c4c280b300d201b40b082eb230e251c1b988be86ef02744c643738a7602744c6854912dd058604e816105aa260c8c3898d117e251c2a4837682c3058407e806b00d200ec01c803f00da01bc1b99187068a11a473e8efb1fae0cec0c888b088d3042c01c8e7908e2251a1b9c09d003601b403785ff06e6275446b84690bba271ca3d85530a9e102a234c03b00723a040c88efe86e7179c7fe4161813a1d244c640c5873e0914a48409d890a0274234809d090a02cc034806d018a0bac1b9864d007a43bc47b887f1261027624280b300d201b406282eb06e603f4326809d007a4dbc25f816121de23cc43f892e897f1934242936f06e603f4a39892e890b03143268cc1073a54d41b980fd137e02cc034806d018a0bac326803d114e1f34242894121de23ec9898932890b19344519069278e24ca234c6f1018a193449f8931020e0dc446b4373813a03144e9864d05aa0dcc234809d13ae01ac0368935068a0cec7ef4469818a02cc034806d05d5110e18583091d090dce06287330e9d0d5601d803d060a0c1c7774295807600f47db830b1e09041e178926c818b02740838935020e03f44978107018a01ac034806d00de0a541c088b0852b19341ce80c5052a1bc4a5388a70b2218ec82d8645047a0b3445587650f9a0f24135818d087e00e401f848908d222da14ac933020f031412e80b322ee1934166839d047a19a404e8711007a0dec43f82950dee275c38b80fd0c8a26fc4e4863b0ece079c2cb866d020e25047d78fb1087e0d5431542958c9a031443f809d294e229c3e6931313ae03f44df40c58c9a027406283730c8a0a54476941d23ca0b2c127894112361bc41ce833b294e22ac3b284bf07890a56326829511d223ec17886f124da0dc44564295813a193406283730c8a507401c803d052a03f401f8503125e24cc37894a7114e15343518485123e539422184411252157c490454d818a193404e934506e5140e326838b873e19a41c593c686e723f44eb941d0c920b2c8f2824f126a34b44a140c5813a031447e89d70c920d94326809d007200f437883731286093c1488935073a529c165833b228d0dce37883650c9a027493682f1126903161b280c5071a0dcc49c438ba272140a1b9c9250c9a0bc4343926c818b23ec326839d016645dc04e858711d21bac32283650de20ceca5388a5115620d43b2870b23660f1c2ec88f50cda1a9c456874d038e23c204ec0c50716027432d854d06e5163e01e803f2875153601c803f289a120a1b9c09d0d0203141b9838911d2153499b88a28a9b027434080c506e60e242a694bb11dd15368b883738c9a0274318892506e624e2233c655007200f401f829509110dce1b982ba87171b7c373854d12f50e260598069007200f40368655049e0bac14840c58c9a0e74062809d12a6446c451891f266e027215dc39f0cc502764c1858f0c7a02cc01e803f0b5e1ac404e86430b7216844928985120e23b42dd85d912fe0e2483386f10cd2170c864409d8b5e163c059809d11fe239c48881e70166239c47f871f007200f415d88ae813b16bc476897b00d601a4036806f071608f4334858f0e2201ac034806d00de46343f4889b22da189c04e84670b4a22c2313d18d11361f342c7823d0c7a09b40f389248b5f163c31e85af0c9a1ac4313836d248d189e324862706ca4794127837f1235189e358864d0cd216bc2c7863d0c4d1ac637489248c9b02cc483458f8c9a260c4a388ed0b1e16be059839d120d163e2c7803d007e16bc31b89250dd225ec2dc85a1130a17644bf86f113ed16be4928039007a1ba434385af11461d843908365052a48b2343c6f11309198e12293608c9b18fc0598907124a19a411e86e907120e743588627a19224e437c917112cd17c632185a08b5f02cc01c803f2436435c4818667291624122d0c03d007e17c22c7c6470c9223aa2c4c12f0655161e47e80fd11e5153601e803f0c9a16ea261d1470e75130632d8686897f0df445a448b84aa0e8497843db8cb643b215ac2cb219d051e02186d0818b151445f40b3818a26140598899106a042c0a340b381660f6c31f89850dc21c841b29063056903161ed80c50166261437086f1239e22644498835209e2254898848b0bb2042c385448b807a00fc95289c713720fd632185b887b7261405980c5007a00fc476917f13064bcc2ec85e7287e25ea059c98507ea26241ed80b311d90f6e4c480fd1272) (ReplayFast.packedGroup 6 0x1d9e00a949c8ebb00549fa474b802a2602375c01522891b9e00a89ca8dab005466e4169802a05a2368c0152665138600a84e08d97005482446c1802a412a22ac01508a91aee00a90f08d63005484d46a7802a424a017c015005d01f600a807c85ff005436a830105fe093c8f74697a18243a4a8346958cfa19d4107468790e64bda337c39d10a1177e02385de87b31c0c1ec43538df20d4a331c62f284116ee33885ba87cb05cc1f2464d8e3a4752321c6690fe5163e371858e88d319f4234463d882e1e42250c213094118ee06393828c6f166441b46278cb62caa096c2fd025917ce1ba925a8be31c54a0b45d184364ef22e1c64729f516ee226941a8b731b9435d430f85e20c3a2d7c6e52475169631a931c8b431b8c99d459f8de24c522c7c6f12641001609c80048b0f10ec6a945538e06449a2a6c037237d1516236825e8a3b3e141dc900286ef0e141bb4507871a16aa281c6f9249911a617d83af04a6082423482c889ff150c46944e981de04cc97544b782860504386448585be4a32234c6ff03720cd2233c015051e11621fec015217a443a1fac5f321850fa601884fe87cb031c3be4389818e14721bfca8f154a2a749b789fc86ef0dfc1c189da80171e1c40780b700160ff21aac3d1082e0fa21a8c03101a21daa189c153292d0b86382812f0a190abe03a80730bf90a8619591f5065d0a5605f867f22f10a363708c9e84df1b843748b8a84db10e4137425f819a12da128c033006239220b0c62f0dea144498f410b828a035c3b740ff9972079c375863b05e209041b780ff23fe0c4c426885520f61f3c1a8826d02f6298207fccb90bb21d9c59d92a5234d03f600a86d5227a4442059c027005605c2052c09d1f1e0edc7bd409d87864022037c0df253501b621083e480d7195412880a5052101a601a9214807f04e408e403d896a12bc5e7403b9eea3a942478f7280730054025916880373a5477882a31df1005e3a59174802b005c00d80150072176401d89570b1e097c4eb403b802a251c01c85d90036163c01f803b11ee23cc2f388fa807700e42ec858f0166006c01d89151222179c48b403b807217642c789250076197c374837701fa1ecc44e895f0966155c4d4403b807e00e42ec858f016601a4036801b05d6249400b803d137a55b41ca80fe8073006c4c18039124a005c01d8988807f02cc034806d00360bac00b8389013900ee3ca92a6807302cc00d801501fa249400b8919122a241448186e90cba4cd447383890722119a00ccebd205e0a8c7e8401581fa256c00a80b30036245432e8925002e246437484af00321ecc47340198166006c00a8915095e197400b89190c7a1104034806f01fa11842698377124a006401e806d007600e444d881b108a124434283f90bb2042ca3d820f122616fc7d4403b807e249401e8fbf00763c3c184806b201500e631e86e90e4211c401c410b816600f401f85d90b3e511200ac0150036005c4e9854511ad0056034806f003603f423084d306ee005405980c1007a12bc0858dd71bb63ab40b083af1f790586319829f05424464991886a8217006c08580b300d200ec03682eb05aa3bf2085c925003602cc034806d061201ac17582d51fb101ae035806d068900e601d8039007a394c1858e7681fb15a41bb409d8722507200dc92506ee00f401f80fd07ea01b40358345013a006c07e810b003202cc1078917137e18dc0b08941073244da0b0c6ff074a45ba085c0b3122e0dfc337806f0b2e17c437e85d1137e463444d88930f9a41ec98993c711f62504324909f074a0be4851850b065d03f6059806d00d60d1404e801b122e0dfc01c803d0bb203f44df87cb231a23ec449864920f64f1c4a0824f26721a7c14840fd8166006401e803f00da042a00dc37f0dd20cec00d918d113220d407e85d90e161bd42ab85670ac2266429a899281fb006c19d803d007e03f43a58f7881fb0cec00d837f231a226441a91b3067601ac037828d135a159c293899d1382233c2888f76803700f401f80fd07ea03f419d80b300d6006400d806d00de05844d4828d041e26e42b3840f0a4e266c2888fc92029058619d866f007200fc3a5933d201a3a1c238894a81fb0cec07e8039007e191c32186950d2e252c80682e11d0d03f64bd85f10166006401e803f00da01bc10785fb01fa16ea04ec06d00d60d1400b80b3003200f401f809d1386042e32185f10b76083c07ec6c302c1027600b89d70dca0cec059891900da01ac1a2809d11fa192407e810b12864f1c3f68835055e0a5480c82cb25010a5600b89d7067601b403583450166246407e810b12864f1c3f685d9052a20d4372833b28550abe00b874b236626c44e6828d0bb2422c14ac56713410a3637e866f003601bc2e885670a05042e00b80b31232027447e8649007200f401f824f0522238499c874b0d3e26c44e081c71ee103f600b803b007200f47748e730322238204ec0b3007a097416681e722ee3eb200bc92500da005c0358345013a00ec01e918906aa0a5204ec017013a03f438f80b300d601a401c803d00da01bc3a385ff05d60d14146810b11f6161c47388e911ee0cec16a85e71fb9042e07e809d0e8e005c01e80b300d201b4175956d021626fc07f89328217005c036809d00de03f43a385ff016601a4175956d021601ac1a293ff055d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x63e4cd818f1dc9266e0c489b49267032c06b8eb4926324cc4988ee2910f4614443899b1da101ae035838e937321ec8098f11206e40c409e92ea925311bc2358e6a860b0c1449449998192260442193ab1331063e0c78f0a936b064c7c249b1882604124d6c19312fe05fc79b499f8d0640c2431c99f10c605e476849ab890619448de8487089e0fca4d4c173030e3d2a4d3c65504f218aa2dfc5bf1ff90c1e7b583b91fbd0c161838ef5060a3b9a4d0c18902f20634723499f8312218e4318f3e933b05ec0be8e889337061473049999e623ca43418f2e8b7f3f1c2df8ff68d1b1a0c81740c98d1a03224c9d23307022ae21e0c3c1234a3dac1df8fde93073a0c74886831d1d247e439891e9087260c780454781aa049423588430a8d26362ab82e893073c4c3418f1092b7260c4ad8ede931355247fe49858cfa47c24c1c18902f23b324c0cfa71ed525fe0c4818f02f23b2a4bdc2b1065525d62268651090d02ae04480aa926b15cca2b48f79f1224d447b496f8ac21c9a4a5c18f129506560c181951cb10dce1b9818d0312392a4b3d2a52715257e30c8625090125761db8f5e921b2c0c341890c865b223c8e4832c92b705fc79d430792520c2c1838fac91af010c46b4957808e010c790452580ea01c4292495383b21a524a5c18d02f2397a4a3c1911cd9149e0ac8baf0a4d250e0c68e529283303c6388c0f095e30e249fc93f031e0624784493f9f06064c771493d927e24f40c981951c9124fe0c78189031a393a49ece6703223b6249cc5e70bc23102486c8ff031205e476748ff921a05fc79e48f591ea23fa49bc27523b524d61e183bb200924ce0c4818d1ca924c60c88e6e916722cc3c643fd85f60ff2476c2d711d924be32d8b5c92533ebc7e983091ded0e961d2921686430b5c16a8aa685130a2419049258c36511a48cc8af19551f0e16a87c2833f067c7698ed7060a3b6248bc919122d01fe09d807e81a31ba430a40cf81a2033a46bc04711ad23fe47f8ebf026e3b5a161c681058612cc5b440d181a60342067c0d101ae033c73649218ad2300a48fc6ff0541242e021890a923717f42fa823328e91a36069868c921b243476f40c981921a3248cc3c307763c0a47ac13b11e9245e77c83b91de9245610d82211e9d032606b80c8922710647cc4911843a08947d9490d9daa1a0c771490b808a010474d4907843a08947ac49038086240a0cfc19f060e0c247a84905835e3d12286c1af0a19240e0208e988d171a2c65548ff827a04ec0998f1a8a8b3d1474185451fe923f6026807c91f723ec81f841d206d23ee2138419207123e675a927f1d05034606880cd01aa39fa068ce6301a23d9247bcfd907723fba47ac141026a3b02346d255249e3aca345c5e11509180634686010d1523ce2b98ff891e318c43708b0087cb3ad47b58f0107ca3d12477c2d705aa2aba476c2d5156923ae16b82d515510f0616583c1234923a633c944887830f0491248e7a0260f0c7d0413f827604fa064c0c91d51239616b8ade8857013c215807c91c315cc2b8903a91af010474f413f827e04cc79148cf826a050c7614009808e002245fc29b053e3a4a45bc6472a2122d62178501029a149a459c79926d11e2ea8286a88c7b123c28d878b0c791de6068875f0eda1e043bc93e9095a028213ec27d282522c645888b3044608547e548b391623f0410c8fdc9163085c11282211f890d5695d8354915f330425a84b318251c06380850c915b13ec97e91c7005a3d0244ed23314020da44ed488782ea05cc72b487d88e20644516487b90f611bc2358e8c90f740c42388e8e8e8b06a43a248719d6a123c7fb4865843a08847da486382fe3b92248c2db09211936262864c90af1aec86c4855871a438207ec6d901f900560248014821f04dc0778307021d2146117827b05d9076e0ed81f0909b10942394831844a00cc09e92aa8953189430f84a887ff123c28d878b07fd1a86072843327e1134e0a18830887703ac350843b09a5140e17883670dd2140a425c5d721f11f0e1cc83670f8520de95086830eb520ce89f83c7105b04d40a184f286a7057c1a948239f2211c4736481f9ef6405c2ba90129027196ca6d480f80960134195403d807a2f1c2598bc281ff2e3c57380ff17c92036378952a90170dc40834805980606fa2e0c245073e0d3a248c845103612cca7a82d90926124420e8afe8b270bc41b3834a89db1bd442d88350b26170427687088e5b1cb439786c92431119632d824105ae0e6c1b4915d0fbe49cc4358464900701e48ee47fd85e20682202c20d08091fce1cd90d720d6484a13bc0e504ee0cf6045833c8fab15c40a185a68def0344a03436186c24bb436c83010f05059607981648cef1bdc37c86f10fa9101633b924b080a02fc1d582c904ae094c147802f025250d224ec42d093a200a3f6c4f90ad51fa6454873b0cd21ce437c910b241a442429b8a95149629ac88689fa8fbf090432d82d729624f3a3eac25b19d51f3e11394428f971c5c33686450c551f0e1e4917310d118e631d863903f91efe22783de84d318d413447b3806200d416b82648f2b10cc269475b90fa43a48d64269806200d4134464f81e61e043cc875b2705005600a864e898b005426245a9802a16a23c8c0152a1d1e0e00a91ee8efb0054a68428f802a0a3a3b5c0152759) (ReplayFast.packedGroup 6 0x2e9c8b5893d13e60e742b8812a83ef191439785ab0a3e06d45d39353127a07dc1318f811dc23d5c18589b884c726e498889fa83f31b0407f41e7a6222812095d3531cd23df40fb82631ea5048e30e90c681ff1fac07f812317ca048c5ea81230b5604ac5638b6517b62f840f3837b0a220cec7dc81f9200104ae2d5865314021be45b28be12a5222045aa904f294e2c3a091c1232aea328a091c5ab073604ac328873114021b0c36f87fd0246282c56c8b7f12823242091c39b0fd220ac37c84dd0e722294451883510ee2e145c584f121160fe42ec85dd02462e1a095c9d10b561ff40958533183104ae1cd86f909ba14cc39c88a5114641a4095860b16d5274699786df0ffa14cc60c839b0df2137439c88a316d621de178836710ed1ff6643839b0df21ce44528835170254a464f460b8e2a1ff2095cb6f2abe2b7a07fc12b0c1616ac07f460b97ca4cbc4ff865314021cbc363860b299e49744fd8f808c1727fc5c783670abe3e044fd89d9036a1a8c4fe853113ee4a8c11883448257280c095855f142104ae1cd812b0ca2533c50089d506d62272095c39b29121b7c2af860b16fe0d9c60c8ad902563132305c55f07361be44e887390c16229c50e8b6b157a50445ba4a1d87361be439c88a320d2229441a955f2a522b92501c6531402157c5018a1197aa2d9437c8be1179a0406080952894070e6c50194cf29de2752501c5ab1406282e5bf83672786041c5aa8b2c9407157c1cd86f90e7222a43b18a0316d62dd45c58a05095a14440e3857694070e6c37c8739114a20d4a948c250a8229724e8c39b0df21ce445487630abe0d9c37c8b6b16ea2e2c256851113a215da500c7550e5d27fe64a89d78a2233224e8c3bf076a2d9c38647eb8e4e1b044eb8bd90fe228044ff89d7073627443f5492989b624a24e8c75113a205e47c249d18ea240744e88f849403275c65649ff93ae28724fec07929ed27de2b894aa93b327642b885732045275e39389d70d8305bc36049d793ee275a4eac9d51efa27ee2b885732036408c1dd86a31fd127e681685711f1d27de4fb854306d62f8a4fbca1b06da297a1d8c9f707660ec47ae49f79ede0ef47b04361a07a3e942b78fa085ff15ac38e824f0c920bfc1b081b523a527d6223883929b1279e21f852e93b33e042b78f7e912f1644317889693af1d444ead0270ae23e124e8c1bb037a525479646998d221a6230dc61b0c421aaa4e3c27902da11dc31549b9940614cc50349ab873a4144a5348bf8a6e1504619421b8446086c10a8faa853b22fc779829d1d2d11c6003847108d635324ccc12f28492606378839b05e2538c82a4941a94a4b6a494c2bb166124660ac91288d331a643154205840a0caa489c6e91705239e827910a8d6f191c9bb468b873253ca320c5371939120e1cd839d162504ae333864104824b6c93891390d6e46ba01ec12b007a4d2c2b384828ac7208c49444838b2a165c340875510a6372c65a868a807b00f42b1803d12221c5c4cc812b0d02143c9a58755137226048de827f25ea51dc915887b172e28f451a9239147500f62b384f909fa24444cc812b05961a04915934b11ce09fc1c684830eaa46f44d58b97236e00f448944838eaa120a473c681137204aa0c2c1851e09100631792e4807b1a0448c88e7007a10044a0444f889e121a4dcc5f727b644cc2944981a42243d429448e79302239c2598c16889f113ca1349998d0204ac21c856526c9260e3708b9e930312d4473429f9f9e0a6c14f8eae87ff10641ff409d813a2602433ce99053a3c5a0c2c1851d0d0476433811d01e63b124c0cfdf07723fca005c86700161e7a4a9c0f3143d120e4d5848292273cbc78880ef13712436147832e85ff1b6417f44658c661192467c3a12ac50e9637f83a48f9704ec46745858b2e1f2a109c21320b909b62c2826c844f089c4a944758c6611d2152c65f05491dae37691de87d303341f4471b8e361daa473cc79095e30fa346c4271225016e346902a80333af4748801900b5210e04589c6825746dc2ae812b0e4d04f67ae813d1da904ae91593db232e27448de884302561a044c186811ffe26044868a550ae6239c4794983887215949664843a456210a47cc8f9163614ec5a448f98a8214dc58c48439222210c4e88681237a26ac24188f89223157439348f99ffe260c48848438aca1a0488b412b836615749a889d10d024f6c47c8727237a26647ff812b232e210c2b2911691f31594393819d0d02445c4e889ab26a221ec5cb84f9036a02947fc887111f10c1e05283071fe526c638b838d1361274e29b85411835274634085670ea926c64d88170939b1b2486549cba532432a4cfd57b1661245e0c48916922340cc4cf8ff482cb02140b248b19162223c48849c99d5649fc73849b58ae634024ccc08905720e340b848439302210c4cc81890ae626d24e3c9a7211126d678880f91e5d26ae8de8435135651da4c1c84310fa260a49cca3f18b614f46274915922a3d3410e8f5c925324e44da48239252208a4e2c28f28cd270e3188296935b0b5416b8aac92ff270c4d6897f03063b124e1c9ad12fe3b624d0c6d51b91251e4d089471cb206447624947830205fc72449439286251c76f49438312250a4e0c9a727bd2436486895a937f437434449bd8c5e18d456f49b5988e310a4cdc0f702e1)) (q (ReplayFast.packedGroup 6 0x70e67a8c6915e22e6c32e863505ae1b940e142a58cea1bf42b08c9709ba2f641528b308c230bc430842a582be0e64122943711421fbc303844718ea0b5415245bb950a0f322dacc030366069c443434f80a632b42b0853d192d0d2e1fc85ba80a7014c52a41698c2214ba0aec169293d014e657834b02ba1c741a785b50c9a18e42628255074e18dc95987f5087e014c3c8815b192e322426e852f107e22a48d6913125fa31ca31cc15d06960d3c2da862d0c9a18e43658cab0d6e1d645c146b795d62b0455886f906fa0e74a5388a5115620d43b2833b2a560f142ec82cb0d6d1b2e5918cab126e1cd445188ab21ee1d9436583810eb22e4c5868b7909ba0e741668447150a0f223acc87f16611b2e5918735114643dc5758ac115aa2ac426e837d0676111c54289aa8c732e6c5a4863915e119360b78451245244bc9598cab16622b7443f8b828b6b0d2c1a7815d0c9a1b2c3ac86450e3a13141d3949900a6008412a85b50ad51d6651a853b11f22db431c8acc8d970574316834e8c9b0d2c1a7864502ba05bc3268445898a00841d38445293119362af864d0d962bac53d8b3f18c20e7447387c68d971be4a6388a70f9a2a02326c15d02de48a41a7c34b02ba0ba45d6834f072a1d6432687b50fe228cc37c86cb13662d5c02b82cd073a529c0e087fe8fe3131401083a725664d4c02986ba8f6b0d3c0ae85390eb30e549924737914643dca27852e888b096422246cb8c7e14f45cd89d5169113d608c84f48c9b2bec29e8af088b7131412a850886970d2c644445786761b949e4434b869632a21c3c44d0c990d2e22b834b02ba116c5c187590cb61b2c64b90e3114e1f3456e83870e6e0e1c913852315f208ec0c093ce8eb32e0c0ad8add0d960e1c64b87378c6a196c26e90e30c1a228c3e3886b21ee14bc16b8613088e1a249e78c510956026c4ba46cb992e14ec60e463990fe32aa22ec5e723fd116e1a5862d02b9111622e845b0889115e22b815c892b05bc38e953d035244bc36690451605115e0b7897908931b2ca29444580a600ba1a5cc8919520d3ca4d86f9069632b21a7c15d28d21c9a1a5c65b122618c4357415d97b232bc0ae8c89192e091e1b5884a82bb32bc3f882470c8a115c2288cab126e25e4644897312ee136c1b5839b092a157c56e8c510482199c93591ad24ee1cdc93988a30f8e11242229069069e0d2c0ad815d05ea098c3ac8b310f6a0b3439e935f275e099a24ac71708264bfc24a44579912115c26d8c1d15ba0dac1cd82410c712a065988c1d282a2b7222bc2470fe21c5c2098a8125fe115c1d583d918a2329ca6f839b03f61a5a540cb1109b62cc460e836b048a18e6a54855f18a11256598880b1705091e6448a870fe21be465487550756136c32d836b0736435c71288a7114622ac3e6884520d21d942f98add0ca6092c123930f285a2a32123c39b0826425c32b871725ea514437c90d7114641a4453881b053232a46288b83194e1d6c34b87f30b260fec10c8613048e125431c8a80951b30746288ca7095e54ea543ccab19522cc4a398b82950b05e42974a8385e21b94308c7150c21271e0af940c925317843ad47f197b232b43f889c706f20eac49449c799561b8449b8a8306f2271c5428ca709b619843574a858dc21c0c8fb820d11d2537c2028a851126413c64491ad18a12a168c687210c7e2b7a541c37912512a066538c8918a220dc5db49c7938e32ba53fc39f297217024e3cca917b232b465586310cb624dc37095428c3755ac324827f1086271c30d4941888e20e249bc6f1128116d63c18209052906962da81a50d1e24da0b9cf0b1f0a05cc7a54a7da3363daa53dcc2d282a2cfa51acccd0df228d2522c38d265d0d361cd834d0e7528d66188af11692529ca5794149467333429e8cde92f7147480e41ab811226c415c408f811e03740d5897b0181288626a90f880b7016c7f94a1d99ea14ec61e4a119e363c641db8f1e9417203c4864a038f9604fc77045318da214c24fecc590a2231323dfc80f065e243436d87be93f701e403884d68887393c2218e7493ef2f842888bd493cf2dfc2888b8a91b7440485c44bd897a19c49f388da92bb401c7b38f8b07863fc21d8c3b11efa25747b643b5aad23fb41da8ff293ab1ba433486ae933702244cd49d18c1a22024dcce6703023cda4a0c6f519c108061008cac91c32974415c51114a11ff6a768c9e8fd700dc01a8f548e371374223934083b7223c0ed92628e173d6c7cb46c18ca251aa2c2c0752a050f7e20e9034861723847cf856f1f450bfe59b851116590b9683189f284c719cc38d41f9886610b41ef41f78de24c04385412b8dc61c2a02bc0570d8a1864398872700ae048e0b4912e81ff390c2b88dca80af1fac07f812300ae04ac6558caf17062b7443f9063166104ae2d5932f2452194c12786c902b628048e98cab195e4f0c1cb8c9719122e0c65284dd0c1a0cec44087392366228c65390f713ce161202bc12b265e1b7c65793c3192e2f646448b8309ba0e6c02b41ef8cb652f429741238d8203fc3f58123025716ac6558caf17b22e0c65282e515b9048e99786530d861b1c5008cab195e1bc40f78bd917062cc41b3810681ff1fac07f812b02462802095c7eb0e2e03fc0fc864529121b242d5856b05fe52d4338945f03ee27fc95f851f036a) (ReplayFast.packedGroup 6 0x155400b418399461be41cf401782d2155c1168be502d2005c1168183086e2f7c5e68be10e9a199c1c99319099243848de86df16ca170c1c7833b04fe535c0fb4183845a2f9400b822d09b62f5426e83930ca20a3432d90e3114e228c42e90f7179a111c2978a8517c2060ca6e8bdd0a062f6c3769525161e0f6445645038cb6438c453916d114a137438881a116c9136e0b4822d086f152c5eb43938a762f121b8c6350dc6179caa5889686a71fec41d85ba854b18d416b83db28061764aa2422d82d2155c00b822d02d107f60fe8ca2848b1914495422d8a960a942a5822d189a199c26d422d8a9608b45ba8b810cce0e4a116c22d048a152c178843706e20d4c3338c9d193e0e6c19d86e524d607dc68d8ada886f0d4c627437186e2199c3a691ad1982229445587db0eca175a122c2450a960a9664a8b8f1992328c62e83710549091632d854b048a10dc26dc393190d10de37c865b073e271c41f88a90736435a1cfc65b193e2e041b5839b05e2343c3eb87f70bad0dd632586ed11590916116854b0cb6313437c836b048a0e7c1ba43f9904e50f21c9c15f07250de698b8689013610fca7c43758cb62b4c1ba824122ba0e6c93b87c721ae41ac2f942458cb609141bc839f9442438a1bccb770dca0e6c19d83d90b3e17846354245909631b2116c54b045a2cec58f8b2f07f22cb2116c54b06f208b462e8c951946331491e815f138e1d34420883f22720914614931921c2332436f8b8f06ca1bd430842459946057c62e866b048a1c543078cb9210e0d9494b422d8a960de41cf822d086e43841b293c30a06057c4058b80886f19a4122874d19821bc493d8c9c845b315c3a684c926324d148de86c30d920e3c2e1827f10f21ab433693f9086e4f642fd822d22a10e7e2a5837909b646f42e0839f048a17c40af84470c860dac45045f1873e306c6438c99285e541a2e0cc0b0a76313a281c39f0b8244e445594d889b71d34660836b09b513d63a68cc486f3189c2a584f516762cbc1b5815f0c4e140c378927b0c260de227ac4f51946091438a8c5d192a111c4e3883d10821b7489c8cb90b560d94a1b44f586d60e7c122927709ea445453f45d787361bc417886e5067650cc3f942a58dea0a92281cb2716862d3c2eb89c689eb0e7ca9a90791146057c83493c7173d13b6122839f24e5136e37884db168241dc66844db8de2136c29d8b4d020e2e7226dcc1116e60a9461944d59f0a3a240ba8f4a86a70e6c1a9428d8de21be45f440c58e06031200bc017048f15540b441fd8a7630a2062c8e90809005e0b481fd002e07f40b4854b018a0a341238cca88af13ec27a9206848f091c5f14303a1822f72123c30302be091c63386670727111c1b583798bae55541a6430397e23354637836b0736541c45388a310ba41a41d5830315ea0e4c8eb901d0b0605e47be430384960b7ca6f92f103f64304682428d8a96115c29e834f0a7a152c146854b0a062e02062c303018a2f8a0e1c44709ba541c45190f70a5e2a140ad817f03023b6c0e18e68818b0c0c0b4854b018a2d8c6788c851a1a271c420913929e250da062cca102be0de46338b45088e190c1b580c486f31be41bc83f9938e20fc454839b2a0d0de69248b28860705a42a584570a7a0c0c1a7c54b19450c0e29e854b190e2cbc1bc86f9020e2e0217ac22305b90aee850841083fb05a42ab81fd192607f40b4854b051b14f464341fd851a332c15d828d198a2f9465f837903fa0bd444d885d29ba332217ac3790c2a1b8466441fd8c6224bc3878c7f12c6258464186fb0dc2178447887211136226442e8845106a13b4a208685287a1c2417a82170a2a48843b982d503f90a361468cc3051a0aec1818bd117ba24a4602430385760a34181834f07f246b43ad88a30bc243dc4e38d0887f3341469789c709aa22521a7cc8118de288444a408f84120b0404782c8851b0aec1819551125e0d3c31886f906f214f414686ae8607152c0b442bb82d20c0c2a58c9519260aec29e8cd085770aec29e8be6857718c41bc82bb07f24a942ec853d25e6334a1fcc53d16790c0e0b4830329e2136c6428c091a6619742a58d0d02be111c4e3883d1082206c89c94370be22d8c5838679075613ec106824b07f250c41644637895e18cc1cc94710d7a530c43544db8a96553a181c16906062f8c1b5854b0bae43e4650430386062f7c318865b070a0a5c5f0434f869e18c432d90e311461d841c2853d23222fba22bc53d17ad0d3e29e8bec860705a42a5839b06f21be429e828d29423272152c4dd02be2a0c4e341a1906a1b9431785e7060606820e1d081100905a652a805380a60d3c0b490eb00a615a4655834f02d2070c1529063071a2b746448ca918a2329c26d8b8305ae1bd432e8456854b0a940e1c05302d21bf433a8cab069e52044678af9191232a462884db15ba1bd432e8b830dca0cec2d792e5194a1764a844169869e014c99480530ad2322402981c30ac2325c5ec84dd19561bd40b4815f09ba32ac62884470a5e20f442e94dd194d05a60af8c751752111c1b886e505e205a2152ccab191232a426d8c51194e2cc4a6e85e110b621bc8ca41c39912014c2b4834f00a632ac37a856114120a9497e92a507b202cc2ec838f03861c4c26e8ca909b62f646288add1706057c223865d04821b941788da70ee1))) (q (q (ReplayFast.packedGroup 6 0x56c116920f166a2cdc0d08b32827b4f0ca5f88a7108a45b433384470a7630646128c1f06e2308a067cc5718b22dd4629833b0b7103068de8adf24be2b445728abd0cce0cec0fb853b0bb2179c2ee8ac915c6535457040ada37a152c56d8b81189e327c64c887f0dca199c19d8b2f03ee4c1c2ec92a51935023e0b48017014e00148de854b0c5a07f4573805f198a33245c785af1971017e26485c3062a00ee15c8525232500160b48017014e18b4002851f004207440e7819703360be486383350c3a4faa010c3a305f2431c30e87310d862e9c49e82b91512503a002c1690b06023c0b48017014e091c2a5874d0c5a02b412a83a7000a489c010928d1d764f7c15c828d019201c454482af211a0d6c47b8917027a1452010c017014e05a4123862d0a96023c0568005244e2e9c0ad874d06e644ac21b802119821bc419d8813173a2dec5ca84810e6900862bf874d2256084c21b83b9035e0e9c3a6912b101e0084392872326aa0cac102888f04120bb49e593cd00ea0abc1fb85631261001600b824702d2029c316854b011e02b41d3802104aa131439287230596489c0b5805f251a4ec49ef82b9058a0afc064845300c201c454493f9111e423448b89150182082401783d70a4a41b44ae83291422001475383b7007503067c383b71ee5017e00b8169014e091c316854b011e02b49138ba705960e9c12a87250e461d3410983b7077610dc1288a89175e122c20891b11262088c22b857b0afe06bc0d98f95019e250c48182c5057e4b0444786b1279604c41fb805f1046205425c40ad814e1c940b4874d002e0b9c05680c106ae063494693b127be0ae42298071151242341ad88f7122e3a8c7b08f63073a123c593833b1611063605381690e9a0b9c5d38372818302b405381690e9a0b9c00b818d16064a3484083a3037d02b605381690e9a005c056815b06ae03040f5839d059a2bcc56b81c315d907ae179839f0e362c92060c8eb135a23bc47684472a46137441c40ad814e05a43a682e70e46005c26d8cc101824a341d190e5037e02b48449081025215ec2bf8a8903d60d4c4ae83c3076e1c1c7c640c1928e42041d190e5037e0304038811689b70c8416b82d511d626b447788ed0dca111c19d9261106e17642f385231566239431187032a11115e16587250e461d342bf81b308ae250a240c4dd1281115e15f8683111e24c49e585f488a7471c2408453215201d4844418d88ae06340bc8e5a88af3ccc0c08e6287b32c0c4ad868311fd0d4e1a9818902f23b221a9cf3502fe3b5a047c169002e029c123854b06ca18b41d182f907b2023c0e881cf032e0cd438184f518ba328c5c78cc9192a32fc22b8447067648f4a6e885b06a5023e00b8169014e091c1ec816721ca0e8c316874d0e46023c9468ebb27624f7c15c80c900e22a2484688f709b6140c48b81eb08ae14520f5c06100e601d42c285fd0fba07ac3be451591623a8c76a8f69008200cc213805f104a3c9c2bd895c89b72a2422b835b9eba062477a408f802e05a4053824707b218b42a58ba706b6059c1d1874d0e4a2d7c26d880f086e0edc1b982e703fa145407593cd2582023a28ac2e705da214411b90d3254a4c9a281c33906822efa26dc74d22560dcc22bcd3109e90f66872862d0a96148c1ec858b27fa4b740fe43d98a4618a43a6862d244e2adc17383a30a962c0c84081bf18060f640fe44379cca06240c68e4c87b31c942bf8486866b0cd41978baf0d610e7e4d68b4085e723bc5a6422da94e22ac3b2839d13560f2417982d519820cec5624213928e0d5c5af41eb84162712053c1690aaa029c2ab8168814f07ac66581eb1926029c00b822d09ba084c2239343244d0d3e17c8456862b132487285230c464b749ab8878845b07ac66581eb192607ac0538017167214ac49c84470df21374a5388a321ee14bc0ad946109ba111c37c94a7114643dc297815b2619084e295893883d714f4053c169014e152c65040a7814e0d3c0b440a783d6005c0b483a30a96321c92c82130a9646b4053822d1701029e127838521ca4c242918b81235a228c3b080d1014e0e7459783151939029e0ce8f8f031a06247458f0d014e42641834213873e0e549928212873f093ca298938862b0b7c339887885e70e7489041eb802e05a40f5831505e6332c1ca83d917320e7c5be43d9872a316c1cf8aef20c62d1443f8cec873f13748d68447114643dc889852e862b05a400b82f306290e4e1b290c6862b332c0f58c5b1926111c12784dd0e6e46b2179c169002e14f40f5c1eb0a960bcc1bb940085e707ac1ca854b05e62bd45d08d0d1a1221fc8318b5085e7152c65182130cce0bcc55f8b910c7e1be44c186ae85e708b48318436845b1ba44518761239e2b6a109cc5f15a61be44249063164107ae0f583850a960df45d041eb849e07aca298ca083d70e4c2a5839f1946152c3a784c907b210dc45388a5114622ac42e87db106a1d843b2918d17021ba4643825d0df207ac5978c9f12da25c41ce833b20aa08b44d585150a260b2c16982d1031250e43b4831519361edc10990c083d72d2c1ce86f919fa26944d1833b20aa08b44d585150a260b4c16881890ed20c4418a87b705e607aa21bd1ad19a652b459e43d9874e1d9ca6f439f8a9624e21c9d469056d0a3633c82c4845b0df4a96401782d2) (ReplayFast.packedGroup 6 0x482416a82fe825340041db901a8203053c8af40cf8c32189400381c907c24782060cef71cf605ec7a140a787220e541af82590db20c0442b4057933a3c2a010c005004200ee2ab8052804300142b081d10042071c2b6803b00ae029c2b684cf1f4222bc19d85111ef6149c7d24057807645d4002403b804215b402b80050e8e00ec053d2c52aca15b426785410a6e22fc6068c3509660cec288901080771d1c0e3898d0ada133c2a08537117e303461a84b30a223e72010c569000b00140538543004200146654021800a029c01085431719008600280a70ada1d44002803b072a0df405381c71f0a067428f80208077001405380c128d200ec00280a7018315b4393403b8076001402bc0c1014d00ee01d8005014e015c2a18c9280af1be422886490a86033c4c58b3902ba098a01dc005014e15b43a98021800a0e441be80a7038e3e140d48543203a0e6c5f1400580ae005c002803b0c5a41d4396819b0041015e02b810102520812080c057192a04a409e810100ae18b41be81c70a6e342c5a98af706761bd4a9482cd1ca104a602b815f0251018603085ac82bf1394080413d82be191408081cf02790406080805702510406080813d80ae07f2080c057171e057c02b811f038e0df4080838f293e04f45f58cef168e0cec1cc92b6827b047c080838f293e157c2288717027a05ac19d85110dea54a4444888b111a21743b18765079a05bc33689a70d8212ac2bb416f96760e6414d830317a505ae603839916c104f609e86f5199104f6664833b290654a2080c56d0b9227fc1748f8080af040409e8057020213940e1405780ae040409e40578202070c0b581010ada015c0b78b7e80af0d941b585c9123a0ba402b416f838e157c37c8b0b073a26aca5388a5114622a4455882920d21d8c3b283c905a60b445c58511068215dc5b2892712462dd434584b10d7e0bdc88f824d09e505ae0af8101038619cc0e3856d08a247c41c7906f0b92279c1748ba71dc2064c7c0410182be04040c1816b03a2057c080818302d605bc1d1948703d505be0af8101030605ac37c837d038e150429b8c35067654a4440888d209e1d948d683cd056a30320b5c645039e05bc0b581ee845b0cec37889aa83df15049148c2f162e21fc565416b8df205bc2a0922903de46b445288ab106a1d94a94816b159e0e7482641ef82de157c4a28448839f05bc22241978de20cec178839b1a1e4ad20c1c101039e0df41168511130215045e2410183060404272819703d714dc5978adb10fe327a080c18302be116c0f5845b0532191437c8537273604040f741978c5a060e1be815f032e09440c182ae84a3065c1be815f04a20abe5ea8b2d2786041a128c53704a1065e0af82c3055e060e1c7856d05d20df432285370e62060c36285c9032e14244ec893d09964742161c53702be094415742b980ca018c1a2880e855f071c37c837d055e202c4d5833b17c10abe58782ff13022cda128c413293e060e1be856d17ae4e6c3fe898082bf060c0af81fc8307057c0c181c2842719441c341838306057c0f541838306057c32041838df252ec45288352a52060a0f7cb2f070e313a0c1d39b02bf060c0af84e5039d060e0af818303de05bc2a08959089107be0af818302de071c228906f04a248a41ac872327aa0b9c55b898f092a14c20c1c18309ca05bc2a089510891060e0e3865b2976229c422818303de05bc2b685412452157c55d82c321a907be0b7845120de54f4914835906ca1b1c9ea95250642240417384950da1060ea5d88a5106a1be4337952902d713942a094551639057e0c1821302be14dc66b415f8426060c0b5815f03a105ae29b8cd082bf084c0c1816b0426060c0af853717cd057e1be865b0426060c0e382f107361f0c0f7844d02be265c59e82cf15d2101416b8bb7199d057e0af834c83df071c3e1839b05e20df432d834d0e76057c45388a3115626544c88c5f20d21d942c983c703de0f22146c8031be9084e1098183039d084e0c18c9503062dfc0c18bd50ada19445008365038e323c3e1865b07360bc4a9a834d114e228c45590690eca157c2c983c7079231344b4896503df182430983390921060e0f7853717ae060c64e41ef83de071c109812904a315b488184510d8e275c17481031f49084e0f781c7042604f40e381ef04260944146854117910a3637c94bb114a20d4a948541179509461be81c703de084c37c82f107362d6441a9529045b150461242138ada440c22894cb0d8e0ba40818fa513f20e6c4fb42058a6e2e8a0fec537194507be2b6875483d714dc64341d18a8214dc61541cf8a8230620e1c5371701065e5d3811509ce41c20c6c16f089105ae29b8b90827b15045b540c18a860302094c5411851033e2a18b8d10162f8a060c541184d02b6059880f02e204a4486408f849e0e4a02fc4dd03dd00ee0538005002e0d940b482470c5a023c05680c1237a033c12286c90dbe04f422393c30e22017c5c294bf0a76229c5b5900f0992170c585803b241d017e9e1805f0a76309460f833b10fe52fc9838b15114a54cc610413da78631645ba8c53067621fc96b9307163e17649528c54819f4f0c06784470cce52fc45388a5114645b442290f7027a440c364816b17162e145c4837116fd05ae9e1816b09ba478c648845d191505ae388852f150a)) (q (ReplayFast.packedGroup 6 0x448a088c0050aa203b6015808b00422734a4440c980220014045802b01923aeca8c89cd265d03260bd8011000a159404c808b024d02662428c02812b1c5c07193fb082655aa045c011035206d40458095082a251a04ac01101160eac0da81a901c6117c13f939112fd022e0028705037606d400881a9229a022c060894700c2003c3919044811700440dd914d0756001412d81b503520e5c2b285510aba05ec34d86a30d260b2c01080610e2e448c4bf922b038627646558caf17062c8c19d84c280c300142a88910802300142ae8010805317345e04011800a096c382812f02f61544008819d034e06a4014800f071e0e44030859d0c92104c8a187230202559409690cb06560a8436d82fb0cda022c04a892501321d74a3e8700812b19b4209864904ea42e41fe90468117038413c83fd1fa900a600881a9000a1544ab2817b000a432c364930b005100ae0028551005300843a84011800a154412d8705025e05ec0f587170c8a00440d981b50166547c014816b0e460e3c0b780f70826450c04b80950d32121c14888db08b20cac0ee8baf07de0692014c17b0572001412d951f01661c1409784eb2852266c04480ed09c602b40b7846715122ebc1158345218a16ac0ef81310a1a4db41f98eb71dda24fc0e185cb133e088c169802903120eec78340299e3a06540ff401182f607ac38b80050aca154412d8705025e008400881bf0052251c0608723071e104c822402985721c5c38293e3251a021c6018413049619cc0e7820923e200a4a8e847f27821aec3df8111025900460f58717000a096c38280110e460e3c209802b208a251a015c1eb000a096c0bd8011071e104c12e872306ca06f432287170aa204bc142827929662c0c01480c912b6047418c8317063a141427b81e102ba00ac34793e10116018c270402b800a04bc12d817b0d020084275821b022e071c6558caf170600ac4c08bd8823b0014010817b025e15442b281eb0e2e06f4008872304b60e3c20994b304f200a44ad80c916060a1432284eb11ea0d4c11083c302be240c0a8811d0f3e049488f81710d1e022c0c881f51dba05fc79c4171a1621fb434641519d7e05fc78a411791ae057c346911f05ba1e7c08e88668053191438b81ee802306f41d5817b03d6191438b80050aca154412d812f09d61cc40b5897f2722045c08a922b00e21b1401481310d221a743508277133e070c0a8801105a605c41e194231f021fac3838182838728241be81c280e3045c08a80710b6107d623c83d483df1a44072833c83d700142a8872683bf450c8e8914082e33d1c0bc8f6c81ef165c336819e80f302cc915908d01ee4264170807902e20cac2068095215907465c1833b1955073e15f94df2519072638282a083571c74a46419f8e0a096c8c0415d8f9605720cac42908463e4a0c8c279051618aa0c0c191030205fc72641919cba0644764419393f6045a0c1c4290446447c905416b927a2e9c060c94b032a26e2015c97312ee0302014c115022e00ac014802300f201dc03880a9211216ac99781f502d505ee0bd80210ea905ee2a8800482df1c8c4d8838e82d74a8c918415f806600d4769415d827e280c09c8ebe82a3010c0208e9c827b037c84a4127825e06fa082c5751099035e398893d0d9202241ae8170818310943b740a786d6264a035c42d09ad00ee45f8a1c8043159c002c0050ac2001401d80210385014e23b89c0804300841be80050ac2155c02981c70182029c0da81af01ae041409e90db0dfe247c19583a524ca089c114806b0159041606b80a7174e06bc0da80050aae0304029856100421c6439f8741020a054432887230e324e1c0ae4105838e0df46de83b1033e08bc196827105720cbc32a86c907f9035e05381af036606d4002855705d2030402981c70ad22a245d780d721b645d420884d72376470c62640d7800a1bfc54480a70aae0304029856101ae04143938723035504160028719004215842ab80530182029c54486ff0e82035c5d78569024e19443a3872309ae0c8c082918120da0f742434127800a155c4b740d785d2071c1be8f810a6e1ff2053c005075e035c053800521b6049c840811700ee247a093c37d000a155c02981c70182035c053813d000a480c1c7830704fe221a06bc0a7018200142ab80530ac21cfc3a194c901ae420408a802b0046243206bc35306764e6a053c0050aae0ba40608053038e15a45448baf27220ebc05390db22ea21cc20884d71f4a16d48e189fc814f00141d782b90dfe4e445d78a890aae0ba40608053038e15a4010874112fe029c3a3894709ae213c06b8127063e4f842e983d9082248243858cba81af15a42ab874709ae256c4a3884f1606035c3918741075e014ca428921251a0a648f8824b25e20b0412e8285215211e448d86b10fd6255c7ca83d9061604c417a415d874a46020a8c3a5072104f628e8f7c82232a24840815102220cd2060c0050aae014c2b48561004206740d381a303520302094c5f912bd015e02b8f4a8183167403095650e321bfc067832b065e0e940ef86c90db60bf434386950d76040439386510e8e03041c789a7040e121c50580e903f2135a060c0cf0c561674ab292c506fa030495e825705560cb49fe8eeb060a110c13092bf02510306962837d255e04f406083050512022c9fe413d8252) (q (ReplayFast.packedGroup 6 0x28e2024c00f00a2003200fc00f16e20076007800d0c3e165430c85971bba16742fd801f003a028c6d986a8803b003c00680cf001e00340288ddd0b2a165c2ce85fb0826012c00e8d88803f003c00680511bba16542cb859d0bf60b8c2098755003e012c14692231c8238f42b780c2803f001c1f0895f038a15a4966401d801a001c911887d1aa1003e007800d000e0f844af858b099203da007c00d001e160c171400f81ae003600383e10b2a165c2cd801d001a0194026804f00e2003c4968dc9135e26ec70581f3082613fc4e7400f801a01e4006806300ce007429480db012615c44bc400d800e0f84024895f003e10e400e8e0f000e02240488dc90846007c1f0804912be10e4230801d0c4a18642cb85991aea14a40988159029a038c6dd800d1b1e22dc112854d001e02640a340918112001c1f0804912be06646e540898112000c3e84089800e0f84024895f003e10e4230801d1c1e001c8f3852920c2053436a8d891b3e13a43dd8e3680930074024804b8b2a165c04481170a821f42024c01f003a0ba49ed91e720c237240248e3d087253f4294855902b214e4171826d26f90126003846b0ae6307200fc00707c201240e2801d0b2e165400f80892746012c20993df225e024400185950b2e4e92048d39b14b9012e00e80c8809300742cb8595003e022408b85410a6629740918c990bba326a00fc01f003a26846e480ad14a9007e00e800707c216542cb85990bea007c230895f098e22dc0cc87b90bc62c1420680ff012a03046538c511c720f442a683fb01ce169c6e3401f803a007c0cc82e301fe080200fc01d2746307423882012a82024200ec111009215e4038804f00960cc44b5818b003e00742ca874b130e17744be40498222001c1f0895f0092047465e8470823b16542cb8955129e17744a640498092013c254800707c2257c0388e3d1ada11ac2ed894482230444171857f02220b8c2bd800707c2257c08882e30e92047c2cb85950d8a09142fa871f0ada038c4d08dc91c8238f40a1846b184a25242a38c23183e1b8c19f9260822304742bc8110823b047430f8619022215ec35280f6823b044430f85970b2a17d430c84cd064d045e2ca859715350446088857f000e0f844af9258822316342a580f709920ada06dc33100e2013c02585950b2e231446e88cd11a617740c540c3800e036c0618c1c820303ac21c86ea818303046f182211bc9030e0618e3c81ef214c071c5950b2e2e9407140ed87362892071c5950b2e32ca06bc6250dae040c15b40c982461c9a061c46d1aa1030610b82151be102ce4658c00815b15c47204095812a16cc6e340999b8606246c14097a28e1ce204ac145028636ea049c7891b8d024620980ae81130fc46554079803e018c089407180ce019435a4061896627f202dd081037d015e0b9809301223b92012c02503e1014e0398077275100ae01e898c801f428420640058de24c6c3864003800a096c001800f071e00ac0ce90990191002610c8008801f003c001802b213206745cb80050aba00ac001825b2a3e02cc3828a89175e06d415c81af033a42642b285510ace003c044928909c20a3c233833502b20b842068fe70b2e154c2e780570e2e0184a8c861b00a60d84588805b19510186001802b2132003c002819d04b62a2402b92890caa1cba02bc391031d00ae0158003000a1544ab2402b80564e44001402b801e218a001c0050aa2003c03080030b3a06a40d1819d0e2e1c1412d90cb27261b24080802b071e029c02b90fd244500ae002800f00c2000c0d490cb0d924d9a001c02b001e001412d8071036a025400281b50b1208a486586db0d921c1412d855d015a025c044951f036604bc8a685650aa2018438b800f09d6194c395819f04f60acc2e380790392030486888f501ee173c1dc82eb25523e6c47d8f252386241c061800280e3001412d800f01320e3c053807109a90266015800f17f20184329800f04fe1cba04ac38f014e25ea038c38f014e01c40b9402b8056003c18381b517f100ae002825b012a00142ae802b036a272a015c00f10c6018404a838f0826194c00285650aa21c5c007802b24560b8476380d7032602641b081d081af038c072842d01ae186a071c6ad0d5610c406bc66d081900a6ab980288193003c0c740c18192030406b95192005035e0c28f7a81933dec0c38f04818346647bd4099801e404c7a4800509d64204795922b202e207c4264095801e0f02049c9a902fa3cfa048c1771da100460088ff881173c040c48f6a80571b1c36986cd0dae4112010c29f1fe63f1c1518eb480233fdc75a8ff50c7a3d12007c17b00221a6c34980050aba00ac010819d011624f4007870504b60e441c7889102dd022e5d38021800a096c00280110aa200ac0458947004205ec34f89b701221d446ee81810aba1a6c351838f04f6434c22789d303a10246015808b002200142a88947136e03b2045c02b011600142b2855102f6004401090811b6603040df87510122003c34d86930e46024c1c783630d9e1b64822409385be104c049402b811600142b285510aba05ec008869b0d4600840718099005608d409792c7037e056c75d9519213209cc8a1957101ae43140b381c3133e2764657907917b100ae00880e3000a15440bd869b0d461a4c06481d300561c5c04a81110252) (ReplayFast.packedGroup 6 0x1ec0e080011d06466c0298eb501023fe420c829301ea3ca2040c07b00e601dc108803d1fee03840948f4500023a0c8cd80531d6a00944174053819a00c40a0808100a63fe2040c4190019014e023802509a2123492887850eda177c0994001825203847fb80011e523d14023821100e601ec9f180a91d6a009c06383ef21023fd4780841700fd000608c803d028207040948f4501c23fdc098800127c63ad4029808107ca14cc5294001826200f40a081291e8a03847fb8047042201ec012852b0abe05b47fc88f3083203540418c010f561e940004129825206747b54133882e3feca4b8ff4825306d40e0810f807a0cdc18340e19fee00f419b80e10346043c7a281ad060d043e0d18f6b026200f40a08461066e084408781290ae223cc9488ffa8253068c7b582bd039a3a0c3d5878102523fd40648ff90a3603ba094c047006e105c600410f83463dac0638eb501eb06dc18340e19fee027401e833708c23ca409b8f6b0262022c7a280811d6a02ae0de830681033ca41088025018e02044a98d7d22aa1e6c24688f322a6153412f8ff50d423a0a040cf29004a13ac27792cb1ff501260d38870807b084403b807300f63f7c3588231047202747b58081007a01247fc80d51f6a00d47e38045026223cc600813502763ca478080f522f5020e09889b480933f7c11c8081007a02747b582311f6a00d4039807b00ee1ac47e38045042200940648ff51312020c0b692cd08c211f4340950107ea19cc6018eb5018e02ac3bf8049079e13ac1f387d50f7a3fec3b48501026a3ca2055cffd1fee16fc1e885ef10be0f9a041cfdf046208e404080c913123fd401e809d1ed63ff4039807b00ee1ac47e38025091a020c26c846101563fdc1e891c1253902ae7ef8081019201cc012809d1ed64254041c48d046208e47fa803d1f6a00d4039807b00ee1ac47e380451ffa0844012918f0ce214b40558083243a3d1475a92510f0a20043b6929d026a050c7fb8f29116a3fea064c0250d424e1433880c8807b3ff40128427084610747fc8ff51fee1a849c283d3007902067ef809d1ed608c47da803500e601ec03b86b11f8e011411c8ffd1d06020407081bb036a06f47948f451d6a043c2138429084610747fc8ffb1fea3fdc27c8146821f0334108807300f600943af829307d21e047fc846127d2123426840e19ed604d418d8f28810302747b58e8304623ed4039807b00ee1ac47e381d704223fcc0408eb501c206e479440e1842201cc03d80770d6208e41188fb51f8e075c04e8f6b1d063fcc0408eb5019a3ff409a80e11ff64ee43cf9257021306cc7a240e180f601dc0128528810303347e3808127a61e143e092fa813b00942ce408b813a3daa012c0251e52022c8408f0081170094794856d021203847b5808b021e42d4078890481c300940d18f28810703340638e83243a3ad2012c083004a2ec47804025833a3d140bf813301e616047fc856d021a1e343c987810ef615f47fd8425276613ac2778ff702923fd423586f71d0603840d38933004a04a20a4d3a7238e3ad44998496828b4fcc7fa40839ed605242bc80831ff63fd42a8814481073dac098856d0af23fec21080831d6a031c04e93b71e89020e2bc8ffb1ed615b470181b3093e3d1404184731d0613ac2778c031fee2ff4216867921464f8c044928c82933dac0728f6b02623fe406a856d276d05162b8809d1e8a051c7fb841b09de11ca072c09d1e89020e0a18571026203340e687ad028a3fd43d587990062020c15e846101ca3ca40799155252a13ac7fb81478936471a072c0e5028607343d587810f5e06ec7f981b91d423ad460093d31f8e0c7c7ef8fe110ca3f947fe414588424b5204ec1af1e52027484c8f0126d23c04098879b0f1e0162098c1c1011605e47a29099013b06d404e412d884a106420f8ffb1fee3fd425284f9238d043e06380ef83723ad2072c42108363fd47fb83d32515032670180e508f60322012c0250b023fe2012c0770292055c0a78155026203847fd8f01084a24cc7ef8f2901de3ed4459810f1fda423c142802481df03bc19983092a2904a609980ef028e043410887930f2e1a9c2158807104a3ff47fa83eb0bd64592060c645018101061c0837b06ee284a006c08100820334018800d1801049e25b8341078d047e232811e824b0eb497840f78c6a0b5c3e6884501ed048e0018a54823f196c31a83690482003c16b91d90b4a0f1434483c9043a109c0a083e8823b076c447822f291d045e0018a2e822316442f38860800b1b9419d80048207111c02f40ff80a229bc37a8aa281ef16940f1876a80f3192403c40e78852134a071d1472235036e12d8a18800f001c0d540d7800e210a067c00710ad0326003956a8187001c3c140c1800e5262056c0072925029e00392f48133001c97f4095800e1262049c0070559024600392e68113001c95e4079800e427a038c0070c55019e12d8a5080cb1cd489886f914cd018e1fc86f30cb25302028c6f1113d013ea778a1a809b0d9c0cb404b8cd213b2024d043057500f625e86ac807705d493f401f86ce260200ec0a71139003e1b487de801b01043bc4007803a001c0f4800c800f001c00f801d001a187c30c878b0d49001e00e800f001a001c1f086250dae186436280490e624ab40f492c5091211c4081803d0076))))) (q (q (q (ReplayFast.packedGroup 6 0x1de95289f280eb413c44a404380860222039d06523623f4a01ec03d031901be01e810080db00f49e6406b807a033a034c03d01f9016e01e80c280b300f41474053807a1b9a024c03d08a9010e01e86ba805f00f4017403f80fa00f600188c28077196c4df4037896640fa01ad15d10d60f6a018c65d29d500b626f94fe801f196c31a82d7048245741b4800f10d60de2014c87313e5009e1738000804b08f407b40238cf6542200ac65b0736047c876401186aa0432005c04522f900060058f6b01ca008c75a80151ff2037c0058f6b00223a0c0668031004e454c0008ffb006e3ca409a8043004a03cc12f8461093a3fdc20d92950f3e447c0de849f076a53147fe806904323ed40168fc6802b0044013915300023fec01b8f2900463ad40058f6b006a3d142a2810509d613bc9d38ff6802300047fd800b1ed600447fc8575005100460118eb5002a13ac0008ffb006e3ca42778ff7274e3fd401387bd004a127405d8461002100a60128029002b00543d1882500023fec0058f6b006e3ca409a80351e8a04147fc80c91fea10842b88518804f1e6c00ac00b1ed600dc79480231d6a009c08440018076002c7b588f30016008c75a8001002a05641838023037a3ad201dc0371e52008c75a800100763fe400a815302b23c049b48f0100163dac3cd878f007a02347a2403d80463ad400581b1060d00ee0058f6b01aa00dc79480231d6a00940d98f45000600a48aa4037804603ba01ac00b0115008e0058f6b00460392014c4eb02d1008e012800b1ed600ec01b8f290006008c09a80c7075e009c163879b091a1e9c2b5852b02c9008e001815b0162002c01b8f2901e63dac09a803b072e00d40148085018e13ac2b3895322aa35f43d4879b0f4e058c01f80fb088e19ac275800b1ed60094024803d02a6008c29440499032207483487e9278e2e3a01fc115006900f67fd82e10aea534a01dc03502b602c4005805a806b00d47948037805206ec0058ff3060e0a8c18f8fc6806b3c040058f6b006a1e6c3c7808c806b002c0138f6a8053002c7b5863b0f0a1e7401480271e5100b6447825d050a46d474140298052002c016831f060d00b61928029816200341d582be804f04d492b400b834e06a475a8ff300163f1c15f82a3001b000c4f9400b801600340168ffa8017009c14c800b03463ca40ce8f4501e6069c75a80291ff604e42778ff7085a3fe4499940a805301d40129196804f069c75a819d1e8a00040068ffb0052083c2de802d087210d42178026805b002c2758025257100a60068ffb001613ac0d18f29033a3d1407981a71d6a010c012802d03aa07647da8035041654c47fb92b9010a10e421a8ff91fea146c1e8913a804f3fdc7fc8ff507a20ffa006c19d1e8a068c79480f30272093400584eb03463ca42778ff7027206747a281a71d6a00040128787004e377407981a9001a1a1c08d879b0f4e15ac295800302c9009e75a848d093649444998ff8801b00b4105840e801706747a281a71d6a02140d18f2901e606a47f9800b1ff600fc3cf8787001a3fe4499851b27a64e0c05b8ff71f8e0a642468027006e00a40ce8f4503463ca4079800b1ff600fc3cf8787034e3ad40068ff9126606a47f9808527060a640138567109a02dc25986ad04b6120c0018a9e806f10c42018ffd0f9e4ee47da4027833a3d140d18f2901e6002c7fd803f0f3600940068ff9109a069c75a879f0f0e021449980b7095a123428d8ff70f7a05246ee8ff51ff6102c008c3cf00d900360ce8f45001600347fd400b83463ca40ce8f4501e606a47f981a71d6a070400080250a1e055c011800b095603a403e88fd1f8e0afc151890f1212193c09085770f1a203c22c825b0f42211c19b82ef1276000c48087c50fb60d2402c84a10619002e0ab8001004a002c2d484f920fd002e0d38ff91266068c794819d1d6a00947fb80110092106400583131e01008e21c8435085e0042006c1a31e5203cc01f879b0f1e00940518fe31e010006012807300ee074c08780011e8a066c045400180a6008c006800100e601ec012803b08fa009c2b88ffb0936425427c83f50821009e011800d007611ec7fa80370262009c75a80c71d4200f40a08001042200940b48c0109d610848aa8ffb0a023ca201dc0271d6a0004012803b1ff200942ba8ffb09f24b2a01dc169026213ac063915501e9009e01e81410382008c0068001066e084403980251c064a3432a80271ff201ac01d8c03094e035c1e0406b81aa009423c81311fea15cc01b841f016500ee05f8001007a0cdc03d8e030112024433c89990821009e0438477027a02640374023807a0cdc011809d0155008e0298eb51d423a0c0068461000200f4108807700e600940a0803b057a0fa424684b11ff201ac32383f521763fd421184211ffa161c7fd400d800200f4039807b004a02047508eb5013a003424d84d0801b3dac063814102b6084403b807300f63fe4041800d0152009c011848d24a21e143b6803302263c02006cf6b1d0629f400640279ed602bc0548027081613ac07080f58a163ca2070c0c701e6287c3cf83bf06663fb41428fb48107107c0a2408180ee01cc012808103a63daa040c001004a12747fc93e31d0608440dc8f29025a0a4a000c00100a702747b5400182523d140708ff7007a0cdc108807700e6) (ReplayFast.packedGroup 6 0xec1ce89f3008a01544528829239e1acc416405580be015410f822504ce09941e6824308de02843bb89b480bf109c06483cd06861f843f287e70f6e447c1a8953904ca08fc0f640458b8a4a94468403b878a0f2411281410fc626d200ac0670176037c02294bb114e228c3e6884520d201d401d88e3002a289a01dc06702d218d416b86f9007612d4a5d88a70f9a21144519069013212cc02f84ab016e194438b844d0c6a0d944ba809b04d6548411d89f30cfe01c205bc06702d218d416b86f9007612d4a5d88a70f9a211445190690132194434087331401026650b88b9002901d6022825d0d021ccc05b8067008a05a431a82d70df200ec25a84b300820974340873300ea02fc14a90cf045217dca8990b701321d4c2b989c88133084c51d407580ce01140b4863505ae1be401d84b30082292a02fc8bb002a2862022c0df00ce00d4020865b0ada017c4f9807521aa01142a58a76808b196c1ce86f9294e229c3e982a701961f3413488a51052109c39e8219008a0b5c26e809906f603a41e5913f1af103a66008143026a447204cc4dd0df2529c4528829073a54944198c0080bf02642b686f9006a010431a82d70a96418c913836502b629dc306803b0f8e18d402f861308c6112c22393cf2a72208204cc0e9114e228c3e687d310ba2114834809901be010416b865b13e60e7415480151449026606f80350bb201049528a2501320052074c6f90082196c07690d681bf196c3fb904f01b7438c060c067017701045354067818200d42ec8067114e228c45587cd108a41a43b280bb081222ec00a80da8177037c03388ab0eca228c83488a7108a1f3446880150175037e03388a7108a22ac3b288a320d221743e680410b8a005407740678182019c1cd80de80cf030401a85d90082292c20480668183010431a825b0aba289453b83690482111c98b40358c6a0b5c260886b209e03040748035008203be12d8a2481d346b452840c1818218d416b84c110d6413c01a80df01d252ec52040e98cb6031403240df8aca036a060c63505ae1304435904f23f227ca05dc25b17b901d642280ba808301d4020836501d1010602085e70de2097432d80c113e6009ca53823d01d2229c07b8a56818317644b380410bc21764378863505ae196c86981e30182037c86b88a70f9a211413382410549030602085d921a6178412e82550742489c952815b04b6514c08e80c114e6040c52340e98082179c072c5ab14ad03869528a9681bf4a94332404184ba010412e86810e661d3c01385e10bb218d432d92a5052e2a5a03ac63505ae130403a886a81af1d2453040cf8cb24b92064c0d51269030e372839b0676167a060c5d90bc24a9453340bb914e27cc02894a6816f1d5401340b393b60cec4f640998b8a2342007c00f004601ec04c8003140a297412d8a510166048c31689e110fe27cc060843f244e15540ad8a3f267e4d1a059ca5120ae2204827881105f20e8c299952309e251fc042834b147d026604e800f21d6008e0018a5a801f003c1c686050046003c1c6932f0d9251fc00183a713e629849b78a5c8047003c1c685ab0165003e00785570046048a007c09d0006196c00789e114ba281431980990de221fc19d86e513e601cc97240b38006295a011c023016314cc03d40278d020b5c01340af813a118400740ad85aa038a055ca07067629da04ec00314c101a6470816880cf446c8848a9480631b8c2f3862f0de2229c452916d108a20d4305928f0b46539c26093310256137421081e5021500960f180808047003c042800314ba2984502802302461d2487091bd14ae16bc4f0838d143651cc014402394ba00944f986ff140a51cc50d82d52902278431a85af14ae019c0189419280628fc2ec802314b1019e437883520ae019a012ca5d140a1b9419d87170cfa0094053824b147e12cc03482cb075a049416093d114b101a603980690c0101ce2ec85e12a7d01a6437883520ae013e2b38a50804b19f452e8a050dca0cec32889e10c6a0b5c0128a1b075202b412a806906c610fc228844d02b601ec51f803110de21b441a90f7287a14bc52c86b92701009652e8a0513c216bc52b86ed0fba0b5c31a81e706761a0432883470c060e3c0f185690ace11a486992fd0b6e01ca007c091010a00948de865101560b5c0078003013a013c5b240ab810a009405588550119009604280250157013c054c0031409013e04880a90006446c451906906761b942cf85e10bb22964952804f13e621a450d40a98736028e0018a1a804b00940518091000602765028651067602741b2837b0e621b24054858f14ad02a61cb839d23a645ac555409d8dca0cec378865b01c60e7404e89bd25ca179c52b40a385ae0b5400189e1013b0e3417240258a0e009404cc2d70119009601288a7112a0242045d4bb14a100962d5865b0a0e0d940468025108a03dc11d808b0123000c52e408b8c6a196ca01800314b24fdc4f940258cb60094045408d80062782012c3650049022e1ce865b114e435c12d93c2806b196c01a40898dc61bc41cd836705e20cec026801f214e041c687808102861fdc44081e5078a54ac06985e905b902160018a2c810704bca1a40638c621b84a6e83fb10b2216c031876110de18541de940281030bc41cd83672aba0c3a03ec56d0e3e1c9a03dc00314a5)) (q (ReplayFast.packedGroup 6 0x2ae4012833b076600aa00bc00b0b56005456f85a1002e0092005c3650de21d34001800b0152041c52d89f300e6030a005c0030e4600543a6800b144629144f5400b80061c8c1b28557001602bc0548a170676009c02089f3073a02b2012c01515720cec3729261002a179c01f8adf05320e74012400b80061c8c00a86f10e2229142a5825b13b602cc01d89e513c61b9445284dd106a4984005943d0bb22b7c4f491070baa434a01fc5d90bc200fa012d11b114a20d4378833b0dca54ac07185d905aa434c0128b0e802f446c4558765114a20d4453885d22da1bc4371862f0bce4c0c5de91fb024e54ac2d182cb05b610942e883210916510456140158aa2011400a856d002e1d3452d4045802a1d34023804b244e056c001804528962a4a025c00d10fe02a2023c0150e9a011c0018a0f10fe27ca023c5bd002a09743a680470bb2012c001938c8097489c0ad83a10e9a434c001854b04b604745348a490e3629d2023d22702b6011637880030152152c12d952b14ea2744534403faa8a2c3a00ac003002900e63ab874e806f0db43708715110a21d48c8402b8bce1002010c2bf004227ca008c011010613ec129825705fa1d72009ca31147a28ac0818a3880230eac02a400b90120682004c00300163c2c00480f91e59002e5d880091e5a3e14009802b1e9600442b6800b276d00ae84c81b512f5004e5d38012802300448138f850ae2048a009cf8502f23d2a008cf8502a600e40088f85001615b40048f2d26a24edc7a540118246054c7c2857301724092005c0d5204a034c06680c700163fb47448eb90976004a005ce1d01a603340638fed1d123ae49f18c0308ee11f4049400983463e14004800b0ae2409a005c1b9035e3d2c7c280571d720044810922b1e1600cc09d804b063640741dd8fed00de409420c851b0f0a501418f902900163f32008c14d001215b4008842f0a410026004902126b600aa004c009200600ac0d78f4b24563c2c7c2813b029a015c02284a3039a46243d587af0f0220c49489029204a10f4119851b007e0f0c75c80dd1fd90026015922b1e163e1409d80330022015c02281cd0f624efc8148009006d00ae7c28045204e050c0dd81af037240747a58eb907120a8c7e6831f0a390046025814b21023c2c27e90270a16408420d80471f0a050c2758057008a06bc0dd8f4b203a134c07883bb23523fb40158053203e40a4008807f0bd6080a02bc0c703723ae2025c1bb12f5011684081af00ad004e90e825d010e036470e827d04e60a0c7dd8095180610ec14c82df056240a43ca80131f9a407c81081d7210a4a0c949403982f242347a54037863e3f32015c235086603ac01c4029805200ac51f865d00e218cc01b8aa5154200ec45388450d0a54bc4f985d90bc2038201bc03700be281201bca61005700a423082b70052297c29f854914a900a651f8029005629742ab812301ca0584528855b016100ae52e8029147e298432e85ab0076229c9ac8a56805328fc03884610d02011436186ed0e4600a4267804b02461a0401583611bba16742ff87450cea4e2c01b402994ba019c2a480450e461bb41b28a3f14ae198c436800f20d2286c31b802880cf011451f80710097297453086ed002a00ec02588a7143621141c6866315bd012e1cd8bbd14ad011651f865d00e211843408027099e048c52e80450a66158403d4045808a1a043aa8729237a194c54889f10dde0b5c1f08074808b1a04399801500761d5445393590115009e1b28a3f00e2009c022855715450116220865d0c66005401d89ed114e194c522881710362114512952f22321a1498b82db0bb2092403b938b08ea027c3ba8781016a124a013c365147e110432e80710c66019c013803b0096229c45289f310ba21143ed91190d0a0b6416d85d90bc217b40228099254a283204cc6f10dca0cec178804d0fe601fc188408b8e5246f43298ade804f110432e863301ae1ca48de8653004e27c456f84bf0051009e38a8027048204444398a9080cf28fc038808b01ae1ca432980991452019c4ee409981ae1ca43298617237a110404c9527004e21b487b809b152215242a7910514e24d24532409b8b5e481450a40998e52194c30b920513e1022e32e8633002a00ec45388452a5e446434289f3059617642f0808b13ba122c4f4408b948a551203ac46110f64fec7fc405f80be4a9a038c4af147d019e439802680bf224c827803a80b329348608a9680830eac34087330aca02fc02094e10596017c1678a1b0736016405385550ea6389a02fc44d00b3091c01d88a7108a196ca7480848083157c2b2801513ca2774020844d13be14cc1234041873600542b2867f0076228c834855502d214cc29a89df13de194438b80710476164c4ed403b80760be432d91f92a6a1cd44f983972ac219da01dc65b011600ec1cd873a807700544ee8041072e0e744f9824b0076015633c820d09f6020c1648407017a0162020d11b144900eea9a8035a262199200ac015114600d200ac0c1002a52ea01ac65b01b5005600a8761239e1acc1c187c90f664634953803501821be42ec80410c6a0b5c32d88a7114a22ac42e884510521d9486a803b073a27cc022805500be44fc1e6405f85ae18d40208035002a0e0c06086f90f921d84953918d0f6622ac3b2865b114e211486a85d910ba) (ReplayFast.packedGroup 5 0x2201ac681006900de1c1838513c2023c1c28016804b00fc2b0802c802f009450d8a5d002e1bc41cd9279006e0bc45024017802e048c027c55714c1005e00b856100f9005e2b68a1b06da005c023404d8aae158402040098022079c004404b8de2226445291cd2321011e01c80088017002c02c404580160dfa020c00b0e4d00fe005805c807b002c15b403b8016237a01cc00b0ea100d600580388063002c550402d801629e2015c00b13dd009e0058a6c804b002c52f401f8016238a00ec00b1549005e0058390802b034ca2d842708520f7a008c00b0729003e49c800b8006281452e801100161584007400b814600441a3801f04ba0ceca368015002e15a41b7800300160e3c4f9856705d200740349000803b0dd49cb40178e8e005a00ac01f04ba0d1c0088003002a005c3a38a5a802b009419d801f003a00442b4836f04820bc437282d70c6a16bc8c5801503c632c4376868100160ba432590d320be08e411b92b11fb601847ec40258ace004200fc00b02460d9c19d82f10022000c372808d003e009437a851120ae220c44090690fb220449e3831113e655642b080f9223a29d2012c0110006013a00fc0110ad20d9c37282f10676000c008947313e6159c528905711061f6418888811022144437a8985004a114400f84dd00f500960148084803f03e427940118006027400f825b004a00444f9838b14350096001800b024602743788025003e009c452883520aa145ca9587db114e2174451825b005619842e285e514360d9c02681cb013100ae19d86f10dca29cc4688bdd0cca0bc41b3804d010221dc18881cb043e00b2013c25b0de2529c4f98011006a483200fc00314a2002c0018123013a1bc4012851120ae007c440904f1022529ca91920d226227cc1cb80271486286452384dd069d009e001800b0246027437890571102413ca5389f3004a031453986650a66084c51b4025807a0074001809d0aba20ac00f855f0de227dc82a8881209e548c5e640158de6005200ec1230017155c0054017871e0074004400b813a005c005856d004a000c5028a1b14ae297445e88c1011200c401d4025802e14ac00740178a9601ea005c00b237900562f080ce8017002c00180d680170244054874d001600542d5801721e6000c5118a8b11b223540444015802a005c3a68ae2802f002c2d58015002e009456f85e701862af2012c0170736002c2d58653004e092c90080250bb217849528cb0804f002c00b85ab0de2009c2f380a906ce041c5994027802e009606180a8802f002c00b90f30145005e001800b0b56005456f936f05ca005c00585ab002a2b7c371865b0de2))) (q (q (ReplayFast.packedGroup 4 0x17402c800b1922009c5378a6314820e7429a86e500dd002e5308735114e228c42e90f70ec2002c13787210c0e4d1c5218a73073a1a5a00ac65701fe298439a88a30ec20344018839d05aa0cec04b4007801e07ec127852302ce056c863836500060e8c12d946901524d8c1068007002a006432b805f003600840328aa3003a293c0318a988043229c451885d0ec20344005401b9922009c4e18a6e802700a40094019836647ca00ac055056600a403580138026045a003c167219e19fc0248281000d003e17c824f03c2000c1d1852304b651a4863825d035e06cc1f1832b0d861c0c5d7800f006a018401092e32a324e2c00c400f975e426419b81b3035e06740b383650006093c38e805700ce016c006856b0822003ca8c8919002a464c029803c802b15ac2bf806d0079003e2b5856d121603fc010801b14c215fc2bd8033027e2964528800f073a26ac3ad8015012d01ce127852302ce01ac01e4071a0c60032037c33b006e1bc43fc80970cce27d406981f7000a13740734069a0ae20d402540138d02004a011c07900450116340804480b7016c0114067a9be008a030c6812361017e339802280bb19c401140598cda008a02bc6490045015616f802280a7132401140418aae010200dc29d0035012e01b804a807f000c00b40098006) (ReplayFast.packedGroup 3 0x2e00183a3049e431c003946904b60d94291815b000a27cc033805f03b201ca002c00301fe02a40028a610cd20064303800b04de1aba005c6690e6a22ac3b288a5106a00ec018801f073a415c372833b045a20340939055002a130a003c00304b603fc127852302b6431c1b294690152003c0fd8007001a002c002801b0cbe298439a8019114610fc3b090cd01a20114018401b804610fc53080198cd21cd445288a3115620d487b8765268e00b453b88c7119202ac1ce806904de08b4406812720aa025c00ac51328b90016648802714de298c1ce85350dca0cec1168669098600140fb80d301cd002e07f8657002a)) (q (ReplayFast.packedGroup 2 0x1984333855528c63152005c009009a00440278037008d00260008016800f096c00b4005807e0024000d4690082000c1d1824f218e001c13d946904b60d94291815b02ce0a14143800513e6433c872800b006a004c000800d0c42003c017819d014a12241f6936c801f06cc9eb400d849e1c7416081d90085) (q (ReplayFast.packedGroup 1 0x21fc01840058002155c01240018002002c399803900090006003801700022782003c037000e005c00582f900a218fc52e86e1009649f414b883513e6) (ReplayFast.packedGroup 0 0x3002e0004002801d001200ac502801100e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30364 : (runProg 6 (evenMask 217) (s30364,get4 s30364 0) p30364).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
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
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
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
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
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
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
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
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h32 h42 h46 h64 h78 h79 h90 h91 h96 h106 h111 h124
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30364 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3620,Z7692,(R u1 Z4 1)⟩,⟨(R Z941 u27 27),(R (R Z4785 u78 78) u90 90),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1789,(R Z5578 u124 124),Z1789,Z1789⟩,⟨(R u53 Z2721 53),(R Z6490 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3858,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1117,(R Z4885 u78 78),Z1117,Z1117⟩,⟨(R Z1971 u110 110),(R Z5750 u124 124),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2859,Z6827,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z428 65),(R Z4192 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1280 121),Z5186,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2224,Z5827,Z2224,Z2224⟩,⟨(R u121 Z3039 121),(R Z7117 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u46 Z661 46),(R (R Z4572 u42 42) u106 106),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u32 Z1514 32),(R (R (R Z5374 u42 42) u90 90) u106 106),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u111 Z2489 111),Z6138,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3382,Z7448,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3690,(R Z7753 u64 64),(R u65 Z26 65)⟩,⟨(R u4 Z987 4),(R Z4821 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1833 4),(R (R Z5667 u42 42) u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2744 117),Z6578,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z250,Z3881,Z250,Z250⟩,⟨Z1143,(R (R Z4901 u78 78) u124 124),Z1143,Z1143⟩,⟨Z2013,(R (R Z5766 u42 42) u106 106),Z2013,Z2013⟩,⟨Z2904,(R Z6916 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R Z4270 u90 90),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨(R u91 Z1376 91),Z5260,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R Z2290 u106 106),(R Z5847 u124 124),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3180 u64 64),Z7195,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u79 Z737 79),Z4614,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u91 Z1590 91),(R Z5395 u90 90),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2581,Z6234,Z2581,Z2581⟩,⟨Z3428,(R Z7478 u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3741,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1032 53),(R Z4850 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1874 53),Z5693,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2763 53),Z6682,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z330,(R (R (R Z4011 u42 42) u78 78) u106 106),Z330,Z330⟩,⟨Z1177,(R Z5081 u90 90),Z1177,Z1177⟩,⟨Z2062,(R (R (R Z5783 u42 42) u106 106) u124 124),Z2062,Z2062⟩,⟨(R u57 Z2929 57),Z7042,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4410 u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1413 32),Z5281,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u46 Z2363 46),Z5974,(R u46 Z2363 46),(R u46 Z2363 46)⟩,⟨(R u111 Z3245 111),Z7310,(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩,⟨⟨Z758,(R Z4684 u124 124),Z758,Z758⟩,⟨(R u32 Z1620 32),(R Z5417 u90 90),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2634,Z6318,Z2634,Z2634⟩,⟨Z3501,Z7567,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3801,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1088,(R (R (R Z4867 u42 42) u78 78) u106 106),Z1088,Z1088⟩,⟨Z1924,Z5718,Z1924,Z1924⟩,⟨(R u53 Z2817 53),(R Z6778 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4042 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1218,(R (R Z5152 u42 42) u106 106),Z1218,Z1218⟩,⟨(R u121 Z2123 121),Z5801,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2947 57),Z7077,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z619,Z4549,Z619,Z619⟩,⟨Z1498,(R Z5311 u124 124),Z1498,Z1498⟩,⟨(R u111 (R u79 Z2443 79) 111),Z6058,(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,⟨Z3331,Z7425,Z3331,Z3331⟩⟩,⟨⟨Z859,(R (R (R Z4758 u42 42) u78 78) u106 106),Z859,Z859⟩,⟨Z1712,(R (R (R Z5548 u42 42) u106 106) u124 124),Z1712,Z1712⟩,⟨Z2671,(R Z6398 u64 64),Z2671,Z2671⟩,⟨Z3582,Z7643,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3641,(R Z7704 u64 64),(R u1 Z12 1)⟩,⟨(R u91 Z954 91),(R (R Z4792 u78 78) u90 90),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1808,Z5586,Z1808,Z1808⟩,⟨(R u53 Z2725 53),Z6506,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3862,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1121,(R Z4889 u78 78),Z1121,Z1121⟩,⟨(R Z1975 u110 110),(R (R Z5754 u42 42) u106 106),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z2883 u64 64),(R Z6847 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z440,Z4220,Z440,Z440⟩,⟨Z1302,(R Z5197 u90 90),Z1302,Z1302⟩,⟨(R u111 Z2232 111),(R Z5835 u124 124),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R Z3073 u64 64),Z7135,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u46 Z665 46),(R (R Z4582 u42 42) u106 106),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1518,(R (R (R Z5378 u42 42) u90 90) u106 106),Z1518,Z1518⟩,⟨Z2499,Z6162,Z2499,Z2499⟩,⟨Z3388,Z7455,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3719,(R Z7768 u64 64),(R u65 Z31 65)⟩,⟨(R u68 Z1002 68),(R Z4825 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1838 4),(R (R Z5671 u42 42) u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2751 117),Z6602,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z276 u78 78),Z3885,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1154,Z5062,Z1154,Z1154⟩,⟨Z2026,(R (R Z5770 u42 42) u106 106),Z2026,Z2026⟩,⟨Z2908,Z6940,Z2908,Z2908⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R Z4282 u90 90),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R u91 Z1387 91),Z5266,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2294 u106 106) u124 124),Z5856,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R Z3205 u110 110),(R Z7237 u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u111 (R u79 Z741 79) 111),Z4650,(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨Z1594,(R Z5399 u90 90),Z1594,Z1594⟩,⟨Z2599,Z6262,Z2599,Z2599⟩,⟨Z3445,Z7495,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3762,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1043 53),(R Z4855 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1887 53),Z5701,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2783 117),Z6733,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4019 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1181,(R (R Z5128 u42 42) u106 106),Z1181,Z1181⟩,⟨Z2070,(R (R (R Z5787 u42 42) u106 106) u124 124),Z2070,Z2070⟩,⟨(R u121 Z2934 121),Z7057,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4475 u42 42) u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1450,Z5285,Z1450,Z1450⟩,⟨(R u111 Z2430 111),Z5998,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3293,(R Z7352 u64 64),Z3293,Z3293⟩⟩,⟨⟨(R u32 Z777 32),(R Z4698 u124 124),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5528,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2647,Z6342,Z2647,Z2647⟩,⟨Z3528,Z7583,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3823,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1099,(R Z4872 u78 78),Z1099,Z1099⟩,⟨(R u46 Z1933 46),Z5725,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u53 Z2821 53),Z6784,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4126 u90 90),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1232 u96 96),Z5157,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2131 u106 106),Z5807,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2953 57),Z7084,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u79 Z638 79),(R (R Z4555 u42 42) u106 106),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u32 Z1502 32),(R Z5352 u90 90),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u111 (R u79 Z2447 79) 111),Z6078,(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩,⟨Z3351,Z7432,Z3351,Z3351⟩⟩,⟨⟨Z885,(R Z4763 u78 78),Z885,Z885⟩,⟨(R Z1736 u42 42),(R Z5556 u124 124),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2680,Z6414,Z2680,Z2680⟩,⟨Z3589,Z7647,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3647,Z7718,(R u1 Z17 1)⟩,⟨Z970,(R (R (R Z4796 u78 78) u90 90) u124 124),Z970,Z970⟩,⟨Z1816,Z5659,Z1816,Z1816⟩,⟨(R u53 Z2732 53),(R Z6530 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3868,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1125,(R Z4893 u78 78),Z1125,Z1125⟩,⟨(R Z1998 u47 47),(R (R (R Z5758 u42 42) u106 106) u124 124),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2893,(R Z6883 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4230,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1311,Z5228,Z1311,Z1311⟩,⟨Z2248,Z5839,Z2248,Z2248⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7162 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u46 Z670 46),Z4589,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R Z5382 u90 90),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6178,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3415,Z7462,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3727,(R Z7807 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1010 68),(R Z4841 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1854 68),Z5680,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2755 53),(R Z6626 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z281,(R (R Z3986 u78 78) u90 90),Z281,Z281⟩,⟨Z1161,Z5066,Z1161,Z1161⟩,⟨Z2035,(R (R Z5774 u42 42) u106 106),Z2035,Z2035⟩,⟨(R u57 Z2914 57),Z6972,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z546,(R Z4298 u90 90),Z546,Z546⟩,⟨(R u91 Z1391 91),(R (R Z5270 u42 42) u106 106),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2346 u110 110),(R Z5867 u124 124),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R Z3209 u110 110),(R Z7292 u64 64),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u79 Z745 79),Z4666,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u32 Z1607 32),(R Z5404 u90 90),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2604,Z6286,Z2604,Z2604⟩,⟨Z3472,Z7503,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3778,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1059 117),(R (R (R Z4859 u42 42) u78 78) u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1905 117),(R (R Z5710 u42 42) u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2787 117),Z6739,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4031 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u32 Z1187 32),(R (R Z5138 u42 42) u106 106),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2078,Z5792,Z2078,Z2078⟩,⟨(R u121 Z2939 121),(R Z7067 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4500,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1472,Z5290,Z1472,Z1472⟩,⟨(R u111 (R u79 Z2434 79) 111),Z6022,(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩,⟨(R (R Z3313 u96 96) u124 124),Z7401,(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨(R u79 Z793 79),(R Z4712 u124 124),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u1 Z1663 1),Z5540,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2660,Z6362,Z2660,Z2660⟩,⟨Z3536,(R Z7632 u64 64),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3829,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1103,(R Z4877 u78 78),Z1103,Z1103⟩,⟨(R u46 Z1942 46),Z5732,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u117 Z2835 117),(R Z6792 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4162,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),Z5165,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2210 u47 47),Z5816,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z3000 57),Z7095,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4559 u42 42) u106 106),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1506,(R Z5358 u90 90),Z1506,Z1506⟩,⟨(R u46 Z2467 46),Z6102,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3357,Z7436,Z3357,Z3357⟩⟩,⟨⟨(R Z911 u90 90),(R Z4767 u78 78),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1761,Z5564,Z1761,Z1761⟩,⟨Z2693,Z6450,Z2693,Z2693⟩,⟨Z3595,Z7655,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3682,(R Z7732 u64 64),(R u65 Z22 65)⟩,⟨(R u4 Z980 4),(R Z4815 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1825 4),(R (R Z5663 u42 42) u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2738 117),Z6562,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z225,Z3876,Z225,Z225⟩,⟨Z1129,(R Z4897 u78 78),Z1129,Z1129⟩,⟨Z2007,(R (R Z5762 u42 42) u106 106),Z2007,Z2007⟩,⟨Z2899,Z6902,Z2899,Z2899⟩⟩,⟨⟨Z493,Z4246,Z493,Z493⟩,⟨(R u91 Z1372 91),Z5250,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2264 u42 42),Z5843,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7190,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 Z733 79),Z4594,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u32 Z1555 32),(R Z5388 u90 90),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6206,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3422,Z7472,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3735,(R Z7832 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1016 68),(R Z4845 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1862 68),Z5687,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2759 53),(R Z6650 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4003 u78 78),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1167,(R Z5074 u90 90),Z1167,Z1167⟩,⟨Z2056,(R (R Z5778 u42 42) u106 106),Z2056,Z2056⟩,⟨(R u57 Z2921 57),(R Z7000 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4382 u42 42) u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1406 32),(R (R Z5275 u42 42) u106 106),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u46 Z2356 46),Z5958,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7299,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u111 (R u79 Z749 79) 111),Z4674,(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨(R u32 Z1612 32),(R (R Z5409 u90 90) u124 124),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2609,Z6302,Z2609,Z2609⟩,⟨Z3493,Z7526,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3786,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1067 117),(R (R (R Z4863 u42 42) u78 78) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1913 117),(R (R (R Z5714 u42 42) u106 106) u124 124),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2807 53),Z6764,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4035 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u32 Z1200 32),(R (R Z5148 u42 42) u106 106),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2082,Z5796,Z2082,Z2082⟩,⟨(R u121 Z2943 121),Z7072,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4512,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1479,Z5297,Z1479,Z1479⟩,⟨(R u111 Z2438 111),Z6042,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3317,Z7409,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z840 65),(R Z4726 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1698 65),(R (R Z5544 u42 42) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2666,Z6378,Z2666,Z2666⟩,⟨Z3564,Z7637,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3837,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1110,(R Z4881 u78 78),Z1110,Z1110⟩,⟨Z1957,Z5737,Z1957,Z1957⟩,⟨(R u117 Z2845 117),Z6818,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4175,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5174,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u111 Z2220 111),Z5822,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u57 Z3011 57),Z7109,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u46 Z656 46),(R (R Z4564 u42 42) u106 106),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1510,(R Z5366 u90 90),Z1510,Z1510⟩,⟨(R u111 Z2485 111),Z6118,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3375,Z7442,Z3375,Z3375⟩⟩,⟨⟨(R Z916 u90 90),(R Z4779 u78 78),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨Z1765,Z5570,Z1765,Z1765⟩,⟨Z2715,Z6462,Z2715,Z2715⟩,⟨Z3615,(R Z7677 u64 64),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3632,(R Z7696 u64 64),(R u1 Z5 1)⟩,⟨(R Z942 u27 27),(R (R Z4787 u78 78) u90 90),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1799,(R Z5581 u124 124),Z1799,Z1799⟩,⟨(R u53 Z2722 53),(R Z6492 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3859,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1118,(R (R Z4886 u78 78) u124 124),Z1118,Z1118⟩,⟨(R Z1972 u110 110),(R Z5751 u124 124),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2878,(R Z6828 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z430 65),Z4206,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1290,Z5189,Z1290,Z1290⟩,⟨Z2225,(R Z5829 u124 124),Z2225,Z2225⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7119,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u46 Z662 46),(R (R Z4574 u42 42) u106 106),(R u46 Z662 46),(R u46 Z662 46)⟩,⟨(R u32 Z1515 32),(R (R (R Z5375 u42 42) u90 90) u106 106),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u111 Z2490 111),Z6142,(R u111 Z2490 111),(R u111 Z2490 111)⟩,⟨Z3384,Z7451,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3691,Z7754,(R u65 Z28 65)⟩,⟨(R u4 Z989 4),(R Z4822 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1834 4),(R (R Z5668 u42 42) u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2745 117),Z6594,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z254,Z3882,Z254,Z254⟩,⟨Z1146,(R (R Z4902 u78 78) u124 124),Z1146,Z1146⟩,⟨(R u111 Z2014 111),(R (R Z5767 u42 42) u106 106),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨Z2905,Z6934,Z2905,Z2905⟩⟩,⟨⟨(R u91 Z522 91),(R (R (R Z4273 u42 42) u90 90) u106 106),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u91 Z1377 91),Z5261,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z5851 u124 124),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3197,Z7197,Z3197,Z3197⟩⟩,⟨⟨(R u111 (R u79 Z738 79) 111),Z4625,(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨(R u91 (R u79 Z1591 79) 91),(R Z5396 u90 90),(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨Z2582,Z6246,Z2582,Z2582⟩,⟨Z3430,Z7481,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3746,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1033 53),(R Z4851 u78 78),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u53 Z1879 53),(R Z5695 u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2780 117),(R Z6686 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z334,(R (R (R Z4012 u42 42) u78 78) u106 106),Z334,Z334⟩,⟨Z1178,(R Z5083 u90 90),Z1178,Z1178⟩,⟨Z2065,(R (R Z5784 u42 42) u106 106),Z2065,Z2065⟩,⟨(R u121 Z2930 121),Z7048,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4414,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1418 u27 27),(R Z5282 u124 124),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u46 Z2364 46),Z5978,(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨(R u111 Z3247 111),Z7333,(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨(R u32 Z772 32),Z4686,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u32 Z1623 32),Z5521,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2635,Z6322,Z2635,Z2635⟩,⟨Z3503,Z7568,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3803,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1093,(R Z4868 u78 78),Z1093,Z1093⟩,⟨(R u46 Z1926 46),Z5719,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u53 Z2818 53),Z6781,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4043 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1221,(R (R Z5153 u42 42) u106 106),Z1221,Z1221⟩,⟨(R u121 Z2125 121),Z5802,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2948 57),Z7080,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z620 u15 15),Z4551,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1499,Z5312,Z1499,Z1499⟩,⟨(R u111 Z2444 111),Z6062,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3337,Z7427,Z3337,Z3337⟩⟩,⟨⟨Z864,(R Z4759 u78 78),Z864,Z864⟩,⟨Z1724,(R (R Z5549 u42 42) u106 106),Z1724,Z1724⟩,⟨Z2674,Z6402,Z2674,Z2674⟩,⟨Z3583,Z7644,Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3642,Z7706,(R u1 Z14 1)⟩,⟨(R u91 Z958 91),(R (R Z4793 u78 78) u90 90),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1813,(R (R Z5653 u42 42) u106 106),Z1813,Z1813⟩,⟨(R u53 Z2726 53),Z6510,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3863,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1122,(R Z4890 u78 78),Z1122,Z1122⟩,⟨(R Z1976 u110 110),(R (R Z5755 u42 42) u106 106),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R Z2884 u64 64),(R Z6855 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z461,Z4222,Z461,Z461⟩,⟨Z1305,(R (R (R Z5198 u42 42) u90 90) u106 106),Z1305,Z1305⟩,⟨(R u111 Z2233 111),(R Z5836 u124 124),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R Z3074 u64 64),(R Z7136 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z666,(R (R Z4584 u42 42) u106 106),Z666,Z666⟩,⟨Z1520,(R (R (R (R Z5379 u42 42) u90 90) u106 106) u124 124),Z1520,Z1520⟩,⟨Z2500,(R Z6166 u64 64),Z2500,Z2500⟩,⟨Z3390,Z7456,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3722,(R Z7786 u64 64),(R u65 Z32 65)⟩,⟨(R u68 Z1004 68),(R Z4838 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1848 68),Z5672,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2752 117),Z6606,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z277,Z3886,Z277,Z277⟩,⟨Z1156,(R (R Z5063 u42 42) u106 106),Z1156,Z1156⟩,⟨Z2030,(R (R (R Z5771 u42 42) u106 106) u124 124),Z2030,Z2030⟩,⟨Z2909,(R Z6945 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u79 Z532 79),(R Z4286 u90 90),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u91 Z1388 91),Z5267,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2295,(R Z5861 u124 124),Z2295,Z2295⟩,⟨Z3206,(R Z7247 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u79 Z742 79),Z4652,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u91 (R u79 Z1596 79) 91),(R (R Z5400 u90 90) u124 124),(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨Z2600,Z6266,Z2600,Z2600⟩,⟨Z3469,Z7499,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3763,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1053 117),(R (R Z4856 u78 78) u124 124),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u53 Z1891 53),(R Z5706 u124 124),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2784 117),Z6736,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4023 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1182,Z5129,Z1182,Z1182⟩,⟨Z2072,(R (R Z5788 u42 42) u106 106),Z2072,Z2072⟩,⟨(R u121 Z2936 121),Z7058,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4490,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1469,Z5286,Z1469,Z1469⟩,⟨(R u111 (R u79 Z2431 79) 111),Z6002,(R u111 (R u79 Z2431 79) 111),(R u111 (R u79 Z2431 79) 111)⟩,⟨Z3298,(R Z7361 u64 64),Z3298,Z3298⟩⟩,⟨⟨(R u32 Z778 32),(R Z4700 u124 124),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5529 u124 124),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2648,(R Z6346 u64 64),Z2648,Z2648⟩,⟨Z3530,Z7586,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3826,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1100,(R (R Z4873 u78 78) u124 124),Z1100,Z1100⟩,⟨(R u46 Z1935 46),Z5727,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u53 Z2822 53),Z6785,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z379 68),Z4142,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1233 u96 96),Z5158,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2189,(R Z5808 u124 124),Z2189,Z2189⟩,⟨(R u57 Z2955 57),Z7085,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u79 Z639 79),(R (R Z4556 u42 42) u106 106),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u32 Z1503 32),(R (R (R Z5353 u42 42) u90 90) u106 106),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u111 Z2448 111),Z6082,(R u111 Z2448 111),(R u111 Z2448 111)⟩,⟨Z3352,(R Z7433 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z887,(R Z4764 u78 78),Z887,Z887⟩,⟨(R Z1738 u42 42),Z5558,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2681,Z6418,Z2681,Z2681⟩,⟨Z3591,Z7650,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3649,(R Z7722 u64 64),(R u1 Z18 1)⟩,⟨(R u4 Z973 4),(R (R Z4797 u78 78) u90 90),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1817,(R Z5660 u124 124),Z1817,Z1817⟩,⟨(R u53 Z2735 53),Z6538,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3873,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1126,(R Z4894 u78 78),Z1126,Z1126⟩,⟨(R Z2001 u47 47),(R (R Z5759 u42 42) u106 106),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2894,Z6888,Z2894,Z2894⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4234,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1313,Z5231,Z1313,Z1313⟩,⟨Z2250,(R Z5840 u124 124),Z2250,Z2250⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7172 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u46 Z671 46),Z4590,(R u46 Z671 46),(R u46 Z671 46)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5383 u90 90),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6182,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3417,Z7463,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3729,(R Z7817 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1012 68),(R Z4842 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1857 68),Z5683,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2756 53),Z6630,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z291,(R (R Z3988 u78 78) u90 90),Z291,Z291⟩,⟨Z1162,Z5068,Z1162,Z1162⟩,⟨Z2038,(R (R Z5775 u42 42) u106 106),Z2038,Z2038⟩,⟨(R u57 Z2917 57),Z6976,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4302 u90 90) u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1392 91),(R (R Z5271 u42 42) u106 106),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u46 Z2350 46),Z5871,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨Z3211,Z7295,Z3211,Z3211⟩⟩,⟨⟨(R u111 (R u79 Z746 79) 111),Z4668,(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨(R u32 Z1608 32),(R (R Z5405 u90 90) u124 124),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2606,(R Z6290 u64 64),Z2606,Z2606⟩,⟨Z3475,Z7510,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3780,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1062 117),(R (R (R Z4860 u42 42) u78 78) u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1907 117),(R (R Z5711 u42 42) u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2788 117),Z6742,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4032 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u32 Z1190 32),Z5140,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2079,(R Z5793 u124 124),Z2079,Z2079⟩,⟨(R u121 Z2940 121),Z7068,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4502 u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1473,Z5291,Z1473,Z1473⟩,⟨(R u111 Z2435 111),(R Z6026 u64 64),(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨(R Z3314 u96 96),Z7402,(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4714,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u65 Z1689 65),Z5541,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2661,Z6366,Z2661,Z2661⟩,⟨Z3540,Z7633,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3830,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1105,(R Z4878 u78 78),Z1105,Z1105⟩,⟨(R u46 Z1944 46),Z5733,(R u46 Z1944 46),(R u46 Z1944 46)⟩,⟨(R u117 Z2836 117),Z6795,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4166,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1244 57),Z5168,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2212 u47 47),Z5817,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z3001 57),Z7098,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z653,(R (R Z4561 u42 42) u106 106),Z653,Z653⟩,⟨Z1507,(R Z5359 u90 90),Z1507,Z1507⟩,⟨(R u46 Z2469 46),Z6106,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3359,Z7437,Z3359,Z3359⟩⟩,⟨⟨Z913,(R (R (R Z4774 u42 42) u78 78) u106 106),Z913,Z913⟩,⟨(R Z1762 u106 106),Z5566,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2699,Z6454,Z2699,Z2699⟩,⟨Z3596,(R Z7659 u64 64),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3684,Z7736,(R u65 Z23 65)⟩,⟨(R u4 Z982 4),(R (R (R Z4816 u42 42) u78 78) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1827 4),(R (R Z5664 u42 42) u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2740 117),(R Z6566 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z228,Z3877,Z228,Z228⟩,⟨Z1134,(R (R Z4898 u78 78) u124 124),Z1134,Z1134⟩,⟨(R u111 Z2008 111),(R (R Z5763 u42 42) u106 106),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨Z2900,Z6904,Z2900,Z2900⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z4258 u90 90),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u91 Z1373 91),Z5251,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2266 u42 42),(R Z5844 u124 124),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7191,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u79 Z734 79),Z4598,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u32 Z1557 32),(R Z5390 u90 90),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6210,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3424,(R Z7473 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3737,Z7835,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1023,(R (R Z4846 u78 78) u124 124),Z1023,Z1023⟩,⟨(R u68 Z1863 68),Z5688,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2760 53),Z6654,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u79 Z316 79),(R Z4007 u78 78),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1172,(R Z5076 u90 90),Z1172,Z1172⟩,⟨Z2058,(R (R Z5779 u42 42) u106 106),Z2058,Z2058⟩,⟨(R u57 Z2922 57),(R Z7008 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4384 u42 42) u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1407 32),(R (R Z5276 u42 42) u106 106),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u46 Z2357 46),Z5962,(R u46 Z2357 46),(R u46 Z2357 46)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7301,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u111 (R u79 Z750 79) 111),Z4676,(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨(R u32 Z1614 32),(R Z5411 u90 90),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2611,Z6306,Z2611,Z2611⟩,⟨Z3495,(R Z7530 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3787,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1069 117),(R (R (R Z4864 u42 42) u78 78) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1914 117),(R (R Z5715 u42 42) u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2808 53),Z6767,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4038 u78 78) u124 124),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u32 Z1202 32),(R (R Z5149 u42 42) u106 106),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2083,Z5797,Z2083,Z2083⟩,⟨(R u121 Z2944 121),Z7073,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z599,(R (R Z4514 u42 42) u106 106),Z599,Z599⟩,⟨Z1481,Z5302,Z1481,Z1481⟩,⟨(R u111 Z2439 111),Z6046,(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨Z3318,Z7418,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4752 u78 78) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1700 65),(R (R Z5545 u42 42) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2667,Z6379,Z2667,Z2667⟩,⟨Z3566,Z7638,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3839,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1113,(R Z4882 u78 78),Z1113,Z1113⟩,⟨Z1963,(R Z5740 u124 124),Z1963,Z1963⟩,⟨(R u117 Z2846 117),Z6819,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4178 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5176,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u111 Z2221 111),Z5823,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u57 Z3013 57),Z7110,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z657,(R (R Z4566 u42 42) u106 106),Z657,Z657⟩,⟨(R u32 Z1511 32),(R Z5369 u90 90),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u111 Z2486 111),Z6122,(R u111 Z2486 111),(R u111 Z2486 111)⟩,⟨Z3376,(R Z7443 u64 64),Z3376,Z3376⟩⟩,⟨⟨Z917,(R (R Z4781 u78 78) u124 124),Z917,Z917⟩,⟨Z1782,Z5571,Z1782,Z1782⟩,⟨(R Z2716 u124 124),Z6466,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3616,(R Z7681 u64 64),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3633,Z7699,(R u1 Z7 1)⟩,⟨(R u91 Z948 91),(R (R (R (R Z4789 u42 42) u78 78) u90 90) u106 106),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1803,(R Z5584 u124 124),Z1803,Z1803⟩,⟨(R u53 Z2723 53),Z6494,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3860,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1119,(R Z4887 u78 78),Z1119,Z1119⟩,⟨Z1973,Z5752,Z1973,Z1973⟩,⟨(R Z2880 u64 64),Z6829,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4210,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1299,(R Z5191 u124 124),Z1299,Z1299⟩,⟨(R u111 Z2226 111),Z5830,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7127 u64 64),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z663,(R (R (R Z4578 u42 42) u106 106) u124 124),Z663,Z663⟩,⟨(R u32 Z1516 32),(R (R (R Z5376 u42 42) u90 90) u106 106),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2497,Z6146,Z2497,Z2497⟩,⟨Z3385,(R Z7452 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3696,(R Z7758 u64 64),(R u65 Z29 65)⟩,⟨(R u4 Z990 4),(R (R Z4823 u78 78) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1836 4),(R (R (R Z5669 u42 42) u106 106) u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2747 117),(R Z6598 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z264,Z3883,Z264,Z264⟩,⟨Z1151,(R Z4903 u78 78),Z1151,Z1151⟩,⟨(R u111 Z2021 111),(R (R Z5768 u42 42) u106 106),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨Z2906,Z6935,Z2906,Z2906⟩⟩,⟨⟨Z523,(R (R (R Z4274 u42 42) u90 90) u106 106),Z523,Z523⟩,⟨(R u91 Z1384 91),Z5264,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z5854 u124 124),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3199,(R Z7201 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z739 79),Z4627,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u91 Z1592 91),(R Z5397 u90 90),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2585,Z6250,Z2585,Z2585⟩,⟨Z3441,(R Z7482 u64 64),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3756,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1038 53),(R Z4853 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1883 53),Z5697,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2781 117),(R Z6710 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4016 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1179,(R Z5084 u90 90),Z1179,Z1179⟩,⟨Z2066,(R (R Z5785 u42 42) u106 106),Z2066,Z2066⟩,⟨(R u121 Z2932 121),Z7053,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4472,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R (R Z1446 u90 90) u96 96) u124 124),Z5283,(R (R (R Z1446 u90 90) u96 96) u124 124),(R (R (R Z1446 u90 90) u96 96) u124 124)⟩,⟨(R u46 Z2368 46),Z5982,(R u46 Z2368 46),(R u46 Z2368 46)⟩,⟨Z3259,(R Z7342 u64 64),Z3259,Z3259⟩⟩,⟨⟨Z773,Z4691,Z773,Z773⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R Z5522 u42 42) u106 106),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2639,Z6326,Z2639,Z2639⟩,⟨Z3505,Z7576,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3806,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1097,(R Z4870 u78 78),Z1097,Z1097⟩,⟨Z1928,Z5720,Z1928,Z1928⟩,⟨(R u53 Z2819 53),Z6782,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4046 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1229 u96 96),(R (R (R Z5154 u42 42) u106 106) u124 124),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u121 Z2126 121),(R Z5804 u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2950 57),(R Z7081 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z4553 u42 42) u106 106),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1500,(R (R (R Z5330 u42 42) u90 90) u106 106),Z1500,Z1500⟩,⟨(R u111 (R u79 Z2445 79) 111),Z6070,(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩,⟨Z3339,Z7428,Z3339,Z3339⟩⟩,⟨⟨Z879,(R Z4760 u78 78),Z879,Z879⟩,⟨(R Z1734 u42 42),(R (R Z5550 u42 42) u106 106),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2675,Z6406,Z2675,Z2675⟩,⟨Z3585,Z7645,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3644,(R Z7711 u64 64),(R u1 Z15 1)⟩,⟨(R u91 Z961 91),(R (R Z4794 u78 78) u90 90),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1814,Z5655,Z1814,Z1814⟩,⟨(R u53 Z2728 53),Z6514,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3864,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1123,(R (R Z4891 u78 78) u124 124),Z1123,Z1123⟩,⟨Z1977,(R (R Z5756 u42 42) u106 106),Z1977,Z1977⟩,⟨(R Z2885 u64 64),(R Z6862 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z462 u42 42),Z4226,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1309,(R Z5201 u90 90),Z1309,Z1309⟩,⟨Z2239,Z5837,Z2239,Z2239⟩,⟨(R Z3075 u64 64),(R Z7144 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u46 Z667 46),(R (R Z4586 u42 42) u106 106),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1535,(R (R (R Z5380 u42 42) u90 90) u106 106),Z1535,Z1535⟩,⟨(R Z2506 u110 110),Z6170,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3412,Z7459,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3725,(R Z7790 u64 64),(R u65 Z33 65)⟩,⟨(R u68 Z1006 68),(R (R (R Z4839 u42 42) u78 78) u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1851 68),Z5673,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2753,Z6610,Z2753,Z2753⟩⟩,⟨⟨(R Z279 u78 78),(R Z3978 u78 78),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1158,Z5064,Z1158,Z1158⟩,⟨Z2032,(R (R Z5772 u42 42) u106 106),Z2032,Z2032⟩,⟨Z2910,Z6953,Z2910,Z2910⟩⟩,⟨⟨(R u91 Z535 91),(R Z4288 u90 90),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1389 91),(R (R Z5268 u42 42) u106 106),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u46 Z2302 46),Z5862,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨(R Z3207 u110 110),(R Z7256 u64 64),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u79 Z743 79),Z4654,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u91 Z1597 91),(R Z5401 u90 90),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2601,Z6270,Z2601,Z2601⟩,⟨Z3470,Z7501,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3775,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1056 117),(R Z4857 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1900 117),(R (R Z5708 u42 42) u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2785 117),Z6737,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4028 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u32 Z1184 32),Z5131,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2076,Z5789,Z2076,Z2076⟩,⟨(R u121 Z2937 121),Z7062,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4492,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1470,Z5288,Z1470,Z1470⟩,⟨(R u111 Z2432 111),Z6006,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3304,Z7399,Z3304,Z3304⟩⟩,⟨⟨(R Z780 u15 15),Z4702,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R (R u32 Z1632 32) u64 64),(R (R Z5532 u42 42) u106 106),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2649,Z6354,Z2649,Z2649⟩,⟨Z3531,(R Z7596 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3827,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1101,(R Z4874 u78 78),Z1101,Z1101⟩,⟨Z1937,(R Z5729 u124 124),Z1937,Z1937⟩,⟨(R u117 Z2833 117),Z6787,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z387,(R (R Z4150 u42 42) u106 106),Z387,Z387⟩,⟨(R Z1234 u96 96),Z5161,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2191,(R Z5814 u124 124),Z2191,Z2191⟩,⟨(R u121 Z2977 121),Z7087,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u79 Z640 79),(R (R Z4557 u42 42) u106 106),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u32 Z1504 32),(R Z5356 u90 90),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2454,Z6094,Z2454,Z2454⟩,⟨Z3353,Z7434,Z3353,Z3353⟩⟩,⟨⟨Z888,(R (R Z4765 u78 78) u124 124),Z888,Z888⟩,⟨Z1744,Z5562,Z1744,Z1744⟩,⟨Z2683,Z6426,Z2683,Z2683⟩,⟨Z3593,(R Z7651 u64 64),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3651,Z7725,(R u65 Z20 65)⟩,⟨(R u4 Z976 4),(R (R Z4798 u78 78) u90 90),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1818,Z5661,Z1818,Z1818⟩,⟨(R u53 Z2736 53),Z6542,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3874,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1127,(R (R Z4895 u78 78) u124 124),Z1127,Z1127⟩,⟨(R Z2003 u47 47),(R (R Z5760 u42 42) u106 106),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2896,Z6889,Z2896,Z2896⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z4238,(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1314,(R (R Z5248 u42 42) u106 106),Z1314,Z1314⟩,⟨Z2252,Z5841,Z2252,Z2252⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7173,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u46 Z672 46),Z4591,(R u46 Z672 46),(R u46 Z672 46)⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),(R Z5386 u90 90),(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6186,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3418,Z7468,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3732,Z7818,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4843 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1859 68),(R Z5684 u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2757 53),Z6634,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z302 u15 15),(R Z3994 u78 78),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1163,(R Z5070 u124 124),Z1163,Z1163⟩,⟨Z2044,(R (R (R Z5776 u42 42) u106 106) u124 124),Z2044,Z2044⟩,⟨(R u57 Z2918 57),(R Z6981 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4306 u90 90),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1393 91),(R (R Z5273 u42 42) u106 106),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u46 Z2351 46),Z5895,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7296,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u111 (R u79 Z747 79) 111),Z4670,(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨(R u32 Z1609 32),(R Z5407 u90 90),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2607,Z6294,Z2607,Z2607⟩,⟨Z3488,(R Z7511 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3783,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1064 117),(R (R (R Z4861 u42 42) u78 78) u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1909 117),(R (R Z5712 u42 42) u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2789 117),Z6746,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4033 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u32 Z1191 32),Z5141,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2080,Z5794,Z2080,Z2080⟩,⟨(R u121 Z2941 121),Z7070,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4504 u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1475,Z5294,Z1475,Z1475⟩,⟨(R u111 (R u79 Z2436 79) 111),Z6030,(R u111 (R u79 Z2436 79) 111),(R u111 (R u79 Z2436 79) 111)⟩,⟨(R (R Z3315 u96 96) u124 124),Z7403,(R (R Z3315 u96 96) u124 124),(R (R Z3315 u96 96) u124 124)⟩⟩,⟨⟨Z811,Z4718,Z811,Z811⟩,⟨(R u65 Z1692 65),(R (R Z5542 u42 42) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2663,Z6370,Z2663,Z2663⟩,⟨Z3550,Z7634,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3833,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1107,(R Z4879 u78 78),Z1107,Z1107⟩,⟨Z1947,Z5734,Z1947,Z1947⟩,⟨(R u117 Z2843 117),Z6796,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4170,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1253 57),Z5170,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2215 u47 47),Z5819,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z3002 57),Z7107,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z654,(R (R Z4562 u42 42) u106 106),Z654,Z654⟩,⟨Z1508,(R (R (R Z5363 u42 42) u90 90) u106 106),Z1508,Z1508⟩,⟨Z2472,Z6110,Z2472,Z2472⟩,⟨Z3372,Z7438,Z3372,Z3372⟩⟩,⟨⟨(R Z914 u90 90),(R Z4777 u78 78),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z1763 u106 106),Z5567,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2713 u124 124),Z6456,(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3613,(R Z7666 u64 64),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3686,(R Z7740 u64 64),(R u65 Z24 65)⟩,⟨(R u4 Z984 4),(R Z4819 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1828 4),(R (R Z5665 u42 42) u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2741 117),(R Z6568 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z248,Z3879,Z248,Z248⟩,⟨Z1135,(R Z4899 u78 78),Z1135,Z1135⟩,⟨Z2010,(R (R Z5764 u42 42) u106 106),Z2010,Z2010⟩,⟨Z2902,Z6907,Z2902,Z2902⟩⟩,⟨⟨(R Z515 u15 15),(R Z4260 u90 90),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u91 Z1374 91),(R Z5255 u124 124),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R Z2268 u42 42),Z5845,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7192,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u111 (R u79 Z735 79) 111),Z4602,(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨(R u32 Z1562 32),(R Z5393 u90 90),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2560,Z6214,Z2560,Z2560⟩,⟨Z3425,Z7474,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3738,(R Z7836 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1027 53),(R Z4848 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1864 68),Z5689,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2761 53),Z6666,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u79 Z321 79),(R (R (R Z4009 u42 42) u78 78) u106 106),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1174,(R (R (R Z5078 u42 42) u90 90) u106 106),Z1174,Z1174⟩,⟨Z2059,(R (R (R Z5780 u42 42) u106 106) u124 124),Z2059,Z2059⟩,⟨(R u57 Z2927 57),(R Z7036 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4398,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1409,Z5277,Z1409,Z1409⟩,⟨(R u46 Z2358 46),Z5966,(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨(R Z3237 u47 47),Z7305,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u111 (R u79 Z751 79) 111),Z4678,(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨(R u32 Z1617 32),(R (R Z5412 u90 90) u124 124),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2613,Z6310,Z2613,Z2613⟩,⟨Z3498,Z7533,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3789,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1076,(R (R (R (R Z4865 u42 42) u78 78) u106 106) u124 124),Z1076,Z1076⟩,⟨(R u117 Z1917 117),(R (R Z5716 u42 42) u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2809 53),Z6768,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4040 u78 78) u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1205,(R (R Z5150 u42 42) u106 106),Z1205,Z1205⟩,⟨(R u57 Z2095 57),(R Z5799 u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2945 121),Z7074,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z605,Z4520,Z605,Z605⟩,⟨Z1495,Z5306,Z1495,Z1495⟩,⟨(R u111 (R u79 Z2440 79) 111),Z6050,(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,⟨Z3319,Z7423,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z845 65),(R Z4754 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1703 65),(R (R Z5546 u42 42) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2668,Z6382,Z2668,Z2668⟩,⟨Z3568,Z7641,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3841,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1114,(R Z4883 u78 78),Z1114,Z1114⟩,⟨Z1966,Z5742,Z1966,Z1966⟩,⟨(R u117 Z2847 117),Z6821,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4182,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5177,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u111 Z2222 111),(R Z5825 u124 124),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u121 Z3036 121),Z7112,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z658,(R (R Z4568 u42 42) u106 106),Z658,Z658⟩,⟨(R u32 Z1512 32),(R Z5371 u90 90),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u111 Z2487 111),Z6126,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3378,Z7444,Z3378,Z3378⟩⟩,⟨⟨(R Z938 u27 27),(R Z4782 u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1787,(R Z5574 u124 124),Z1787,Z1787⟩,⟨(R Z2717 u124 124),Z6470,(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3617,(R Z7687 u64 64),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3637,Z7700,(R u1 Z9 1)⟩,⟨(R u91 Z952 91),(R (R Z4791 u78 78) u90 90),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1805,(R Z5585 u124 124),Z1805,Z1805⟩,⟨(R u53 Z2724 53),Z6502,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3861,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1120,(R Z4888 u78 78),Z1120,Z1120⟩,⟨(R Z1974 u110 110),(R (R Z5753 u42 42) u106 106),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R Z2881 u64 64),(R Z6838 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z436,(R (R Z4214 u42 42) u106 106),Z436,Z436⟩,⟨Z1300,Z5192,Z1300,Z1300⟩,⟨(R u111 Z2228 111),(R Z5832 u124 124),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3072,Z7128,Z3072,Z3072⟩⟩,⟨⟨Z664,(R (R (R Z4580 u42 42) u106 106) u124 124),Z664,Z664⟩,⟨Z1517,(R (R (R Z5377 u42 42) u90 90) u106 106),Z1517,Z1517⟩,⟨Z2498,Z6150,Z2498,Z2498⟩,⟨Z3386,Z7454,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3716,(R Z7762 u64 64),(R u65 Z30 65)⟩,⟨(R u68 Z999 68),(R Z4824 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1837 4),(R (R Z5670 u42 42) u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2748 117),(R Z6600 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z275 u78 78),Z3884,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1153,(R Z5057 u90 90),Z1153,Z1153⟩,⟨Z2022,(R (R Z5769 u42 42) u106 106),Z2022,Z2022⟩,⟨Z2907,Z6937,Z2907,Z2907⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R (R (R Z4275 u42 42) u90 90) u106 106),(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R u91 Z1385 91),(R Z5265 u124 124),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2293 u124 124),Z5855,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3202,Z7228,Z3202,Z3202⟩⟩,⟨⟨(R u111 (R u79 Z740 79) 111),(R Z4638 u124 124),(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨(R u79 Z1593 79),(R Z5398 u90 90),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2597,Z6253,Z2597,Z2597⟩,⟨Z3443,(R Z7488 u64 64),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3760,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1041 53),(R Z4854 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1885 53),(R Z5699 u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2782 117),Z6732,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4017 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1180,(R (R Z5105 u42 42) u106 106),Z1180,Z1180⟩,⟨Z2068,(R (R (R Z5786 u42 42) u106 106) u124 124),Z2068,Z2068⟩,⟨(R u121 Z2933 121),Z7056,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4474 u42 42) u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1447,Z5284,Z1447,Z1447⟩,⟨(R u46 (R Z2374 u42 42) 46),Z5986,(R u46 (R Z2374 u42 42) 46),(R u46 (R Z2374 u42 42) 46)⟩,⟨Z3292,Z7343,Z3292,Z3292⟩⟩,⟨⟨(R u32 Z774 32),Z4694,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R (R u32 Z1629 32) u64 64),Z5525,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2646,Z6330,Z2646,Z2646⟩,⟨Z3527,(R Z7577 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3808,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1098,(R Z4871 u78 78),Z1098,Z1098⟩,⟨Z1931,Z5723,Z1931,Z1931⟩,⟨(R u53 Z2820 53),Z6783,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4122,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1230 u96 96),(R (R Z5156 u42 42) u106 106),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u121 Z2128 121),Z5806,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2951 57),Z7083,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z4554 u42 42) u106 106),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u32 Z1501 32),(R Z5333 u90 90),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u111 (R u79 Z2446 79) 111),Z6074,(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,⟨Z3341,Z7429,Z3341,Z3341⟩⟩,⟨⟨Z882,(R Z4761 u78 78),Z882,Z882⟩,⟨Z1735,Z5551,Z1735,Z1735⟩,⟨Z2677,Z6410,Z2677,Z2677⟩,⟨Z3586,Z7646,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3645,Z7713,(R u1 Z16 1)⟩,⟨Z966,(R (R Z4795 u78 78) u90 90),Z966,Z966⟩,⟨Z1815,Z5657,Z1815,Z1815⟩,⟨(R u53 Z2729 53),Z6526,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3866,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1124,(R Z4892 u78 78),Z1124,Z1124⟩,⟨Z1984,(R (R Z5757 u42 42) u106 106),Z1984,Z1984⟩,⟨Z2890,(R Z6873 u64 64),Z2890,Z2890⟩⟩,⟨⟨(R Z464 u42 42),Z4228,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1310,(R (R Z5225 u42 42) u106 106),Z1310,Z1310⟩,⟨Z2242,Z5838,Z2242,Z2242⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7146,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u46 Z668 46),(R (R Z4588 u42 42) u106 106),(R u46 Z668 46),(R u46 Z668 46)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z5381 u42 42) u90 90) u106 106),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨Z2507,Z6174,Z2507,Z2507⟩,⟨Z3413,(R Z7460 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3726,(R Z7796 u64 64),(R u65 Z34 65)⟩,⟨(R u68 Z1008 68),(R Z4840 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1853 68),(R Z5677 u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2754 53),Z6622,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z280 u78 78),(R Z3982 u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1160,Z5065,Z1160,Z1160⟩,⟨Z2033,(R (R Z5773 u42 42) u106 106),Z2033,Z2033⟩,⟨Z2911,(R Z6970 u64 64),Z2911,Z2911⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),(R Z4290 u90 90),(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨(R u91 Z1390 91),(R (R Z5269 u42 42) u106 106),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2321 u47 47),(R Z5866 u124 124),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R Z3208 u110 110),(R Z7282 u64 64),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u111 (R u79 Z744 79) 111),Z4656,(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨(R u91 (R u79 Z1598 79) 91),(R Z5402 u90 90),(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨Z2602,Z6274,Z2602,Z2602⟩,⟨Z3471,Z7502,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3776,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1058 117),(R Z4858 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1903 117),(R (R Z5709 u42 42) u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2786 117),Z6738,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4030 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1186,(R Z5135 u124 124),Z1186,Z1186⟩,⟨Z2077,Z5791,Z2077,Z2077⟩,⟨(R u121 Z2938 121),Z7066,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4496,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1471,(R Z5289 u124 124),Z1471,Z1471⟩,⟨(R u111 Z2433 111),Z6010,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨(R (R Z3312 u96 96) u124 124),Z7400,(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨(R u79 Z791 79),Z4704,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1659,Z5535,Z1659,Z1659⟩,⟨Z2658,Z6358,Z2658,Z2658⟩,⟨Z3534,(R Z7604 u64 64),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3828,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1102,(R Z4875 u78 78),Z1102,Z1102⟩,⟨(R u46 Z1939 46),Z5730,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u117 Z2834 117),Z6791,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4154,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1235,Z5163,Z1235,Z1235⟩,⟨Z2198,(R Z5815 u124 124),Z2198,Z2198⟩,⟨(R (R (R Z2998 u90 90) u106 106) u124 124),(R Z7094 u64 64),(R (R (R Z2998 u90 90) u106 106) u124 124),(R (R (R Z2998 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z641 79),(R (R Z4558 u42 42) u106 106),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1505,(R Z5357 u90 90),Z1505,Z1505⟩,⟨(R u46 Z2465 46),(R Z6098 u64 64),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3355,Z7435,Z3355,Z3355⟩⟩,⟨⟨Z897,(R Z4766 u78 78),Z897,Z897⟩,⟨(R Z1760 u106 106),(R Z5563 u124 124),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2689,Z6442,Z2689,Z2689⟩,⟨Z3594,Z7654,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3675,(R Z7726 u64 64),(R u65 Z21 65)⟩,⟨(R u4 Z978 4),(R Z4814 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1822 4),Z5662,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2737 117),Z6546,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3875,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1128,(R Z4896 u78 78),Z1128,Z1128⟩,⟨Z2004,(R (R Z5761 u42 42) u106 106),Z2004,Z2004⟩,⟨Z2897,Z6892,Z2897,Z2897⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R Z4242 u124 124),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R u91 Z1368 91),Z5249,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2259,Z5842,Z2259,Z2259⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7189,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 Z732 79),Z4592,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1553,(R (R Z5387 u90 90) u124 124),Z1553,Z1553⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6202,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3420,Z7469,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3733,(R Z7822 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1015 68),(R Z4844 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1860 68),Z5686,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2758 53),Z6646,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4002 u78 78),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1165,Z5072,Z1165,Z1165⟩,⟨Z2052,(R (R Z5777 u42 42) u106 106),Z2052,Z2052⟩,⟨(R u57 Z2920 57),(R Z6991 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4310 u90 90),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1394,(R (R (R Z5274 u42 42) u106 106) u124 124),Z1394,Z1394⟩,⟨(R u46 Z2352 46),Z5954,(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨(R Z3233 u64 64),Z7297,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u79 Z748 79),Z4672,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u32 Z1611 32),(R Z5408 u90 90),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2608,Z6298,Z2608,Z2608⟩,⟨Z3489,(R Z7521 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3784,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1065 117),(R (R (R Z4862 u42 42) u78 78) u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1911 117),(R (R Z5713 u42 42) u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2806,(R Z6747 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z353 4),(R Z4034 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u32 Z1197 32),Z5144,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2081,Z5795,Z2081,Z2081⟩,⟨(R u121 Z2942 121),Z7071,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4506,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1476,Z5296,Z1476,Z1476⟩,⟨(R u111 (R u79 Z2437 79) 111),Z6034,(R u111 (R u79 Z2437 79) 111),(R u111 (R u79 Z2437 79) 111)⟩,⟨(R (R Z3316 u96 96) u124 124),Z7406,(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4722 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),(R (R Z5543 u42 42) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2665,Z6377,Z2665,Z2665⟩,⟨Z3563,Z7635,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3835,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1108,(R (R Z4880 u78 78) u124 124),Z1108,Z1108⟩,⟨Z1954,(R Z5735 u124 124),Z1954,Z1954⟩,⟨(R u117 Z2844 117),Z6800,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4174,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1254 57),Z5171,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u111 Z2216 111),(R Z5820 u124 124),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u57 Z3010 57),Z7108,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z655,(R (R Z4563 u42 42) u106 106),Z655,Z655⟩,⟨Z1509,(R Z5365 u90 90),Z1509,Z1509⟩,⟨(R (R Z2479 u47 47) u64 64),Z6114,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3373,Z7439,Z3373,Z3373⟩⟩,⟨⟨(R Z915 u90 90),(R Z4778 u78 78),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1764 u106 106),(R Z5569 u124 124),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2714 u124 124),Z6458,(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3614,(R Z7672 u64 64),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3689,(R Z7747 u64 64),(R u65 Z25 65)⟩,⟨(R u4 Z986 4),(R Z4820 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1831 4),(R (R Z5666 u42 42) u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2742 117),Z6570,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z249,Z3880,Z249,Z249⟩,⟨Z1137,(R Z4900 u78 78),Z1137,Z1137⟩,⟨(R u111 Z2012 111),(R (R (R Z5765 u42 42) u106 106) u124 124),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨Z2903,Z6910,Z2903,Z2903⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z4266 u90 90),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R u91 Z1375 91),(R (R Z5258 u42 42) u106 106),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R Z2289 u106 106) u124 124),Z5846,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3158,Z7193,Z3158,Z3158⟩⟩,⟨⟨(R u79 Z736 79),(R Z4610 u124 124),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1568,(R (R Z5394 u90 90) u124 124),Z1568,Z1568⟩,⟨Z2576,Z6226,Z2576,Z2576⟩,⟨Z3427,Z7477,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3739,(R Z7842 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1030 53),(R (R (R Z4849 u42 42) u78 78) u106 106),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1871,Z5692,Z1871,Z1871⟩,⟨(R u53 Z2762 53),(R Z6670 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u79 Z327 79),(R (R (R Z4010 u42 42) u78 78) u106 106),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1176,(R Z5080 u90 90),Z1176,Z1176⟩,⟨Z2061,(R (R Z5782 u42 42) u106 106),Z2061,Z2061⟩,⟨(R u57 Z2928 57),Z7038,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4406,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1412 32),Z5278,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u46 Z2362 46),Z5970,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R u111 Z3243 111),(R Z7306 u64 64),(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4682 u124 124),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u32 Z1618 32),(R (R Z5416 u90 90) u124 124),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2623,Z6314,Z2623,Z2623⟩,⟨Z3500,Z7540,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3794,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1077,(R (R (R Z4866 u42 42) u78 78) u106 106),Z1077,Z1077⟩,⟨Z1919,Z5717,Z1919,Z1919⟩,⟨(R u53 Z2810 53),Z6769,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4041 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1212,(R (R Z5151 u42 42) u106 106),Z1212,Z1212⟩,⟨(R u57 Z2102 57),Z5800,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2946,Z7076,Z2946,Z2946⟩⟩,⟨⟨Z609,Z4530,Z609,Z609⟩,⟨Z1496,Z5309,Z1496,Z1496⟩,⟨(R u111 (R u79 Z2442 79) 111),Z6054,(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩,⟨Z3327,Z7424,Z3327,Z3327⟩⟩,⟨⟨(R u65 Z851 65),(R Z4756 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1706,(R (R Z5547 u42 42) u106 106),Z1706,Z1706⟩,⟨Z2670,Z6394,Z2670,Z2670⟩,⟨Z3581,(R Z7642 u64 64),Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z175,Z3854,Z175,Z175⟩,⟨Z1116,(R Z4884 u78 78),Z1116,Z1116⟩,⟨Z1969,Z5746,Z1969,Z1969⟩,⟨(R u117 Z2848 117),Z6823,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4190 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1279 121),Z5182,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2223,Z5826,Z2223,Z2223⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7116,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u46 Z659 46),(R (R Z4570 u42 42) u106 106),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u32 Z1513 32),(R (R (R Z5373 u42 42) u90 90) u106 106),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u111 Z2488 111),Z6130,(R u111 Z2488 111),(R u111 Z2488 111)⟩,⟨Z3380,Z7447,Z3380,Z3380⟩⟩,⟨⟨Z940,(R Z4783 u78 78),Z940,Z940⟩,⟨Z1788,Z5576,Z1788,Z1788⟩,⟨(R Z2718 u124 124),Z6486,(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3619,Z7688,Z3619,Z3619⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30364 ok30364)
