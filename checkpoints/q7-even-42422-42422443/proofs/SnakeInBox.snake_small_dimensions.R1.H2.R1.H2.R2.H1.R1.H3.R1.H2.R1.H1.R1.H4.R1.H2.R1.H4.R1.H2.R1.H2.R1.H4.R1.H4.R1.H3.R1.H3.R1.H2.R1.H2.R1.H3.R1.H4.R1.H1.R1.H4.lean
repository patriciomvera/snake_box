import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s37169 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178821) (lf 999890383050342438) (lf 90117)) (node (lf 8486285992611741450374) (lf 8926396502) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4094107681) (lf 8043708259921224646714) (lf 4094107681) (lf 4094107681)) (node (lf 128108608413863) (lf 891790797719519246) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 9597722763) (lf 3375481) (lf 1153035866164822072) (lf 9597722763)) (node (lf 130304812916909) (lf 810742496698466348) (lf 130304812916909) (lf 130304812916909)) (node (lf 1663051) (lf 139646433362006) (lf 1663051) (lf 1663051)) (node (lf 7449927759) (lf 1153025968144105492) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161240211) (lf 918829990555516974) (lf 999907975236386886) (lf 14161240211)) (node (lf 12148170915) (lf 95663283421230) (lf 12148170915) (lf 12148170915)) (node (lf 8781587041621250719886) (lf 7674512144379207122956) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 136905775325369) (lf 8560226083593100328986) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 270363) (lf 8926396470) (lf 270363) (lf 270363)) (node (lf 103916399648923) (lf 9298086853637220974644) (lf 103916399648923) (lf 103916399648923)) (node (lf 104576584825608357357895706) (lf 6051225688587089690638) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3211529) (lf 7674737335355692335136) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204363) (lf 3490127) (lf 7674701315354766327856) (lf 1204363)) (node (lf 11879653543) (lf 1117012563281772634) (lf 11879653543) (lf 11879653543)) (node (lf 1613893) (lf 1144016568390123578) (lf 1613893) (lf 1613893)) (node (lf 16712016103) (lf 5903651739295679725588) (lf 16712016103) (lf 16712016103))) (node (node (lf 11610988683) (lf 3408255) (lf 8191246184813662093372) (lf 11610988683)) (node (lf 26941189316623) (lf 7600896322462261133356) (lf 26941189316623) (lf 26941189316623)) (node (lf 51132727140427) (lf 846753702403866636) (lf 51132727140427) (lf 51132727140427)) (node (lf 13577312605488510992432) (lf 8560289130689348747284) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 712729) (lf 1135002772535476270) (lf 140752387293276) (lf 712729)) (node (lf 93091568025198314593222676) (lf 8486430111093989425198) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 114912858316945) (lf 6936714439023520940044) (lf 114912858316945) (lf 114912858316945)) (node (lf 2056411) (lf 7969732118148251156512) (lf 2056411) (lf 2056411))) (node (node (lf 778303) (lf 102263507779642) (lf 778303) (lf 778303)) (node (lf 68723570860077) (lf 1144013269855240244) (lf 68723570860077) (lf 68723570860077)) (node (lf 52232909938767) (lf 7305631307199385174030) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293461) (lf 8560289137286418513952) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1368199) (lf 3473755) (lf 1153040263674527792) (lf 1368199)) (node (lf 3959808043) (lf 1144040758250029158) (lf 3959808043) (lf 3959808043)) (node (lf 47834057990211) (lf 9150566957436944203852) (lf 47834057990211) (lf 47834057990211)) (node (lf 811051) (lf 8191075026037589147668) (lf 811051) (lf 811051))) (node (node (lf 783705509597364358) (lf 783720902088310828) (lf 8191246185913173721150) (lf 783705509597364358)) (node (lf 7010555477762724118670) (lf 927836088755142700) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912724033677) (lf 140749300326448) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023635) (lf 8560027925209495666714) (lf 2023635) (lf 2023635))) (node (node (lf 10805780629) (lf 98964972683316) (lf 10805780629) (lf 10805780629)) (node (lf 93696104730989123407855654) (lf 9298276001523035996206) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564352149) (lf 828739303424589836) (lf 14564352149) (lf 14564352149)) (node (lf 14093884496544902529086) (lf 8191147090228696973344) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12013854883) (lf 1035940071326973957) (lf 12013854883) (lf 12013854883)) (node (lf 4228341815) (lf 1144026463994478646) (lf 4228341815) (lf 4228341815)) (node (lf 17248805081) (lf 8191102044336818536462) (lf 17248805081) (lf 17248805081)) (node (lf 3375405) (lf 8191246171619522560036) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1253509) (lf 3391851) (lf 8191210153817619808312) (lf 1253509)) (node (lf 26941055082509) (lf 6641611587432091074604) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436416069) (lf 9298140911126400680014) (lf 5436416069) (lf 5436416069)) (node (lf 7584194605) (lf 792714904452071444) (lf 7584194605) (lf 7584194605))) (node (node (lf 9731956877) (lf 94567060602924) (lf 8191291225207982391364) (lf 9731956877)) (node (lf 7583703081) (lf 9150620983040286703660) (lf 7583703081) (lf 7583703081)) (node (lf 100949364644900102929465358) (lf 140754334384208) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8523800631) (lf 828747000005984282) (lf 8523800631) (lf 8523800631))) (node (node (lf 981886983751221386) (lf 1144013269854748677) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 136901614280857) (lf 837768494254080052) (lf 136901614280857) (lf 136901614280857)) (node (lf 66526426882073) (lf 1153035863212032012) (lf 66526426882073) (lf 66526426882073)) (node (lf 9445881521099197104318) (lf 7674692299359418548256) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 11611218085) (lf 1035941170838618117) (lf 11611218085) (lf 11611218085)) (node (lf 4228309039) (lf 1144034160575987766) (lf 4228309039) (lf 4228309039)) (node (lf 811043) (lf 8560117990604973473806) (lf 811043) (lf 811043)) (node (lf 3277113) (lf 7674674288259443916838) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 286731) (lf 3293509) (lf 1153049059096592422) (lf 286731)) (node (lf 1384489) (lf 136348502523990) (lf 1384489) (lf 1384489)) (node (lf 1441185969646010400) (lf 9371873833230728282170) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 1071984270166769830) (lf 936826793993306126) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 10403045515) (lf 3473785) (lf 1044936275599786040) (lf 10403045515)) (node (lf 130303739076749) (lf 9150395803058917769260) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107521035) (lf 1135026961187209306) (lf 6107521035) (lf 6107521035)) (node (lf 7449731119) (lf 8191246162823429537812) (lf 7449731119) (lf 7449731119))) (node (node (lf 1243006692703223812) (lf 95666437799982) (lf 8191327260602071187536) (lf 1243006692703223812)) (node (lf 837768498751226002) (lf 1116988373153005614) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1712209) (lf 1153002877862707212) (lf 1712209) (lf 1712209)) (node (lf 136904835801273) (lf 999883785980575770) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 270351) (lf 138546787041285) (lf 270351) (lf 270351)) (node (lf 105015911211163) (lf 98963563397172) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245066907) (lf 7231817309306648477710) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326217) (lf 1153030366995988512) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597587) (lf 3342673) (lf 1153025970023153712) (lf 1597587)) (node (lf 12416524453) (lf 1135026961925505114) (lf 12416524453) (lf 12416524453)) (node (lf 13490495683) (lf 927853679196356684) (lf 13490495683) (lf 13490495683)) (node (lf 16712016073) (lf 8559982885914686996500) (lf 16712016073) (lf 16712016073))) (node (node (lf 13758505101) (lf 3539327) (lf 8191291220809935880252) (lf 13758505101)) (node (lf 91277957943850287122137102) (lf 9150422824656682041388) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 51132458688525) (lf 140754333843470) (lf 51132458688525) (lf 51132458688525)) (node (lf 13577312604388730732592) (lf 6936696432321592819738) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1252047979033067538) (lf 98959670804485) (lf 1252047979033067538) (lf 1252047979033067538)) (node (lf 103916265447589) (lf 9371873826633658515502) (lf 103916265447589) (lf 103916265447589)) (node (lf 14027432081) (lf 1153011673955860492) (lf 14027432081) (lf 14027432081)) (node (lf 14020088513050675347548) (lf 6789149504627947126816) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 270361) (lf 1135009369000722437) (lf 270361) (lf 270361)) (node (lf 68723570810925) (lf 918836583665713206) (lf 68723570810925) (lf 68723570810925)) (node (lf 6376087631) (lf 8191075022739054264334) (lf 6376087631) (lf 6376087631)) (node (lf 3277079) (lf 6789194542823244169252) (lf 3277079) (lf 3277079)))) (node (node (node (lf 598021) (lf 3244381) (lf 1153043562209460272) (lf 598021)) (node (lf 11745468587) (lf 139646433361925) (lf 11745468587) (lf 11745468587)) (node (lf 12027736550504854511682) (lf 1144026463994773580) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 2056429) (lf 7674584206371291693076) (lf 2056429) (lf 2056429))) (node (node (lf 927837190347636870) (lf 94567060127788) (lf 1153035866567475262) (lf 927837190347636870)) (node (lf 8781505959783715618958) (lf 981879282807259180) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 936861435992506508) (lf 846777893270290488) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1728691) (lf 1153012774407028762) (lf 1728691) (lf 1728691))) (node (node (lf 14563942553) (lf 981883683873701940) (lf 14563942553) (lf 14563942553)) (node (lf 3825655849) (lf 927840484519755828) (lf 3825655849) (lf 3825655849)) (node (lf 118761350267028) (lf 7010609501709550452748) (lf 118761350267028) (lf 118761350267028)) (node (lf 141304358953199) (lf 7010591498306157215776) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 88253503491431971867082756) (lf 112159246647372) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228309039) (lf 1117005965339246646) (lf 4228309039) (lf 4228309039)) (node (lf 17248805025) (lf 7305703364793423233038) (lf 17248805025) (lf 17248805025)) (node (lf 3408175) (lf 8560226089090658467876) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1384593) (lf 3375473) (lf 882806688208945208) (lf 1384593)) (node (lf 90673421238059478307651620) (lf 7600842279266732589100) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7047094345) (lf 1144027563506401358) (lf 7047094345) (lf 7047094345)) (node (lf 2072813) (lf 7010591491709087449108) (lf 2072813) (lf 2072813))) (node (node (lf 10805715085) (lf 1135001673023848492) (lf 1153040265016705092) (lf 10805715085)) (node (lf 797232803100295312) (lf 9298276000423524368428) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 114912858300559) (lf 5903597691702104670220) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114800375) (lf 1153024869035114522) (lf 17114800375) (lf 17114800375))) (node (node (lf 10403094669) (lf 112155286749189) (lf 10403094669) (lf 10403094669)) (node (lf 1116994424494424216) (lf 7600977391653600460852) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1549304248486395928) (lf 8560289126291302236172) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 17249050873) (lf 1153024869437767712) (lf 17249050873) (lf 17249050873))) (node (node (lf 1368103) (lf 1117005965339246597) (lf 1368103) (lf 1368103)) (node (lf 12819316910) (lf 136347495825462) (lf 12819316910) (lf 12819316910)) (node (lf 15906414757) (lf 8560136005003482988558) (lf 15906414757) (lf 15906414757)) (node (lf 3440955) (lf 1153024869840420902) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 9518817198302440800260) (lf 3375437) (lf 7674674293757002055728) (lf 9518817198302440800260)) (node (lf 7046766631) (lf 139646433148933) (lf 7046766631) (lf 7046766631)) (node (lf 1597507) (lf 1116994970223034426) (lf 1597507) (lf 1597507)) (node (lf 66528037642343) (lf 8191327224318187470862) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13624369291) (lf 3391869) (lf 1153049060304551992) (lf 13624369291)) (node (lf 8707655931444491223180) (lf 918828887084285996) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13758980235) (lf 1117019159479058534) (lf 13758980235) (lf 13758980235)) (node (lf 17114718415) (lf 8191291198819703324692) (lf 17114718415) (lf 17114718415))) (node (node (lf 12147925139) (lf 1035923578652311557) (lf 1044949469739319376) (lf 12147925139)) (node (lf 31339638464533) (lf 837765193974366254) (lf 31339638464533) (lf 31339638464533)) (node (lf 62127843434513) (lf 6051252709085342334988) (lf 62127843434513) (lf 62127843434513)) (node (lf 1121531562716496056) (lf 6125057710773940551712) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 6375612431) (lf 139646903238710) (lf 6375612431) (lf 6375612431)) (node (lf 9224218816401005428890) (lf 8486484157588052852788) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1126021967331803290) (lf 8559982882616152113166) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3260685) (lf 8560226086891635212320) (lf 3260685) (lf 3260685)))) (node (node (node (lf 172037) (lf 3211609) (lf 1153029268558086192) (lf 172037)) (node (lf 15637881001) (lf 126452763590758) (lf 15637881001) (lf 15637881001)) (node (lf 13758963909) (lf 9298086866831360507980) (lf 13758963909) (lf 13758963909)) (node (lf 893027) (lf 6493974571253223391252) (lf 893027) (lf 893027))) (node (node (lf 1171471) (lf 112159246352389) (lf 8191327249606954909756) (lf 1171471)) (node (lf 105015240155303) (lf 918828887755554860) (lf 105015240155303) (lf 105015240155303)) (node (lf 51132458639373) (lf 846766896543399972) (lf 51132458639373) (lf 51132458639373)) (node (lf 958515) (lf 7674566195271317061658) (lf 958515) (lf 958515))) (node (node (lf 466969) (lf 837768495797583924) (lf 466969) (lf 466969)) (node (lf 846777897163571364) (lf 1135002771931185198) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 6107586627) (lf 7674638245168773726220) (lf 6107586627) (lf 6107586627)) (node (lf 114852565098911132447113276) (lf 1153012774809681952) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1335331) (lf 1144016568994218042) (lf 1335331) (lf 1335331)) (node (lf 12685107373) (lf 1035930175722176566) (lf 12685107373) (lf 12685107373)) (node (lf 8523604055) (lf 6789140487533087719438) (lf 8523604055) (lf 8523604055)) (node (lf 3227941) (lf 7674674287159932289060) (lf 3227941) (lf 3227941)))) (node (node (node (lf 598041) (lf 3359079) (lf 846777891189915704) (lf 598041)) (node (lf 11745452195) (lf 1135043454465704056) (lf 11745452195) (lf 11745452195)) (node (lf 1035937878814244998) (lf 981897974504931406) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1958059) (lf 1153012774004375572) (lf 1958059) (lf 1958059))) (node (node (lf 3288473615) (lf 927836090298646572) (lf 999903577189875774) (lf 3288473615)) (node (lf 62125695688749) (lf 1135001672419557420) (lf 62125695688749) (lf 62125695688749)) (node (lf 1695823) (lf 891816086956720188) (lf 1695823) (lf 1695823)) (node (lf 8389566517) (lf 7969786158045244817434) (lf 8389566517) (lf 8389566517))) (node (node (lf 3959644179) (lf 98963563118597) (lf 3959644179) (lf 3959644179)) (node (lf 66524279136281) (lf 98963563135028) (lf 66524279136281) (lf 66524279136281)) (node (lf 5973401683) (lf 1153025967607234572) (lf 5973401683) (lf 5973401683)) (node (lf 141304358887615) (lf 7969822190140798730272) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10773132750418941878276) (lf 1135019264605519877) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 8523341871) (lf 126450683002934) (lf 8523341871) (lf 8523341871)) (node (lf 17248690337) (lf 8191147080333092323342) (lf 17248690337) (lf 17248690337)) (node (lf 3375413) (lf 1153049058962374692) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1646761) (lf 3482023) (lf 7674737348549831868472) (lf 1646761)) (node (lf 90673421238059478307602444) (lf 783720900679024684) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14564270279) (lf 119854284357718) (lf 14564270279) (lf 14564270279)) (node (lf 16980484269) (lf 7231970434992514236436) (lf 16980484269) (lf 16980484269))) (node (node (lf 14027071633) (lf 1144008872412823596) (lf 7969930297422576746566) (lf 14027071633)) (node (lf 97318457376912) (lf 6862999539014284247086) (lf 97318457376912) (lf 97318457376912)) (node (lf 122609573945487) (lf 8190993956846249820172) (lf 122609573945487) (lf 122609573945487)) (node (lf 66527500640313) (lf 8191210137324945391642) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12684894357) (lf 8926183478) (lf 12684894357) (lf 12684894357)) (node (lf 94905178124558541550665770) (lf 918833287546896436) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16711884953) (lf 6493920524759159963662) (lf 16711884953) (lf 16711884953)) (node (lf 3260675) (lf 855771896305139744) (lf 3260675) (lf 3260675))) (node (node (lf 56628540137507) (lf 1135020364855738446) (lf 56628540137507) (lf 56628540137507)) (node (lf 17047216302) (lf 1144050653250650166) (lf 17047216302) (lf 17047216302)) (node (lf 15839297700) (lf 7969849201842958352398) (lf 15839297700) (lf 15839297700)) (node (lf 3350935) (lf 1153025969352065062) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3539277) (lf 1153022671488221232) (lf 1138823)) (node (lf 3825606697) (lf 119854284357637) (lf 3825606697) (lf 3825606697)) (node (lf 13624713411) (lf 9150566947541339553850) (lf 13624713411) (lf 13624713411)) (node (lf 66528037642313) (lf 140747018567694) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9887797105876965343236) (lf 3506557) (lf 1153025970828460092) (lf 9887797105876965343236)) (node (lf 1433647) (lf 1116987273641377836) (lf 1433647) (lf 1433647)) (node (lf 14698504387) (lf 9372081023002843512934) (lf 14698504387) (lf 14698504387)) (node (lf 62129856716849) (lf 8560262109091584475156) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1253525) (lf 95666572230702) (lf 1153049061915164752) (lf 1253525)) (node (lf 93091568025198314593337380) (lf 918829987267182638) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12396576851988690042896) (lf 7969714092754625363980) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1007707) (lf 7010501426313609642016) (lf 1007707) (lf 1007707))) (node (node (lf 778267) (lf 102260353220613) (lf 778267) (lf 778267)) (node (lf 4094124077) (lf 9371927873127721943092) (lf 4094124077) (lf 4094124077)) (node (lf 191321265094732) (lf 6789122473134578204686) (lf 191321265094732) (lf 191321265094732)) (node (lf 3178773) (lf 1153040262600785952) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1220741) (lf 3342681) (lf 8191291214212866113584) (lf 1220741)) (node (lf 3020251171) (lf 1135033558256893957) (lf 3020251171) (lf 3020251171)) (node (lf 1630279) (lf 1117004865827684428) (lf 1630279) (lf 1630279)) (node (lf 909411) (lf 7231844334202947633172) (lf 909411) (lf 909411))) (node (node (lf 5301985295) (lf 9060614149) (lf 140750105575484) (lf 5301985295)) (node (lf 131403519221903) (lf 9150503889449974857772) (lf 131403519221903) (lf 131403519221903)) (node (lf 100344827939107644646129676) (lf 828759095103651888) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 811059) (lf 8560009910810986151962) (lf 811059) (lf 811059))) (node (node (lf 5972893717) (lf 927840484519739397) (lf 5972893717) (lf 5972893717)) (node (lf 846777897163456660) (lf 9150620984139798331438) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1728659) (lf 1153018271025725452) (lf 1728659) (lf 1728659)) (node (lf 140754468946108) (lf 7305703374689027883040) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 11208532131) (lf 112159112216652) (lf 11208532131) (lf 11208532131)) (node (lf 16980091061) (lf 1144016568389681206) (lf 16980091061) (lf 16980091061)) (node (lf 17114587343) (lf 1153011674090078222) (lf 17114587343) (lf 17114587343)) (node (lf 3211559) (lf 7674701308757696561188) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1253511) (lf 3506535) (lf 7305766438277950718008) (lf 1253511)) (node (lf 12550758539) (lf 1144050653854679160) (lf 12550758539) (lf 12550758539)) (node (lf 4899528773) (lf 1135020364117229646) (lf 4899528773) (lf 4899528773)) (node (lf 1126030764565676202) (lf 7231916391796985692180) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 5435957261) (lf 1035922479140667397) (lf 1153049060707205182) (lf 5435957261)) (node (lf 3288703017) (lf 9150566939844758159404) (lf 3288703017) (lf 3288703017)) (node (lf 52232238784527) (lf 999902478013808700) (lf 52232238784527) (lf 52232238784527)) (node (lf 8121147479) (lf 1153018271965249562) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698111123) (lf 1116991672560844852) (lf 14698111123) (lf 14698111123)) (node (lf 8120639529) (lf 7527109350565335220276) (lf 8120639529) (lf 8120639529)) (node (lf 6376054855) (lf 1153030365653811212) (lf 6376054855) (lf 6376054855)) (node (lf 140203773386943) (lf 1153022670414479392) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 99517413499043) (lf 1144026464464650316) (lf 99517413499043) (lf 99517413499043)) (node (lf 69823216705591) (lf 139646433148982) (lf 69823216705591) (lf 69823216705591)) (node (lf 140752388227232) (lf 7305739393590442262542) (lf 140752388227232) (lf 140752388227232)) (node (lf 3522869) (lf 1153018272770555942) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1812045835) (lf 3391859) (lf 7969930289725995352120) (lf 1812045835)) (node (lf 103915460059277) (lf 810742494550982700) (lf 103915460059277) (lf 103915460059277)) (node (lf 15638012101) (lf 126451354222678) (lf 15638012101) (lf 15638012101)) (node (lf 8523751535) (lf 8560136008302017871892) (lf 8523751535) (lf 8523751535))) (node (node (lf 1812111379) (lf 95666571755566) (lf 1153035867104346182) (lf 1812111379)) (node (lf 3959857203) (lf 9150395804158429397038) (lf 3959857203) (lf 3959857203)) (node (lf 122609439662223) (lf 6493920523659648335884) (lf 122609439662223) (lf 122609439662223)) (node (lf 13872496542763149099064) (lf 8191246166121964421146) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 103364831690900) (lf 119855827861558) (lf 103364831690900) (lf 103364831690900)) (node (lf 94905178124557991190806554) (lf 927840485056823348) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 52233044189267) (lf 8191020979543525720078) (lf 52233044189267) (lf 52233044189267)) (node (lf 3514795) (lf 7305793446681575456800) (lf 3514795) (lf 3514795))) (node (node (lf 10847144912192706764834) (lf 119855693643862) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 4228325425) (lf 9150503897146556252218) (lf 4228325425) (lf 4228325425)) (node (lf 108203214782563847118798886) (lf 7674728318260832927758) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473729) (lf 8560226090190170095654) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 286725) (lf 3195205) (lf 1044926379995136038) (lf 286725)) (node (lf 1035920284480454790) (lf 9060614230) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 4094042145) (lf 927843785336537146) (lf 4094042145) (lf 4094042145)) (node (lf 135805189808295) (lf 8191246159524894654478) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10403029131) (lf 3408249) (lf 8191327247407931654200) (lf 10403029131)) (node (lf 130304007577741) (lf 8043591158634331406380) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302231115) (lf 1135043453861691478) (lf 5302231115) (lf 5302231115)) (node (lf 7449927727) (lf 7674728321559367811092) (lf 7449927727) (lf 7449927727))) (node (node (lf 945853788618653843) (lf 927837185984806917) (lf 8560289158177139441734) (lf 945853788618653843)) (node (lf 12148170899) (lf 981880382318624814) (lf 12148170899) (lf 12148170899)) (node (lf 8781650092566125297806) (lf 7969660049559096819724) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 141303956185305) (lf 1153035864151556122) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 2214813711) (lf 9060614198) (lf 2214813711) (lf 2214813711)) (node (lf 103916399583387) (lf 9371873829932193398836) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584816600607743361050) (lf 6493947546356924235790) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3227913) (lf 7969885240535582031904) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335435) (lf 3211601) (lf 7969849220534656024624) (lf 1335435)) (node (lf 12416524455) (lf 1117012563415990362) (lf 12416524455) (lf 12416524455)) (node (lf 11953832472922519257092) (lf 9298276008120105762874) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15638257865) (lf 6493947549655459119124) (lf 15638257865) (lf 15638257865))) (node (node (lf 13758472331) (lf 3441023) (lf 8560181066288524214332) (lf 13758472331)) (node (lf 34637770711055) (lf 837764094462738476) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535388921869) (lf 792711606386950158) (lf 44535388921869) (lf 44535388921869)) (node (lf 111225344864161882050265136) (lf 1153049057888632852) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 450579) (lf 1135002772669693998) (lf 140753058463836) (lf 450579)) (node (lf 103916265447603) (lf 927837188266770478) (lf 103916265447603) (lf 103916265447603)) (node (lf 14027448521) (lf 7231862344203410636812) (lf 14027448521) (lf 14027448521)) (node (lf 2056379) (lf 8560027928508030550048) (lf 2056379) (lf 2056379))) (node (node (lf 6375858191) (lf 102263641997370) (lf 6375858191) (lf 6375858191)) (node (lf 4094074925) (lf 9298276004821570879540) (lf 4094074925) (lf 4094074925)) (node (lf 69825364451415) (lf 7674566188674247294990) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326229) (lf 1153043561135718432) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1630343) (lf 3490139) (lf 999895880608481328) (lf 1630343)) (node (lf 3154468875) (lf 138546787516421) (lf 3154468875) (lf 3154468875)) (node (lf 56630687948871) (lf 9298140910026889052236) (lf 56630687948871) (lf 56630687948871)) (node (lf 614443) (lf 8560009907512451268628) (lf 614443) (lf 614443))) (node (node (lf 927820697673220230) (lf 783720902222528556) (lf 1153030369009254462) (lf 927820697673220230)) (node (lf 8781505959783715651750) (lf 9150512896649229615148) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306155323533) (lf 140749300523056) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023603) (lf 1153011674895384602) (lf 2023603) (lf 2023603))) (node (node (lf 12416393365) (lf 98965106901044) (lf 12416393365) (lf 12416393365)) (node (lf 1515577) (lf 9372080992216517935150) (lf 1515577) (lf 1515577)) (node (lf 14564237461) (lf 8191183108030599725068) (lf 14564237461) (lf 14564237461)) (node (lf 14093884496544902398014) (lf 8560081971703559094304) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12013887651) (lf 1035940073541779532) (lf 12013887651) (lf 12013887651)) (node (lf 4228341807) (lf 113255469662262) (lf 4228341807) (lf 4228341807)) (node (lf 14967054497) (lf 1153012773601722382) (lf 14967054497) (lf 14967054497)) (node (lf 3391789) (lf 1153030367264423972) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1384581) (lf 3457387) (lf 8560145035292481929272) (lf 1384581)) (node (lf 33538393350157) (lf 783720896786710572) (lf 33538393350157) (lf 33538393350157)) (node (lf 5973286981) (lf 9371927887421373104206) (lf 5973286981) (lf 5973286981)) (node (lf 8389501005) (lf 8191147083631627206676) (lf 8389501005) (lf 8389501005))) (node (node (lf 10805715087) (lf 1116987273641295877) (lf 8560226106682844512324) (lf 10805715087)) (node (lf 7583703057) (lf 9371981911925203976236) (lf 7583703057) (lf 7583703057)) (node (lf 100949364644900102929432590) (lf 140753058463843) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7986798679) (lf 8191183115727181119514) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805797013) (lf 1144013270325116980) (lf 10805797013) (lf 10805797013)) (node (lf 101716906541208) (lf 9150422829054728552500) (lf 101716906541208) (lf 101716906541208)) (node (lf 1549287205854838808) (lf 8560262104693537964044) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 9408965512754617893054) (lf 7969840204539308245024) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12148088997) (lf 1035941173053407310) (lf 12148088997) (lf 12148088997)) (node (lf 8523341879) (lf 126451354222646) (lf 8523341879) (lf 8523341879)) (node (lf 15906709701) (lf 1153022669206519822) (lf 15906709701) (lf 15906709701)) (node (lf 3309881) (lf 8560118003799113007142) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 548875) (lf 3342661) (lf 6936804530807277813808) (lf 548875)) (node (lf 2751782949) (lf 138546787303429) (lf 2751782949) (lf 2751782949)) (node (lf 1441185969645944864) (lf 981886979388653626) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 1108013067185733798) (lf 8191291195521168441358) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 11476787339) (lf 3187075) (lf 140749837140024) (lf 11476787339)) (node (lf 130304812884109) (lf 9297969755648862617644) (lf 130304812884109) (lf 130304812884109)) (node (lf 13893214411) (lf 1144034160576168026) (lf 13893214411) (lf 13893214411)) (node (lf 17114718439) (lf 8560181044298291658772) (lf 17114718439) (lf 17114718439))) (node (node (lf 10182836929063844724740) (lf 95666572017710) (lf 8560262142076933308496) (lf 10182836929063844724740)) (node (lf 1482805) (lf 1135002771930923054) (lf 1482805) (lf 1482805)) (node (lf 44535523156041) (lf 6493947545257412608012) (lf 44535523156041) (lf 44535523156041)) (node (lf 1153058410315186392) (lf 8560289133987883630618) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 516129) (lf 138547391594550) (lf 516129) (lf 516129)) (node (lf 9224227824150620029098) (lf 1116991671688151092) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610245001371) (lf 7305604285601620901902) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178765) (lf 7969930276531855818784) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597603) (lf 3424599) (lf 7674728336952530599984) (lf 1597603)) (node (lf 15637749925) (lf 1144034161046044762) (lf 15637749925) (lf 15637749925)) (node (lf 13758931139) (lf 8043708269816829296716) (lf 13758931139) (lf 13758931139)) (node (lf 16712016041) (lf 1153006176934510612) (lf 16712016041) (lf 16712016041))) (node (node (lf 112711552868493) (lf 98965106622469) (lf 8560226102284798001212) (lf 112711552868493)) (node (lf 91277957943849737030778894) (lf 9297996777246626889772) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 51132727140421) (lf 846758100450377748) (lf 51132727140421) (lf 51132727140421)) (node (lf 974965) (lf 7010483408616565243930) (lf 974965) (lf 974965))) (node (node (lf 1253401) (lf 98964972421172) (lf 1253401) (lf 1253401)) (node (lf 103916265447573) (lf 1035923578652639278) (lf 103916265447573) (lf 103916265447573)) (node (lf 941365585509941392) (lf 7674593209172499939340) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 14020088513050675347516) (lf 7231871362397781671968) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 270353) (lf 1135009369605242938) (lf 270353) (lf 270353)) (node (lf 103916399665325) (lf 927843783054671926) (lf 103916399665325) (lf 103916399665325)) (node (lf 8523604059) (lf 8560009904213916385294) (lf 8523604059) (lf 8523604059)) (node (lf 3522847) (lf 7674638258362913259556) (lf 3522847) (lf 3522847)))) (node (node (node (lf 204817) (lf 3342685) (lf 1153049059767681072) (lf 204817)) (node (lf 11611234467) (lf 139646903238768) (lf 11611234467) (lf 11611234467)) (node (lf 127007486173379) (lf 9298276018015710412876) (lf 127007486173379) (lf 127007486173379)) (node (lf 1941707) (lf 8560027921910960783380) (lf 1941707) (lf 1941707))) (node (node (lf 1187857) (lf 837764097616855084) (lf 8191327250706466537534) (lf 1187857)) (node (lf 8781505959233624260750) (lf 1035922479141011500) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1062963875027697804) (lf 1130517868027969592) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 137455463973042) (lf 6789194537325686030362) (lf 137455463973042) (lf 137455463973042))) (node (node (lf 14564139161) (lf 1035926877187244037) (lf 14564139161) (lf 14564139161)) (node (lf 3825655833) (lf 98961818304564) (lf 3825655833) (lf 3825655833)) (node (lf 14094467220) (lf 8560136003903971360780) (lf 14094467220) (lf 14094467220)) (node (lf 141304358953183) (lf 7231952427191074488352) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 10773096719422698307588) (lf 1117004865827602437) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 516151) (lf 1135020364117164086) (lf 516151) (lf 516151)) (node (lf 17248755921) (lf 7674638246268285353998) (lf 17248755921) (lf 17248755921)) (node (lf 3440943) (lf 1153035864822644772) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1646737) (lf 3408241) (lf 8191237175415384080440) (lf 1646737)) (node (lf 90673421184014633310388236) (lf 783720898934194220) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 7047159881) (lf 9298276019115222040654) (lf 7047159881) (lf 7047159881)) (node (lf 1941709) (lf 7674674278363839266836) (lf 1941709) (lf 1941709))) (node (node (lf 11879456909) (lf 1135001673158066220) (lf 140750642446404) (lf 11879456909)) (node (lf 97318457409704) (lf 9372062976718496792620) (lf 97318457409704) (lf 97318457409704)) (node (lf 122609573945543) (lf 6051171644292049518604) (lf 122609573945543) (lf 122609573945543)) (node (lf 16712130791) (lf 7674701303260138422298) (lf 16712130791) (lf 16712130791))) (node (node (lf 12684845205) (lf 112159246352438) (lf 12684845205) (lf 12684845205)) (node (lf 136351858360472) (lf 918833285802065972) (lf 136351858360472) (lf 136351858360472)) (node (lf 1777865) (lf 1153049057351761932) (lf 1777865) (lf 1777865)) (node (lf 141304291885304) (lf 7305766425083811184672) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 56628003282983) (lf 1117005966346223694) (lf 56628003282983) (lf 56628003282983)) (node (lf 139650796044462) (lf 138546787516470) (lf 139650796044462) (lf 139650796044462)) (node (lf 15839592644) (lf 1153024868229808142) (lf 15839592644) (lf 15839592644)) (node (lf 3473723) (lf 7305766428382346068006) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1138821) (lf 3391821) (lf 7969822198936891752496) (lf 1138821)) (node (lf 3288670245) (lf 139647037456470) (lf 3288670245) (lf 3288670245)) (node (lf 4765294659) (lf 1135009369000951866) (lf 4765294659) (lf 4765294659)) (node (lf 62129454243913) (lf 8560262105793049591822) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 7453250302387237781643) (lf 3416479) (lf 7674701321951836094524) (lf 7453250302387237781643)) (node (lf 8707709976289488486540) (lf 94563771793452) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13893198019) (lf 1135033558256975974) (lf 13893198019) (lf 13893198019)) (node (lf 17114718383) (lf 8560226080294565445652) (lf 17114718383) (lf 17114718383))) (node (node (lf 1220755) (lf 1035923580733145134) (lf 140751447752784) (lf 1220755)) (node (lf 33538661720085) (lf 9150422825756193669166) (lf 33538661720085) (lf 33538661720085)) (node (lf 62127843418185) (lf 6493974566855176880140) (lf 62127843418185) (lf 62127843418185)) (node (lf 1153058409375531192) (lf 6493992592248802672672) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 6375858209) (lf 139647037456438) (lf 6375858209) (lf 6375858209)) (node (lf 9224227823600260169882) (lf 981883682330198068) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1126020317460381850) (lf 1153006176531857422) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3293453) (lf 1153035864554209312) (lf 3293453) (lf 3293453)))) (node (node (node (lf 303109) (lf 3227993) (lf 7674737344151785357360) (lf 303109)) (node (lf 8560118009301034123428) (lf 126452897808486) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13758963909) (lf 981896874993303628) (lf 13758963909) (lf 13758963909)) (node (lf 1007725) (lf 6789122476433113088020) (lf 1007725) (lf 1007725))) (node (node (lf 3154255887) (lf 9060401157) (lf 8560262131081817030716) (lf 3154255887)) (node (lf 97318524477583) (lf 8043699245025388494892) (lf 97318524477583) (lf 97318524477583)) (node (lf 59928551661581) (lf 846767996055027750) (lf 59928551661581) (lf 59928551661581)) (node (lf 974947) (lf 7969714100451206758426) (lf 974947) (lf 974947))) (node (node (lf 729113) (lf 918833285130780677) (lf 729113) (lf 729113)) (node (lf 846777897163571348) (lf 981880383795314734) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 6107586579) (lf 7969786150348663422988) (lf 6107586579) (lf 6107586579)) (node (lf 141304224653501) (lf 6789194540624220913696) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 2617548835) (lf 927853678659469317) (lf 2617548835) (lf 2617548835)) (node (lf 16980091067) (lf 102262098051126) (lf 16980091067) (lf 16980091067)) (node (lf 8523604047) (lf 7010501416418004992014) (lf 8523604047) (lf 8523604047)) (node (lf 3260709) (lf 8560118002699601379364) (lf 3260709) (lf 3260709)))) (node (node (node (lf 598057) (lf 3408231) (lf 8191201146618365050936) (lf 598057)) (node (lf 12550791339) (lf 1135043454599921784) (lf 12550791339) (lf 12550791339)) (node (lf 1035941177416278150) (lf 1035941170838683726) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2056395) (lf 6789194534027151147028) (lf 2056395) (lf 2056395))) (node (node (lf 5435957263) (lf 94567060389932) (lf 140750239793214) (lf 5435957263)) (node (lf 3288719401) (lf 1144008871808516140) (lf 3288719401) (lf 3288719401)) (node (lf 44535523139599) (lf 936852083230507068) (lf 44535523139599) (lf 44535523139599)) (node (lf 2023543) (lf 792718202986954778) (lf 2023543) (lf 2023543))) (node (node (lf 6107127819) (lf 98964972896308) (lf 6107127819) (lf 6107127819)) (node (lf 3825639465) (lf 1116991671687888948) (lf 3825639465) (lf 3825639465)) (node (lf 52232775721031) (lf 1153029266142167052) (lf 52232775721031) (lf 52232775721031)) (node (lf 141304358756543) (lf 828750298540867616) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 95119098552483) (lf 1135019265209892940) (lf 95119098552483) (lf 95119098552483)) (node (lf 1040447) (lf 7516897334) (lf 1040447) (lf 1040447)) (node (lf 140752388292816) (lf 8560081961807954444302) (lf 140752388292816) (lf 140752388292816)) (node (lf 3391797) (lf 6789194543922755797030) (lf 3391797) (lf 3391797)))) (node (node (node (lf 7379454317793767374980) (lf 3506545) (lf 7969885253729721565240) (lf 7379454317793767374980)) (node (lf 97318390292621) (lf 9150368781461153497132) (lf 97318390292621) (lf 97318390292621)) (node (lf 15638012103) (lf 1117012562409111638) (lf 15638012103) (lf 15638012103)) (node (lf 15906480301) (lf 7305757411287486660628) (lf 15906480301) (lf 15906480301))) (node (node (lf 14027202705) (lf 810743599364210734) (lf 936857580318883910) (lf 14027202705)) (node (lf 97318323159184) (lf 810743596210094126) (lf 97318323159184) (lf 97318323159184)) (node (lf 131405666967695) (lf 1152999579327774732) (lf 131405666967695) (lf 131405666967695)) (node (lf 13872496543863466164312) (lf 8560145018799807512602) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12684894349) (lf 9060401206) (lf 12684894349) (lf 12684894349)) (node (lf 94905178124558541550665754) (lf 9150503893848021368884) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711885001) (lf 7010429358823966933006) (lf 16711885001) (lf 16711885001)) (node (lf 3293443) (lf 8191210140623480274976) (lf 3293443) (lf 3293443))) (node (node (lf 56628540203047) (lf 1144027563506122757) (lf 56628540203047) (lf 56628540203047)) (node (lf 4228358201) (lf 1144052852273938486) (lf 4228358201) (lf 4228358201)) (node (lf 1892455) (lf 8191210130727875624974) (lf 1892455) (lf 1892455)) (node (lf 3375425) (lf 8191246172719034187814) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204359) (lf 3408207) (lf 7010609521500759752752) (lf 1204359)) (node (lf 7046832169) (lf 119855693824090) (lf 7046832169) (lf 7046832169)) (node (lf 13624729795) (lf 9298140900131284402234) (lf 13624729795) (lf 13624729795)) (node (lf 66528037642281) (lf 8560289127390813863950) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9887797121270128132100) (lf 3539325) (lf 8191237177614407335996) (lf 9887797121270128132100)) (node (lf 26941189349415) (lf 1135001672419295276) (lf 26941189349415) (lf 26941189349415)) (node (lf 14698504331) (lf 1135043453861691504) (lf 14698504331) (lf 14698504331)) (node (lf 62129722499121) (lf 1153040261795479572) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12147957909) (lf 1116988374025961518) (lf 999917870841036888) (lf 12147957909)) (node (lf 93091568025198314593337364) (lf 918829989012013102) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12396716465226540187664) (lf 8191075021639542636556) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1007675) (lf 7231862355198526914592) (lf 1007675) (lf 1007675))) (node (node (lf 6375563279) (lf 102263641784378) (lf 6375563279) (lf 6375563279)) (node (lf 8389107771) (lf 1035926877858742324) (lf 8389107771) (lf 8389107771)) (node (lf 191323345494106) (lf 6936696425724523053070) (lf 191323345494106) (lf 191323345494106)) (node (lf 3195157) (lf 999887084515459104) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1351813) (lf 3359067) (lf 8560226095687728234544) (lf 1351813)) (node (lf 3959791659) (lf 1135033558861054054) (lf 3959791659) (lf 3959791659)) (node (lf 47834058006599) (lf 1135019264605601868) (lf 47834058006599) (lf 47834058006599)) (node (lf 909387) (lf 7305631310497920057364) (lf 909387) (lf 909387))) (node (node (lf 9961593105863934074890) (lf 136348502523909) (lf 8560289152679581302844) (lf 9961593105863934074890)) (node (lf 105015105904783) (lf 9298077842039919706156) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912724082829) (lf 846773493613166640) (lf 114912724082829) (lf 114912724082829)) (node (lf 679987) (lf 1153009475872096282) (lf 679987) (lf 679987))) (node (node (lf 3825475609) (lf 927840488210939956) (lf 3825475609) (lf 3825475609)) (node (lf 4228325431) (lf 9298194936729743179822) (lf 4228325431) (lf 4228325431)) (node (lf 14698569923) (lf 7010591487311040937996) (lf 14698569923) (lf 14698569923)) (node (lf 139105000063164) (lf 7674638256163890004000) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 11476967587) (lf 981896874993221637) (lf 11476967587) (lf 11476967587)) (node (lf 16980091053) (lf 112155958018102) (lf 16980091053) (lf 16980091053)) (node (lf 140202699612367) (lf 6789149494732342476814) (lf 140202699612367) (lf 140202699612367)) (node (lf 3227943) (lf 8560145024297365651492) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1384583) (lf 3539303) (lf 7674701319752812838968) (lf 1384583)) (node (lf 1417261) (lf 1144052852273938437) (lf 1417261) (lf 1417261)) (node (lf 5436416071) (lf 1144027563506188366) (lf 5436416071) (lf 5436416071)) (node (lf 1941613) (lf 7305703368091958116372) (lf 1941613) (lf 1941613))) (node (node (lf 3288604689) (lf 1035922481355735084) (lf 7674737355146901635140) (lf 3288604689)) (node (lf 62125695672361) (lf 9298140892434703007788) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232104501263) (lf 1044938474623098940) (lf 52232104501263) (lf 52232104501263)) (node (lf 8121147447) (lf 6936804518712649908250) (lf 8121147447) (lf 8121147447))) (node (node (lf 12550627467) (lf 1135006070465789957) (lf 12550627467) (lf 12550627467)) (node (lf 8120639513) (lf 7600896326860307644468) (lf 8120639513) (lf 8120639513)) (node (lf 103367511432038939215151174) (lf 7969930265536739541004) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9445881521099734106334) (lf 7010609512704666730528) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 11611185315) (lf 1144026464598868044) (lf 11611185315) (lf 11611185315)) (node (lf 4228341807) (lf 119854284357686) (lf 4228341807) (lf 4228341807)) (node (lf 140751985574048) (lf 7674674275065304383502) (lf 140751985574048) (lf 140751985574048)) (node (lf 3408183) (lf 6936804525309719674918) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2885787659) (lf 3424627) (lf 936849883737489464) (lf 2885787659)) (node (lf 103915728511141) (lf 6862999537914772619308) (lf 103915728511141) (lf 103915728511141)) (node (lf 14564335817) (lf 1135033558256894038) (lf 14564335817) (lf 14564335817)) (node (lf 7584211023) (lf 1153024868632461332) (lf 7584211023) (lf 7584211023))) (node (node (lf 221203) (lf 837765197128482862) (lf 8191327255104513048646) (lf 221203)) (node (lf 3959873587) (lf 9297969756748374245422) (lf 3959873587) (lf 3959873587)) (node (lf 131406606491791) (lf 6789068428839538032652) (lf 131406606491791) (lf 131406606491791)) (node (lf 141303956299993) (lf 1153030366593335322) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 103364831690892) (lf 126450682740741) (lf 103364831690892) (lf 103364831690892)) (node (lf 105016045559987) (lf 8043708256622689763380) (lf 105016045559987) (lf 105016045559987)) (node (lf 52233044189211) (lf 8559955861018387841038) (lf 52233044189211) (lf 52233044189211)) (node (lf 3547567) (lf 7674728328156437577760) (lf 3547567) (lf 3547567))) (node (node (lf 10847144912193109426215) (lf 119855827861590) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 4228325409) (lf 9298077849736501100602) (lf 4228325409) (lf 4228325409)) (node (lf 108203214782563297027211302) (lf 8191237152325639897102) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3522881) (lf 1153035864956862502) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 548869) (lf 3227973) (lf 140748629180454) (lf 548869)) (node (lf 1035923583082487942) (lf 136347495612421) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 3825606689) (lf 9150512904345811009594) (lf 3825606689) (lf 3825606689)) (node (lf 1108016365787996358) (lf 8560181040999756775438) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 11476770955) (lf 3424633) (lf 1153040264211398712) (lf 11476770955)) (node (lf 103915460010125) (lf 8486313016404165951532) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107537483) (lf 1144050653250650198) (lf 6107537483) (lf 6107537483)) (node (lf 8523735119) (lf 7674737328758622568468) (lf 8523735119) (lf 8523735119))) (node (node (lf 1220629) (lf 927837189676056622) (lf 1153043563685855302) (lf 1220629)) (node (lf 12550824099) (lf 1035923578652377134) (lf 12550824099) (lf 12550824099)) (node (lf 8781650092566125265038) (lf 8191020978444014092300) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 141303956185273) (lf 8560262112390119358490) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 4228128795) (lf 136348368306230) (lf 4228128795) (lf 4228128795)) (node (lf 105015911276715) (lf 981883680853770292) (lf 105015911276715) (lf 105015911276715)) (node (lf 104576584825607806998102042) (lf 6789095451536813932558) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3260681) (lf 8191246169420499304480) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597579) (lf 3244369) (lf 8191210149419573297200) (lf 1597579)) (node (lf 15637749927) (lf 1135026961187028997) (lf 15637749927) (lf 15637749927)) (node (lf 1459205866317692932) (lf 9372062984415078187066) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 15638257833) (lf 7674539170375017906196) (lf 15638257833) (lf 15638257833))) (node (node (lf 112711552835723) (lf 3473791) (lf 1153030368875036732) (lf 112711552835723)) (node (lf 91277957943850287122169894) (lf 8043618180232095678508) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 51132458688581) (lf 846754801915494414) (lf 51132458688581) (lf 51132458688581)) (node (lf 13577312605488510795824) (lf 6493974574551758274586) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 712723) (lf 1144009971790233646) (lf 1153049062854688862) (lf 712723)) (node (lf 101716973740197) (lf 9150512897748741242926) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027448465) (lf 7674584201973245181964) (lf 14027448465) (lf 14027448465)) (node (lf 2072701) (lf 1153011675298037792) (lf 2072701) (lf 2072701))) (node (node (lf 10551960982613844508686) (lf 1116994970222804997) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 8389107765) (lf 9372062981116543303732) (lf 8389107765) (lf 8389107765)) (node (lf 6376087639) (lf 7969714093854136991758) (lf 6376087639) (lf 6376087639)) (node (lf 3162391) (lf 1153049058693939232) (lf 3162391) (lf 3162391)))) (node (node (node (lf 204805) (lf 3539291) (lf 140749300269104) (lf 204805)) (node (lf 3959775267) (lf 138547391594608) (lf 3959775267) (lf 3959775267)) (node (lf 12027664488512367419458) (lf 9371927886321861476428) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 109412288176133264657432618) (lf 1153009475469443092) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 7600842263877932630150) (lf 810742494416699397) (lf 7969930293024530235454) (lf 7600842263877932630150)) (node (lf 8781442908838841073806) (lf 9298086849239174463532) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130305886822541) (lf 140754334122032) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056403) (lf 7305658335394219212826) (lf 2056403) (lf 2056403))) (node (node (lf 14563877013) (lf 981883680853491717) (lf 14563877013) (lf 14563877013)) (node (lf 3825655861) (lf 837768490630168628) (lf 3825655861) (lf 3825655861)) (node (lf 14497235140) (lf 8560117989505461846028) (lf 14497235140) (lf 14497235140)) (node (lf 14093884496544365527102) (lf 1153018272367902752) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 801734203301724323) (lf 112157702848517) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 516155) (lf 981897974504865846) (lf 516155) (lf 516155)) (node (lf 17248805073) (lf 6789194530728616263694) (lf 17248805073) (lf 17248805073)) (node (lf 3457325) (lf 7969930278730879074340) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1646725) (lf 3539307) (lf 1153025970560024632) (lf 1646725)) (node (lf 33538124849165) (lf 6862972516317008347180) (lf 33538124849165) (lf 33538124849165)) (node (lf 7047028805) (lf 1035941171509903438) (lf 7047028805) (lf 7047028805)) (node (lf 8389500973) (lf 8560081965106489327636) (lf 8389500973) (lf 8389500973))) (node (node (lf 11879456911) (lf 1116987274648551468) (lf 1153035866970128452) (lf 11879456911)) (node (lf 97318524526761) (lf 1135001672419770412) (lf 97318524526761) (lf 97318524526761)) (node (lf 100949364644899552838074382) (lf 140754334580840) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7986798647) (lf 8560117997202043240474) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805797005) (lf 1144013270459334708) (lf 10805797005) (lf 10805797005)) (node (lf 136351858458792) (lf 9297996781644673400884) (lf 136351858458792) (lf 136351858458792)) (node (lf 12691900403601495359512) (lf 1153040261258608652) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 17249067261) (lf 8191201133424225517600) (lf 17249067261) (lf 17249067261))) (node (node (lf 12148121765) (lf 113258624057422) (lf 12148121765) (lf 12148121765)) (node (lf 8523341871) (lf 1117019159478976566) (lf 8523341871) (lf 8523341871)) (node (lf 15906709669) (lf 7010609502809062080526) (lf 15906709669) (lf 15906709669)) (node (lf 3359035) (lf 1153022670817132582) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 286739) (lf 3162439) (lf 7010591507102250238000) (lf 286739)) (node (lf 3288670247) (lf 138547391594582) (lf 3288670247) (lf 3288670247)) (node (lf 1441185969377509408) (lf 1035930175722405946) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1108016365720617126) (lf 8560226076996030562318) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 13624270987) (lf 3219847) (lf 8560289150480558047288) (lf 13624270987)) (node (lf 6936768500368374268044) (lf 9371756731943835041836) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13758980291) (lf 9372063002007264231514) (lf 13758980291) (lf 13758980291)) (node (lf 16040911055) (lf 1153030366190682132) (lf 16040911055) (lf 16040911055))) (node (node (lf 1243022085866012676) (lf 981880385204600878) (lf 1153040265822011472) (lf 1243022085866012676)) (node (lf 33538930286629) (lf 1144009971319881774) (lf 33538930286629) (lf 33538930286629)) (node (lf 62127843434573) (lf 8191048000041778364428) (lf 62127843434573) (lf 62127843434573)) (node (lf 1153058410315186360) (lf 1153043560733065242) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 778273) (lf 138547525812278) (lf 778273) (lf 778273)) (node (lf 9224227824150620029082) (lf 1135006070466068532) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1126021967331868874) (lf 7674539167076483022862) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3195149) (lf 936836689597956128) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7158066364012550996100) (lf 3490135) (lf 8191237171017337569328) (lf 7158066364012550996100)) (node (lf 12416589993) (lf 1144034161180262490) (lf 12416589993) (lf 12416589993)) (node (lf 13758931139) (lf 927853680941187148) (lf 13758931139) (lf 13758931139)) (node (lf 1117020816129196200) (lf 6051252713483388846100) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 13758734477) (lf 9060139013) (lf 1153035866433257532) (lf 13758734477)) (node (lf 105015240155307) (lf 9371783753541599313964) (lf 105015240155307) (lf 105015240155307)) (node (lf 44535388872717) (lf 846761398985261082) (lf 44535388872717) (lf 44535388872717)) (node (lf 958563) (lf 7231844337501482516506) (lf 958563) (lf 958563))) (node (node (lf 204821) (lf 98965106638900) (lf 204821) (lf 204821)) (node (lf 101716973625493) (lf 95665028513838) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728595) (lf 8560036924712169029644) (lf 1728595) (lf 1728595)) (node (lf 14020088513050675216444) (lf 7674593220167616217120) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1319065) (lf 1135009369739460666) (lf 1319065) (lf 1319065)) (node (lf 12685107381) (lf 102260353220662) (lf 12685107381) (lf 12685107381)) (node (lf 69825364418639) (lf 1153009475066789902) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178789) (lf 1153018272636338212) (lf 3178789) (lf 3178789)))) (node (node (node (lf 335889) (lf 3318163) (lf 7010609525898806263864) (lf 335889)) (node (lf 12550774955) (lf 139647037456496) (lf 12550774955) (lf 12550774955)) (node (lf 927851487757353094) (lf 9372062994310682837068) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1941675) (lf 1153011674492731412) (lf 1941675) (lf 1941675))) (node (node (lf 1140973581) (lf 837764097751072812) (lf 8560262132181328658494) (lf 1140973581)) (node (lf 1450033) (lf 94565516886060) (lf 1450033) (lf 1450033)) (node (lf 1062962225558880396) (lf 855787289937690684) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8389599349) (lf 7010555466210603302938) (lf 8389599349) (lf 8389599349))) (node (node (lf 972878685320454292) (lf 1035926879268028468) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 8120639543) (lf 981883680853508148) (lf 8120639543) (lf 8120639543)) (node (lf 14497120404) (lf 1153024868095590412) (lf 14497120404) (lf 14497120404)) (node (lf 141304358953151) (lf 7305739403486046912544) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 10773132748219717271556) (lf 1117004866700378188) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 8523341879) (lf 1144027563506122806) (lf 8523341879) (lf 8523341879)) (node (lf 14564335777) (lf 7969786151448175050766) (lf 14564335777) (lf 14564335777)) (node (lf 3457327) (lf 140748494962724) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1384601) (lf 3441009) (lf 8560172056890246201400) (lf 1384601)) (node (lf 90673421238059478307651596) (lf 8043564137036567134252) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13490512069) (lf 9372062995410194464846) (lf 13490512069) (lf 13490512069)) (node (lf 1941677) (lf 8560117993903508357140) (lf 1941677) (lf 1941677))) (node (node (lf 14026940557) (lf 1144008871808172037) (lf 1153043563551637572) (lf 14026940557)) (node (lf 797232803100295312) (lf 9372080991117006307372) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 131405666967751) (lf 6493893502061884063756) (lf 131405666967751) (lf 131405666967751)) (node (lf 17114783975) (lf 7969849208440028119066) (lf 17114783975) (lf 17114783975))) (node (node (lf 12684845197) (lf 113254932594693) (lf 12684845197) (lf 12684845197)) (node (lf 1116994424494424216) (lf 8043699249423435006004) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 2040025) (lf 5682263785514463297550) (lf 2040025) (lf 2040025)) (node (lf 3162371) (lf 7674701306558673305632) (lf 3162371) (lf 3162371))) (node (node (lf 56628540153895) (lf 1135020364117164037) (lf 56628540153895) (lf 56628540153895)) (node (lf 17047216314) (lf 139646433361974) (lf 17047216314) (lf 17047216314)) (node (lf 15839592612) (lf 7305766415188206534670) (lf 15839592612) (lf 15839592612)) (node (lf 3506491) (lf 7674701309857208188966) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204357) (lf 3457357) (lf 8191183127821809025072) (lf 1204357)) (node (lf 3825541157) (lf 1035947767908483077) (lf 3825541157) (lf 3825541157)) (node (lf 97322144410151951708749891) (lf 1144016568389910586) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 66527500755017) (lf 1153040261392826382) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1155085) (lf 3441021) (lf 8191210156016643063868) (lf 1155085)) (node (lf 8707709974640019669132) (lf 981879282806997036) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698537163) (lf 1144040757645934694) (lf 14698537163) (lf 14698537163)) (node (lf 16040714415) (lf 1153035863748902932) (lf 16040714415) (lf 16040714415))) (node (node (lf 12147925139) (lf 1035923580867362862) (lf 8560289163674697580624) (lf 12147925139)) (node (lf 64324987297813) (lf 9297996778346138517550) (lf 64324987297813) (lf 64324987297813)) (node (lf 62127843418129) (lf 6789122472035066576908) (lf 62127843418129) (lf 62127843418129)) (node (lf 1024123) (lf 6789140497428692369440) (lf 1024123) (lf 1024123))) (node (node (lf 221199) (lf 918836587491065914) (lf 221199) (lf 221199)) (node (lf 1548349) (lf 9150566944242804670516) (lf 1548349) (lf 1548349)) (node (lf 9224371956382669815962) (lf 6051252710184853962766) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326221) (lf 8191327234213792120864) (lf 3326221) (lf 3326221)))) (node (node (node (lf 565253) (lf 3277145) (lf 8191246178216592326704) (lf 565253)) (node (lf 1400875) (lf 1117019159478976517) (lf 1400875) (lf 1400875)) (node (lf 1646789) (lf 1035940071327055948) (lf 1646789) (lf 1646789)) (node (lf 893003) (lf 6936696429023057936404) (lf 893003) (lf 893003))) (node (node (lf 5301739535) (lf 119855827861509) (lf 1153040264479834172) (lf 5301739535)) (node (lf 105015240155279) (lf 8486421102795223040044) (lf 105015240155279) (lf 105015240155279)) (node (lf 100344827939109294114947140) (lf 936839988602601510) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 974931) (lf 720660608948895770) (lf 974931) (lf 974931))) (node (node (lf 2214797333) (lf 918833288956182580) (lf 2214797333) (lf 2214797333)) (node (lf 828761849185206420) (lf 9150566940944269787182) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1794259) (lf 8191147079233580695564) (lf 1794259) (lf 1794259)) (node (lf 140754468946156) (lf 6936768493214165762080) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 2886000675) (lf 927853682484691020) (lf 2886000675) (lf 2886000675)) (node (lf 12685058221) (lf 1116994970222805046) (lf 12685058221) (lf 12685058221)) (node (lf 14967070927) (lf 7674584203072756809742) (lf 14967070927) (lf 14967070927)) (node (lf 3309861) (lf 1153022670682914852) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9740205152083657228292) (lf 3424615) (lf 8560136028093227171896) (lf 9740205152083657228292)) (node (lf 11745452171) (lf 1144050653250650117) (lf 11745452171) (lf 11745452171)) (node (lf 1035941177349128326) (lf 113257214558286) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2056363) (lf 6936768486617095995412) (lf 2056363) (lf 2056363))) (node (node (lf 2214731789) (lf 981879282806915077) (lf 8560289153779092930622) (lf 2214731789)) (node (lf 3288719377) (lf 8486484153190006341676) (lf 3288719377) (lf 3288719377)) (node (lf 52232238784583) (lf 972880880249536572) (lf 52232238784583) (lf 52232238784583)) (node (lf 8523817079) (lf 8191147086930162090010) (lf 8523817079) (lf 8523817079))) (node (node (lf 6107389979) (lf 98965107114036) (lf 6107389979) (lf 6107389979)) (node (lf 3825639449) (lf 1135006070465806388) (lf 3825639449) (lf 3825639449)) (node (lf 6376071255) (lf 8191246158425383026700) (lf 6376071255) (lf 6376071255)) (node (lf 140204310388927) (lf 8191183119025716002848) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 99517145063587) (lf 1135019265344110668) (lf 99517145063587) (lf 99517145063587)) (node (lf 34638576148527) (lf 136347495612470) (lf 34638576148527) (lf 34638576148527)) (node (lf 122060287901856) (lf 1153018271159943182) (lf 122060287901856) (lf 122060287901856)) (node (lf 3424565) (lf 6936768496512700645414) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1138699) (lf 3539313) (lf 8191246182614638837816) (lf 1138699)) (node (lf 103915460059301) (lf 9297942734051098345516) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027399365) (lf 1135026961187029078) (lf 14027399365) (lf 14027399365)) (node (lf 1957999) (lf 7674692292762348781588) (lf 1957999) (lf 1957999))) (node (node (lf 7674638256168252850316) (lf 810743599498428462) (lf 8191291226307494019142) (lf 7674638256168252850316)) (node (lf 1466419) (lf 8043591159733843034158) (lf 1466419) (lf 1466419)) (node (lf 122609439695047) (lf 5903624713299868942348) (lf 122609439695047) (lf 122609439695047)) (node (lf 13872496543863466164280) (lf 1153025968546758682) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12684796045) (lf 119852807667717) (lf 12684796045) (lf 12684796045)) (node (lf 94905178124558541550600218) (lf 9298077846437966217268) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16711884953) (lf 7674512145478718750734) (lf 16711884953) (lf 16711884953)) (node (lf 3416479) (lf 8560145022098342395936) (lf 3416479) (lf 3416479))) (node (node (lf 10846928735012546469922) (lf 1144027564110495822) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 4228358193) (lf 918836584336949306) (lf 4228358193) (lf 4228358193)) (node (lf 57731273252903) (lf 1153025967741452302) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408193) (lf 1153030367398641702) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335431) (lf 3440975) (lf 8191201142220318539824) (lf 1335431)) (node (lf 7046897705) (lf 119855828041818) (lf 7046897705) (lf 7046897705)) (node (lf 14161600707) (lf 9371927876426256826426) (lf 14161600707) (lf 14161600707)) (node (lf 13282196222757367775272) (lf 1153043559927758862) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 9887797121270329483268) (lf 3359103) (lf 1153029269363392572) (lf 9887797121270329483268)) (node (lf 26941189349391) (lf 1144008871808253996) (lf 26941189349391) (lf 26941189349391)) (node (lf 8043708269824413548682) (lf 1144052852273938544) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129454063665) (lf 1044916484390486036) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1482901) (lf 1116988374160179246) (lf 1153043564893814872) (lf 1482901)) (node (lf 93091568007182266614972436) (lf 9298077843139431333934) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12396716465226405969936) (lf 8560009903114404757516) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2072827) (lf 7305649331493499338784) (lf 2072827) (lf 2072827))) (node (node (lf 516111) (lf 981886979388424197) (lf 516111) (lf 516111)) (node (lf 33539064504365) (lf 9298194940028278063156) (lf 33539064504365) (lf 33539064504365)) (node (lf 191323345494092) (lf 7010483402019495477262) (lf 191323345494092) (lf 191323345494092)) (node (lf 3227925) (lf 1044923081460252704) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1613957) (lf 3391835) (lf 1153035865627951152) (lf 1613957)) (node (lf 3020251147) (lf 1135033558995271782) (lf 3020251147) (lf 3020251147)) (node (lf 56630151028807) (lf 1144026463994560588) (lf 56630151028807) (lf 56630151028807)) (node (lf 909355) (lf 7674566191972782178324) (lf 909355) (lf 909355))) (node (node (lf 113811198713999) (lf 138547525812229) (lf 1153043563014766652) (lf 113811198713999)) (node (lf 105015105872015) (lf 9371864818334892130348) (lf 105015105872015) (lf 105015105872015)) (node (lf 112713566560397) (lf 936845486160740400) (lf 112713566560397) (lf 112713566560397)) (node (lf 111830139851395718072385586) (lf 6493992588950267789338) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5972959257) (lf 927840488345157684) (lf 5972959257) (lf 5972959257)) (node (lf 3825655847) (lf 1135002771931398190) (lf 3825655847) (lf 3825655847)) (node (lf 14698569875) (lf 7231952416195958210572) (lf 14698569875) (lf 14698569875)) (node (lf 2089087) (lf 7969786161343779700768) (lf 2089087) (lf 2089087))) (node (node (lf 12013838499) (lf 981896877879017548) (lf 12013838499) (lf 12013838499)) (node (lf 1135011022429913260) (lf 112157702848566) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 139652943790286) (lf 7010510423617259749390) (lf 139652943790286) (lf 139652943790286)) (node (lf 3309863) (lf 1153025969217847332) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1646727) (lf 3309929) (lf 7969849224932702535736) (lf 1646727)) (node (lf 33538124898317) (lf 1144052852743716988) (lf 33538124898317) (lf 33538124898317)) (node (lf 5973286983) (lf 981897975981359182) (lf 5973286983) (lf 5973286983)) (node (lf 8389533805) (lf 7674638249566820237332) (lf 8389533805) (lf 8389533805))) (node (node (lf 5436088337) (lf 94565516541957) (lf 8191246189211708604484) (lf 5436088337)) (node (lf 7583703085) (lf 9371927868729675431980) (lf 7583703085) (lf 7583703085)) (node (lf 100949364644900102929465414) (lf 140754334220348) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8523800679) (lf 7010591495007622332442) (lf 8523800679) (lf 8523800679))) (node (node (lf 14698111115) (lf 1135006071070359604) (lf 14698111115) (lf 14698111115)) (node (lf 94300641405253634983526424) (lf 837768492509249588) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1777753) (lf 8191291194421656813580) (lf 1777753) (lf 1777753)) (node (lf 9445881521099734106302) (lf 7231970441589584003104) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12148056227) (lf 113258758062158) (lf 12148056227) (lf 12148056227)) (node (lf 69823216705583) (lf 1117012562409111606) (lf 69823216705583) (lf 69823216705583)) (node (lf 843875) (lf 828740402936217614) (lf 843875) (lf 843875)) (node (lf 3424567) (lf 7010591501604692099110) (lf 3424567) (lf 3424567)))) (node (node (node (lf 5033271307) (lf 3539315) (lf 8191291218610912624696) (lf 5033271307)) (node (lf 97318390243469) (lf 7527082324569524437036) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638077641) (lf 136347495825494) (lf 15638077641) (lf 15638077641)) (node (lf 7584210991) (lf 8191210134026410508308) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403094675) (lf 837765197262700590) (lf 8560262136579375169606) (lf 10403094675)) (node (lf 3959840803) (lf 837765192095285294) (lf 3959840803) (lf 3959840803)) (node (lf 8781650092566125297862) (lf 7231790286609372577804) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 141303956299961) (lf 7969930273233320935450) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 103364428988556) (lf 126452897726518) (lf 103364428988556) (lf 103364428988556)) (node (lf 105016045559979) (lf 927840486801653812) (lf 105016045559979) (lf 105016045559979)) (node (lf 104576584825608357357961290) (lf 1153002877996924942) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3383707) (lf 8560172043696106668064) (lf 3383707) (lf 3383707))) (node (node (lf 127005338427555) (lf 126452897726550) (lf 127005338427555) (lf 127005338427555)) (node (lf 4228259873) (lf 9371864826031473524794) (lf 4228259873) (lf 4228259873)) (node (lf 131407277777095) (lf 1153029266276384782) (lf 131407277777095) (lf 131407277777095)) (node (lf 3547567) (lf 8560262118987189125158) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155659) (lf 3260741) (lf 1153043561538371622) (lf 155659)) (node (lf 1035923583015338118) (lf 136348368306262) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1441185969646010416) (lf 9298086856935755857978) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1108016365787996326) (lf 1153030365788028942) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 13624254603) (lf 3449251) (lf 999900278654992440) (lf 13624254603)) (node (lf 130304812884133) (lf 810742498443296812) (lf 130304812884133) (lf 130304812884133)) (node (lf 6107553867) (lf 1144052852273938518) (lf 6107553867) (lf 6107553867)) (node (lf 8523735087) (lf 7969885233938512265236) (lf 8523735087) (lf 8523735087))) (node (node (lf 10182836929063844724740) (lf 927837189810274350) (lf 1153049061244076102) (lf 10182836929063844724740)) (node (lf 12550824083) (lf 95665028251694) (lf 12550824083) (lf 12550824083)) (node (lf 8781650092016033906830) (lf 8559955859918876213260) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 141303956054201) (lf 1153040262198132762) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 6375612443) (lf 136348502523958) (lf 6375612443) (lf 6375612443)) (node (lf 105015911276699) (lf 1035926877187522612) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245066955) (lf 7010456380421731205134) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293449) (lf 8560181050895361425440) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335443) (lf 3260753) (lf 8560145030894435418160) (lf 1335443)) (node (lf 11879653541) (lf 1135026961791287386) (lf 11879653541) (lf 11879653541)) (node (lf 1459208065542299652) (lf 9372080998813587701818) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 136904835915977) (lf 8191048004439824875540) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11611021453) (lf 3506559) (lf 7969930291925018607676) (lf 11611021453)) (node (lf 91277957943850287122169870) (lf 837764096207568940) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 42336231399437) (lf 936826794463068174) (lf 42336231399437) (lf 42336231399437)) (node (lf 13577312605488242360368) (lf 6789122479731647971354) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 712759) (lf 1144009971924451374) (lf 712759) (lf 712759)) (node (lf 103915996995749) (lf 9298086850338686091310) (lf 103915996995749) (lf 103915996995749)) (node (lf 14027432137) (lf 8560027917512914272268) (lf 14027432137) (lf 14027432137)) (node (lf 68727329366109) (lf 6494001599448057430048) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1318945) (lf 1116994971229945914) (lf 1318945) (lf 1318945)) (node (lf 8389107757) (lf 9372080995515052818484) (lf 8389107757) (lf 8389107757)) (node (lf 69825364451407) (lf 720654011879129102) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211543) (lf 8560036937906308562980) (lf 3211543) (lf 3211543)))) (node (node (node (lf 335877) (lf 3195229) (lf 8560289146082511536176) (lf 335877)) (node (lf 3959775243) (lf 138547525812336) (lf 3959775243) (lf 3959775243)) (node (lf 12027736550504451858498) (lf 1135019264605814860) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1958125) (lf 6493992585651732906004) (lf 1958125) (lf 1958125))) (node (node (lf 927837190414786694) (lf 810742499986800684) (lf 8191291221909447508030) (lf 927837190414786694)) (node (lf 8781505959783715651726) (lf 9371873825534146887724) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1062963875027697860) (lf 846777891659677752) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2056371) (lf 8560036932408750424090) (lf 2056371) (lf 2056371))) (node (node (lf 12416458905) (lf 981883683739484212) (lf 12416458905) (lf 12416458905)) (node (lf 66524279136309) (lf 918833285130797108) (lf 66524279136309) (lf 66524279136309)) (node (lf 14497235092) (lf 1153022669072302092) (lf 14497235092) (lf 14497235092)) (node (lf 115457101795695841518534718) (lf 6936804522011184791584) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1351717) (lf 112159112429644) (lf 1351717) (lf 1351717)) (node (lf 8523341883) (lf 113257214492726) (lf 8523341883) (lf 8523341883)) (node (lf 14966988961) (lf 7010555459613533536270) (lf 14966988961) (lf 14966988961)) (node (lf 3522861) (lf 8191291207615796346916) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1253521) (lf 3285391) (lf 7674728341350577111096) (lf 1253521)) (node (lf 90671650296583557193433100) (lf 7527055302971760164908) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5973352521) (lf 1135020364117442638) (lf 5973352521) (lf 5973352521)) (node (lf 7315497005) (lf 1153018271562596372) (lf 7315497005) (lf 7315497005))) (node (node (lf 14026940559) (lf 1135001672419213317) (lf 8560262135479863541828) (lf 14026940559)) (node (lf 97318524526737) (lf 1144008871808729132) (lf 97318524526737) (lf 97318524526737)) (node (lf 114912858300615) (lf 5460875833932270125068) (lf 114912858300615) (lf 114912858300615)) (node (lf 7986667575) (lf 1153022670011826202) (lf 7986667575) (lf 7986667575))) (node (node (lf 12684894363) (lf 102263641554998) (lf 12684894363) (lf 12684894363)) (node (lf 136351858458776) (lf 9371783757939645825076) (lf 136351858458776) (lf 136351858458776)) (node (lf 12691900403601495359512) (lf 140746884349964) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 17249067257) (lf 8560136014899087638560) (lf 17249067257) (lf 17249067257))) (node (node (lf 6641602578041397330052) (lf 113258758275150) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 140200551866543) (lf 1135033558256894006) (lf 140200551866543) (lf 140200551866543)) (node (lf 15637979301) (lf 8191201123528620867598) (lf 15637979301) (lf 15637979301)) (node (lf 3391803) (lf 8560136018197622521894) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 548899) (lf 3342663) (lf 7231952435987167510576) (lf 548899)) (node (lf 3825541159) (lf 138547525812310) (lf 3825541159) (lf 3825541159)) (node (lf 1441184869865881632) (lf 102262098280506) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 1908841) (lf 1153035863346249742) (lf 1908841) (lf 1908841))) (node (node (lf 11476885643) (lf 3375485) (lf 1153043562746331192) (lf 11476885643)) (node (lf 8707709976289488486564) (lf 837764092583657516) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698520779) (lf 9372081016405773746266) (lf 14698520779) (lf 14698520779)) (node (lf 16040911023) (lf 7969930269934786052116) (lf 16040911023) (lf 16040911023))) (node (node (lf 1243022086067363844) (lf 981880385338818606) (lf 999913472794525776) (lf 1243022086067363844)) (node (lf 33538930286613) (lf 7600896323561772761134) (lf 33538930286613) (lf 33538930286613)) (node (lf 44535523155985) (lf 1153006176397639692) (lf 44535523155985) (lf 44535523155985)) (node (lf 1153058410315055288) (lf 1153049058291286042) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 4228128783) (lf 139646432886789) (lf 4228128783) (lf 4228128783)) (node (lf 9224227824150619963546) (lf 1144013269855027252) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1126021967331868826) (lf 8191048001141289992206) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3244301) (lf 8191291205416773091360) (lf 3244301) (lf 3244301)))) (node (node (node (lf 106501) (lf 3178841) (lf 8560172052492199690288) (lf 106501)) (node (lf 15637815465) (lf 126451354222597) (lf 15637815465) (lf 15637815465)) (node (lf 1614019) (lf 9150512914241415659596) (lf 1614019) (lf 1614019)) (node (lf 909421) (lf 6125039689778361270292) (lf 909421) (lf 909421))) (node (node (lf 7527046280383705464964) (lf 102263641554949) (lf 972880879779774524) (lf 7527046280383705464964)) (node (lf 97318524510351) (lf 7600977387255553949740) (lf 97318524510351) (lf 97318524510351)) (node (lf 51132727140365) (lf 846764697520144416) (lf 51132727140365) (lf 51132727140365)) (node (lf 958547) (lf 7305631313796454940698) (lf 958547) (lf 958547))) (node (node (lf 270361) (lf 837768490630152197) (lf 270361) (lf 270361)) (node (lf 103915996881045) (lf 1116988373153267758) (lf 103915996881045) (lf 103915996881045)) (node (lf 6107619411) (lf 6789194529629104635916) (lf 6107619411) (lf 6107619411)) (node (lf 14020088513050138345532) (lf 8560036935707285307424) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1319057) (lf 1144016568389681157) (lf 1319057) (lf 1319057)) (node (lf 139100906021045) (lf 981886979388424246) (lf 139100906021045) (lf 139100906021045)) (node (lf 6376054863) (lf 6493992582353198022670) (lf 6376054863) (lf 6376054863)) (node (lf 3195173) (lf 7010591500505180471332) (lf 3195173) (lf 3195173)))) (node (node (node (lf 598033) (lf 3514795) (lf 7674692312553558081592) (lf 598033)) (node (lf 11611234443) (lf 1135043453861691397) (lf 11611234443) (lf 11611234443)) (node (lf 8486430125394151096454) (lf 9372081008709192351820) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1958091) (lf 8560036929110215540756) (lf 1958091) (lf 1958091))) (node (node (lf 2214731791) (lf 918828887084204037) (lf 1153040264614051902) (lf 2214731791)) (node (lf 3288719405) (lf 1116987273641639980) (lf 3288719405) (lf 3288719405)) (node (lf 1062963875027648652) (lf 882808887701962812) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8121131061) (lf 7674638252865355120666) (lf 8121131061) (lf 8121131061))) (node (node (lf 1269787) (lf 1035926879402246196) (lf 1269787) (lf 1269787)) (node (lf 66524279136297) (lf 1035926877187260468) (lf 66524279136297) (lf 66524279136297)) (node (lf 48934106587207) (lf 8560145011103226118156) (lf 48934106587207) (lf 48934106587207)) (node (lf 141304358887647) (lf 7674674284960909033504) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10773132750418740527108) (lf 1117004866834595916) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 516143) (lf 119852807929910) (lf 516143) (lf 516143)) (node (lf 17248755873) (lf 792711605917188110) (lf 17248755873) (lf 17248755873)) (node (lf 3522863) (lf 1153043561404153892) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1646745) (lf 3457393) (lf 1153029269094957112) (lf 1646745)) (node (lf 90673421238057828838834188) (lf 8486285994806401679404) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027399367) (lf 9372081009808703979598) (lf 14027399367) (lf 14027399367)) (node (lf 16980484301) (lf 1153022669609173012) (lf 16980484301) (lf 16980484301))) (node (node (lf 11879587985) (lf 1144008872278605868) (lf 1153049061109858372) (lf 11879587985)) (node (lf 97318457409680) (lf 810743594062610478) (lf 97318457409680) (lf 97318457409680)) (node (lf 114912858267791) (lf 7674485122781442850828) (lf 114912858267791) (lf 114912858267791)) (node (lf 2039929) (lf 855768597770256410) (lf 2039929) (lf 2039929))) (node (node (lf 10805747853) (lf 113258757996598) (lf 10805747853) (lf 10805747853)) (node (lf 1531963) (lf 8486421107193269551156) (lf 1531963) (lf 1531963)) (node (lf 1777817) (lf 5903624714399380570126) (lf 1777817) (lf 1777817)) (node (lf 3195139) (lf 7969849211738563002400) (lf 3195139) (lf 3195139))) (node (node (lf 56628003266595) (lf 1135020364721520718) (lf 56628003266595) (lf 56628003266595)) (node (lf 139650796044462) (lf 1135043453861691446) (lf 139650796044462) (lf 139650796044462)) (node (lf 15570862244) (lf 7674701296663068655630) (lf 15570862244) (lf 15570862244)) (node (lf 3522875) (lf 8560145025396877279270) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335429) (lf 3490125) (lf 8560118009296671146032) (lf 1335429)) (node (lf 7046766629) (lf 1035947770123173978) (lf 7046766629) (lf 7046766629)) (node (lf 13356277955) (lf 981886980865081402) (lf 13356277955) (lf 13356277955)) (node (lf 66527500754985) (lf 999877188910809102) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 9887652990688889487364) (lf 3473789) (lf 8560145037491505184828) (lf 9887652990688889487364)) (node (lf 8707709976289488437388) (lf 94565516623916) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13893197963) (lf 9298276032309361573990) (lf 13893197963) (lf 13893197963)) (node (lf 1144045712428351662) (lf 8191327227616722354196) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 12147957909) (lf 95666438012974) (lf 1153043564356943952) (lf 12147957909)) (node (lf 93089501971846011145191444) (lf 9371783754641110941742) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12396716465226540220488) (lf 7674566187574735667212) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1040507) (lf 6936714450018637217824) (lf 1040507) (lf 1040507))) (node (node (lf 516123) (lf 927843786880041018) (lf 516123) (lf 516123)) (node (lf 4094124085) (lf 9298140896832749518900) (lf 4094124085) (lf 4094124085)) (node (lf 68725718605901) (lf 6493974567954688507918) (lf 68725718605901) (lf 68725718605901)) (node (lf 3162383) (lf 8560262115688654241824) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1155205) (lf 3293529) (lf 1153030368069730352) (lf 1155205)) (node (lf 3154485291) (lf 1117019160485757030) (lf 3154485291) (lf 3154485291)) (node (lf 1679557) (lf 112157702930508) (lf 1679557) (lf 1679557)) (node (lf 892971) (lf 7010483405318030360596) (lf 892971) (lf 892971))) (node (node (lf 5301723147) (lf 126452897726469) (lf 999902477678247996) (lf 5301723147)) (node (lf 131404458762415) (lf 918828889500385324) (lf 131404458762415) (lf 131404458762415)) (node (lf 100344827885064449117683724) (lf 140754334040102) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 974899) (lf 8191075029336124031002) (lf 974899) (lf 974899))) (node (node (lf 3825410069) (lf 918833289090400308) (lf 3825410069) (lf 3825410069)) (node (lf 846776247694688404) (lf 9298140893534214635566) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1728707) (lf 8560081960708442816524) (lf 1728707) (lf 1728707)) (node (lf 1153060609606910140) (lf 7010555469509138186272) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 3422871587) (lf 112155958018053) (lf 3422871587) (lf 3422871587)) (node (lf 139100905971885) (lf 1135009369000722486) (lf 139100905971885) (lf 139100905971885)) (node (lf 17114587355) (lf 8560027918612425900046) (lf 17114587355) (lf 17114587355)) (node (lf 3162407) (lf 1153024869706203172) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1187975) (lf 3457383) (lf 1153024871048380472) (lf 1187975)) (node (lf 12550758563) (lf 1144050653720461432) (lf 12550758563) (lf 12550758563)) (node (lf 1646665) (lf 1117005965339312206) (lf 1646665) (lf 1646665)) (node (lf 1663147) (lf 7010555462912068419604) (lf 1663147) (lf 1663147))) (node (node (lf 3288473613) (lf 981879285827190828) (lf 1153043563148984382) (lf 3288473613)) (node (lf 7583703087) (lf 981879284283686956) (lf 7583703087) (lf 7583703087)) (node (lf 44535523106831) (lf 103360737542204) (lf 44535523106831) (lf 44535523106831)) (node (lf 8121147495) (lf 8560081968405024210970) (lf 8121147495) (lf 8121147495))) (node (node (lf 12550627475) (lf 1116991671687872517) (lf 12550627475) (lf 12550627475)) (node (lf 8120639541) (lf 1144013269854765108) (lf 8120639541) (lf 8120639541)) (node (lf 5973401671) (lf 8560181039900245147660) (lf 5973401671) (lf 5973401671)) (node (lf 140204310257855) (lf 8560118000500578123808) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 11342749859) (lf 1144026463994478597) (lf 11342749859) (lf 11342749859)) (node (lf 4228341815) (lf 138546787303478) (lf 4228341815) (lf 4228341815)) (node (lf 140752388292768) (lf 7010591488410552565774) (lf 140752388292768) (lf 140752388292768)) (node (lf 3473717) (lf 8560081975002093977638) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1006739467) (lf 3359091) (lf 1153030368606601272) (lf 1006739467)) (node (lf 95119232770189) (lf 9371729710346070769708) (lf 95119232770189) (lf 95119232770189)) (node (lf 14564270277) (lf 1144034160575987798) (lf 14564270277) (lf 14564270277)) (node (lf 7584211047) (lf 7969840197942238478356) (lf 7584211047) (lf 7584211047))) (node (node (lf 172051) (lf 95666437537838) (lf 8560226107782356140102) (lf 172051)) (node (lf 3691421747) (lf 810743597954924590) (lf 3691421747) (lf 3691421747)) (node (lf 122609439694991) (lf 6051198665889813790732) (lf 122609439694991) (lf 122609439694991)) (node (lf 13872496543863466033208) (lf 8191237158922709663770) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 87971266199692) (lf 119855693643830) (lf 87971266199692) (lf 87971266199692)) (node (lf 94905178115550791936065562) (lf 9371864822732938641460) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1794139) (lf 7969660050658608447502) (lf 1794139) (lf 1794139)) (node (lf 3449251) (lf 1153025968949411872) (lf 3449251) (lf 3449251))) (node (node (lf 10847144907794660253730) (lf 119852807929861) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 4228358177) (lf 918836586081779770) (lf 4228358177) (lf 4228358177)) (node (lf 108203214782563847118798918) (lf 7305793436785970806798) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3440961) (lf 8191291208715307974694) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597575) (lf 3457359) (lf 1153024870511509552) (lf 1597575)) (node (lf 11342766245) (lf 1117012562409111557) (lf 11342766245) (lf 11342766245)) (node (lf 945866985711370435) (lf 1135009369001164858) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 13282196226605859799080) (lf 1153049057485979662) (lf 13282196226605859799080) (lf 13282196226605859799080))) (node (node (lf 9731940491) (lf 3383707) (lf 7969885255928744820796) (lf 9731940491)) (node (lf 34637904994343) (lf 7527109346167288709164) (lf 34637904994343) (lf 34637904994343)) (node (lf 1679437) (lf 9372081032898448162936) (lf 1679437) (lf 1679437)) (node (lf 13577312605488510992464) (lf 140747421220884) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 450585) (lf 1135002771930857477) (lf 1153049062452035672) (lf 450585)) (node (lf 93091568025196665124454420) (lf 927837186521940014) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14027448525) (lf 1153009474932572172) (lf 14027448525) (lf 14027448525)) (node (lf 2089211) (lf 7674584212968361459744) (lf 2089211) (lf 2089211))) (node (node (lf 778255) (lf 102262098051077) (lf 778255) (lf 778255)) (node (lf 68723570860085) (lf 1135006070466281524) (lf 68723570860085) (lf 68723570860085)) (node (lf 1826911) (lf 7231844330904412749838) (lf 1826911) (lf 1826911)) (node (lf 3277077) (lf 140748226527264) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1171591) (lf 3440987) (lf 8191327243009885143088) (lf 1171591)) (node (lf 3154468899) (lf 1144040757645852677) (lf 3154468899) (lf 3154468899)) (node (lf 56630687899719) (lf 981896876469731404) (lf 56630687899719) (lf 56630687899719)) (node (lf 811083) (lf 7969714097152671875092) (lf 811083) (lf 811083))) (node (node (lf 113811198697611) (lf 139647037456389) (lf 1153049060572987452) (lf 113811198697611)) (node (lf 131404458745999) (lf 927836087010312236) (lf 131404458745999) (lf 131404458745999)) (node (lf 130306155323589) (lf 936845487771353136) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056439) (lf 7305649328194964455450) (lf 2056439) (lf 2056439))) (node (node (lf 5973155865) (lf 98961818288133) (lf 5973155865) (lf 5973155865)) (node (lf 4228309031) (lf 1144009971320356910) (lf 4228309031) (lf 4228309031)) (node (lf 14564352197) (lf 7674674273965792755724) (lf 14564352197) (lf 14564352197)) (node (lf 14093884496544902529118) (lf 792721501521838112) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 11476983971) (lf 981896878013235276) (lf 11476983971) (lf 11476983971)) (node (lf 1564735) (lf 1135019264605519926) (lf 1564735) (lf 1564735)) (node (lf 14967054545) (lf 7674593210272011567118) (lf 14967054545) (lf 14967054545)) (node (lf 3326247) (lf 7674728330355460833316) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1187973) (lf 3359083) (lf 855785090444673080) (lf 1187973)) (node (lf 33538393350181) (lf 1144052852877934716) (lf 33538393350181) (lf 33538393350181)) (node (lf 7047028807) (lf 9150566958536455831630) (lf 7047028807) (lf 7047028807)) (node (lf 7584194637) (lf 7969786154746709934100) (lf 7584194637) (lf 7584194637))) (node (node (lf 5436219409) (lf 94566926385196) (lf 7969930296323065118788) (lf 5436219409)) (node (lf 62125695672337) (lf 1035922479812231212) (lf 62125695672337) (lf 62125695672337)) (node (lf 100949364581849158054887438) (lf 999913473130086480) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8523800663) (lf 7674674281662374150170) (lf 8523800663) (lf 8523800663))) (node (node (lf 14698373275) (lf 1135006071204577332) (lf 14698373275) (lf 14698373275)) (node (lf 136901614280873) (lf 8043618184630142189620) (lf 136901614280873) (lf 136901614280873)) (node (lf 66526426882121) (lf 8560226075896518934540) (lf 66526426882121) (lf 66526426882121)) (node (lf 9445881521099733975230) (lf 7305757417884556427296) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 99517413531813) (lf 981897977524863054) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341883) (lf 1135026961187029046) (lf 8523341883) (lf 8523341883)) (node (lf 811075) (lf 8191183109130111352846) (lf 811075) (lf 811075)) (node (lf 3473719) (lf 7305739406784581795878) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1812062219) (lf 3252619) (lf 8560226100085774745656) (lf 1812062219)) (node (lf 103915728511117) (lf 7600869300864496861228) (lf 103915728511117) (lf 103915728511117)) (node (lf 15638143177) (lf 138546787516502) (lf 15638143177) (lf 15638143177)) (node (lf 8523735143) (lf 8560145015501272629268) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013756563) (lf 918829990421299246) (lf 1153040265150922822) (lf 12013756563)) (node (lf 12550840499) (lf 927837185984872494) (lf 12550840499) (lf 12550840499)) (node (lf 8191291231262545068174) (lf 7305577262904345001996) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 136905775456441) (lf 8191291202118238208026) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 103364831641740) (lf 7516635141) (lf 103364831641740) (lf 103364831641740)) (node (lf 105016045559963) (lf 9150512901047276126260) (lf 105016045559963) (lf 105016045559963)) (node (lf 104576584825608357357961242) (lf 5903651735997144842254) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178761) (lf 1153029267484344352) (lf 3178761) (lf 3178761))) (node (node (lf 783718705347707014) (lf 7516897285) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 4094107697) (lf 927843783591706682) (lf 4094107697) (lf 4094107697)) (node (lf 131407277777063) (lf 7674737325460087685134) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490115) (lf 1153040263003439142) (lf 3490115) (lf 3490115)))))))
set_option maxRecDepth 524288 in
private def p37169 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3bc03952a780aa072c952d1950f014a8e93e87d6a5431b142a347858f0a0424433879ea53f15a48e4c055239220d294dd29b0f054a76419929b90fe20923d8c87f0f614a660738072a52f44dc2035295829601ca945c37525161612949c41d08994a4610981c8a51f1c8434884950ec61b042c6514187624502946c307060a482a90dc71f0d26486a945c7ef0ffa2112944c71f0dda1a2c3ae52878e360f6491747358e3a1cd292cd2590eb94a16443882aa50714d42c64821909e2082940c7fd0fdd49fe3ef927d90e2215a8eec71b07b2477293dc89d0fca1d0638b87410d6e0dc2914c509245149e629a864b0c92163293bd179111d49d616682c2a4e71c6c1e091dca30f1c6c1e2815524e20dcc3219186a4e30f1489d51e38bba478a937c6dd0cfe1cfa936c0e5018548b622185f6a40748b4901526b885600b2934c22d06d9499e392873d0ed5499624584c6a4c711e4039512f891e44ba907c723225a0e448988305060e483a930d1c900a944b6391865704ae0964896525f845618b292ec3d321ad1f8e42687e2a4b71c8c1f387608efb1df43e052598d860e2a92bc6790e7d218e4318644a4ab110c88252538e2a1b7c3a1520d8e461b241828307241a1652927c723249e163a928c72302be16442c78657249f1b241c947758eea2242926c50d0d49492e38c84850cc647d2924c2530cb1491e391825307ce1a4c3b186c30725491621b84c6a4871b242a352418e46094c1f3869307161b0c3b152398ce648e291fc55d0a8d48f6392876aa47709341d89239815a0a4a41dc89f1075480e38c85810afe18ec90147458e2e1d1291bc3b30e461ce291ac6850e8945a63919168a467102c918c89111261fd2917c6e10e8548b638a889d11421df43ba888f107a16042bf86350d5e1ca2177c5370a7200b2175c2ef00d20baa915c15f0e461642914c2cd0d49489e24b84930059489638b872924471f3c910c7170dba19fc3a0521f8bba17ea90ec48b23ed486e1f3875ca433089410f85ec90bf089410f91ee90871df442f86448ef31de442152178ade01ca90ac6630b2e458e2d3871724261ca4447877d107622748b152138b4e121c34287170d561abc39f91750af94846449883ca41f126c906c4990059482e248848d005945d68ba883ca413198444e877d10d2481e16e86a0a40b479445152038d6a1cfa900c6df0b5a1cfa8ffc897102b21c440a51fd9122224c43551fb843a085c7d751f9a26a21a28fbc67323691cee39183b30e7547d64508775107a22743be888f0b2e1ca4357857ca3e719e48f8c7170e8147be32585eca3db0b7435251eb8cd217b28f4c253058d479e33691b48f9f474444e477b8ef61f3a3e5c5f90f964796443885486cf0d9c32251e3888617ea8f0c0eb05e1477e0568294a3bb0bec1b84b5396a6049c5c551db84820bec1bc473f8e2e1cfa3bbc7170eed476641d889f1021475e0a5836c8eef21543bb88a30e7d475679b81811d99474e41d91d1913e223a8e7c8710f9947363e688711149472e02081ff0d1e464a8e4c8670f09471e20b844ea38b00f404384bd015d470e17f838aa383095432c51bba3763e0c22d8f8aa37f46fc799821d1e8546fe10c821b1ead46f68de8f9708d23e2a8dec46b08ce3e428ddc45d08ce3e028dcc039028601ca8dbcf7b1efa11847c844f589ea106c2264f7b88d211947bd51b58e46093432c51a78492469a000c00b0002108a788c20d04263c428d9d1b31e5e082c79151b38422085c78851b1841a086c79751af8436085c78951ad8082088c03951ab87d21a4c1f64e3582d205b471a51a9849219cc2478658a34f1a3c16251a5808611cc03951a39f4a468634e8f92a33f09fc179519d9f421d4c7d2519b8e3e1bb4365519982c6059c19b519782de05cc19b5195911a1eba8c8c0412321464e10f80410372080a7d9c21f044a3eca8c8c203002e01ca8c7c04104420812406c88b101946362eb85d3035a06bc293c52700e5462e38a91890b020dcc41d86b10efa223c39851898e2a1f943f6877d0ef2223c421857f0b021abc31a8730a30f1aec2c151858e2e1b841f18746a30711f40395181911e1df43f2887706e2190435e46318c6218dc35e837110f6221c3f4517f8ada175a8bec53522af1c842da9156a2f71a542835179913e1f928bbc71705f61b841bc914f0e8145d63ba88a0a25744ac2ca5173868a10228b8c2ff066d45be338916d8e3a1cea8b5c71d07761cea8b4c38f0c9a1cea8b3c721091e164a8b2c11d02f1458e38b8685090e1cfc35a857ca2c322a4205915f8ef61fea8aec4770e15456e0aa8378a2b31cbc31b8370a2af12542c6515583ca454e21b85f0a2a31b4433283a90e55452e38b91508fcf1c5c8a5877d111e451c3f38775114245463a187450d5618bc395514786e61ac48a3514f9142453644987e6a2971c5c3f2889d06e61adc3a1514985f20dc28a3c3750c6e1caa8a2c4790c59450e38b883b107a1df43ba888f11421ca4317873ea28309341c748618e2e1a1c11b87410c8a22841b3c89310c10d961b3806d06c944fe36686630e5544f636783570ded44ee38c815506e944e6167868707a2101c3a091378fe644d644f889ca26719941d3872ea263164c3648390a25f14d42c9512d8b2644ae29d853d005944a6033806d05e5449e120823b14e5) (ReplayFast.packedGroup 6 0x2fb41f285dd0dc64884452887110ae4c540f586830bee3f7e448922d19cb2604315807301962c1c5f683e512fe0fc48648121253532de54b915116a122461f890d890ab1c7c374875b0b722c1c5e98be308a62f1c05c84431c0e2244064451b87ca16c498440b38f5e2f8c5e986e3160e1a0c2ee8beb0e2a26045f4851b0d9a01a4104932719ca089405993310bf232dc42a8aff110e370c451819d24423f7c5f640b3a64e13445f185dd160e2f4c4bf903d198a2bfc0908dd5263a06740598fdf25362fb481b84f525654cc65f48be317a61b8c58386830bba0a7c9988bed0b624c2444e88a5113e21c4440885726671bcc2ab85f6a6633f7c9934ce58dc61a0c2ee8ce520962bfc70f82a1201217e410388510056227c2288881220e4cbe2ab86f29fbf1c7c2dc8aff26391ebe5f587af1fbe4cbc7ec8cc5040a081c0df885f0cb14cbe307932f00d208147f283f916824caa997c60f17c62f4c3718b070d06177438a932716822fb41f285b12612229443888570bf610e4995820700460304280849509162f6c9258bbca6570fc47f85327960e2f4c5f18453178e031c05c931f8886381a3b6c76d00213f7e3d7860f17a62f8c4c0897f17d2146c30b93270bd648647ef842f1ff604c422880df263e3fd2993d2190c293f7e2f59219085e3f8422880df02424c7c7ef47af8f5e33863078c9b8ada1c4a5a0c6e90e191ebe58381e90c1e260428d8615046607841678a968f07030401284508d33036c06f8f4e8a3718b45a0869900e6146c82582050c5a4cc430acc9b17c5146e63e8ce30436032c102862d19c225fc5f18bd3160e18540f78ffb024201543c1887f104a17ac28d842f088611447fa41ef97c618545e9821b019617d415081ef264a1bc4995812112fe01543c0888d0f5e4c9a995c0e31c0e385422985c326394c9e4bf82cf080a0d5c0e48a9716a2079479253259bc641dc07184531eb213e40c6908e99c308149928ce103e6049c63c5325869a3f92671cce318fb2fa40938c7c99c708143168ce3160e424480482a11c3e038c2028fa4a63f110c94dc45b2535338e316931e99c3049c596479b9e8a3b640c18dd48d331a64102879b16122f9416b904b040a326e7ec85f5206e114420b85ea8f371e6c99793268f374cb4997833d21211a66102879b00ce1a6464d81491e8a06240c08dd526563b6234cc06726664cb434c86110d3a2c1467082a11c1e2bfe060889181161cae04686588d33083409580670cba338c88c90910d32037c57f855d029205147d28ea301ee1cac58282a10302387c9958f0e8e5700c436687150dae1bcc444888310e2224c42b88910bee1cac22d830f020f015408392bd0f012bfe16b93248f370814999807301962bfc64d904b2032186c30c8611026225ec5e88055024a1e042f5888d0a861e6c0848e6695ff4ccc57f861126692bfe57f933585ae2c1257fc2d70dae446434c8ce30d9a2c04992855d0de622244408871113e215c44e922d0bee2bfc2ac912524ae16e4586532596024c9488f819d033e155c86c9125220e114c2dc83f0a6674c7c997d32f26633f6419e9018a65f4cb434e833d21014cb6804869d1ff54cae04480c0a65307cc3089008968318b45a053279fae0cf480b5325a23e387c2aa8557224a441c27c845296832d04990932520964064308834d17cd4c86641812717dd2d065a09321264b2fac991c12718fd4c8616b8b3b1616184498fc34d2121326e82590410de24062572cae505ae0b7453a4ae5967a0b3c5724b4196820b5c64d531d8a0a140c20d8450a637114420e86caa6333da482b8405203d4c5e0bf8179010602ba98ac67f0bf14c4e07384e92621139e273841b089d4c4604680c2a61f00fc02082c4a61b16cc2d88c58a6171c6438b8c8ea6131a0c36e8746a60f423c2028fa2a2bb45742f552b9804a125c95c5305849a0ec40b28292a60711c423b841ea58315cc96053018d861c2c386814b06c54bfe29a86ca9ed73a446bc84d71d113ab67b58d9d09ae3db26cfcd9f032a3ab28e8c5dd0d061b940f985f88fcb1c548e8477d8efa1f9297ec7150e554bee374921aa5f30f4c91152f78fae1f1643887c4a5eb3edc73d831120ad4bce01c803d25e315b42a65137a26e1022977c34520c93f760f98fdca5db00e401b8176a5d70904939472d8e2a1cb28a4c24122914ba61bf8176a4f714bc2d1857ea3a31cac8e8927a903f21c440f52e78b461cfa972c89b22be101a911c71524461caa971c2f906314b86364854aa5bf00e401d92dd85fe0eb419b52db84760e6493952d985ee0d141a047fb8ff61af43fe887ca5af473c3f547cb88ce4aea154c6830dca07cc3e582a8a5774aec02a52d5855e0ad41c952d380aa4aec04e52d1a2f21fca967c5350a954b362b6870aa5972154443881ca59315b42a452c78e3e1c8c15a83eea58b19fc2fb52c390fe1e0c02a529b8a364a6c02a52a580aa4a940e447a591161e92960c57500e54aa60a392a890f3224c43c86bc8f0b1e1402a52bf90624af6446879aa5771e343c052b988a2141a957c3c7255d4ade4d683d913194ad617c82fb16a91f7644387dc90f7221c43d86bc8fa7224c3e9483390fe20ca3cbc88b0f2d4ace36e867f0a0614042cf84390e8e48142fb52b1a4fa1faa957c3c316854ab6411878d911a1e32955c1492553)) (q (ReplayFast.packedGroup 6 0x10dc2f540b38166129425085fba2b62faa252cbd31306167c2d885af0b4a2fb45e38bdb0d224c7424a80e50bf5128605991cb24b62fa425084a5245e2182803c3a1176521865f1925b160e260c80388610b72114c5e3932701720394703486190c22f4a803d18f17c6401c2fa85eb22ee4412252cbd317c644942528861888648b2252d1070b72114a250c6cd231e2f8c5e986e3160e1a0c2ee8bed07ca222c45288a323b649f4423926d0bea477c8bb85eb0cda19ac32d8a97177a489443084a1094a4392936c6e3265e17da92dc22f0c5949662d885af17da2f1c91dc6e9246b1a443ad522f8cda0baa916c5b9178d2d063078b40a4034a142ad51f581ca031a8efcb0717da0f941f890c2a3b70f9499551cb8166260c4c091cb00e608bc64d51cb81de15b42ed44ff8c9e13fa8e3c5af0b4a470e42a8bc69fff3ffc2fa90fea33f423c378911ca2ef105c22840b3930602cc8adc6690e6904961d98bb28243048409291598eda1dc28a8c3f121ad452601792d2a28f1c6c94551418e2a456257fc03f15fd44ae00c92b88c671c8489546318c6618c289fc715228d44e638b91388553177415451338dc648b2898c71f24b138d63919130913f1c6c8ad489387b245da446c5dd2629222e38b9308910f1c8497f48858e464b5243fc71b229121f62ee92c490ef08b495448718e2e49ea437c0332521219e38a913290cb19cc8ef486387aa476a42ec717245d21460b28e34909f03ac8cf43758e360dd22fbc5dd0bed073e01981ce839700cc0e541cd806607320e4c0330391108e01a8422884b00d4212409b805e026a04bc02f012d02660178098813b00bc04e410b8062042a087c031021d109e01a842683a300cc0e8410d80620432084c03102111d0e38b87428bf317742fc47c391261f0a409c89310251e1e44f8786904f227c428401190ce0042403c867100d1ece43387b28f23219c3c8480590ce209a3fec87f10091eee43f87ba8f3b21fc3ce47d98ffa1f623e3c7fd0f8d1eae3fe87aa882b213c20a482d909e20b240bc84f102d21364388862909721c44374847910e22123eac8870fa91fc63f8884a90171fc440548398fe220e2414c7f11051203e3f8880e9007213442e47bd909a1ef23dac84d0f691dbe446876e8fff223442347b7911a200a3b6c88b0ed91e2644587b68d7b21f435e478790ee1af2322c8650c8910563ff841480ab1e2402a47818f0e01523bfc78100a91dc63bf805480231dc400847738ee600423b7c76f00211fbe3f787fd11521d1a897c5ab07be05541b986bb0e2e0dd432186b70c7a1d1c41ec8a1112620f42c24fdf8e2e48d21b8c71b06e10de638d837886e71c6c1b943778e360dda394c7150e511cc638a87308e5f1c543974fc38e2a44fa3a3c7170e8d160638c85808b0b1c642c2457d8e3215f22bfc7190afd160e38c858289cf010c2734fb3807e4c42672c03f24d9338e339923a99c3010c9494cb78e46450244ec5bb251d2246349925a90af087c8e5482b8086471a3e6c68524011ebe39191c289eb010c27a478384463eca0ffc04103fd080602082008407010410142078082081a228c04308a111560218454889f010c227444d80861132229c04308a51d7e38f875e8ebb1c7c3ae47618e3e1d823adc71f0eb51d8e38f8762840b010410245918e4216422c7c7210b1d0e4e39183928b2b1c842ca458d8e4216322c9c7210b251ce639092828e6f1c7439c40c5807e0312064c03f0191031e01f80c6818300fc06040c3807e030a057c037015d079e01d81e687171c8c1c5438d8e460e321c7c723071d0e4639183908d2f1c548a846498e3a1cda28dc03f262507be38a930a83d71c8489740b397d62f8c5e98b070166191c32581eb0a36183c5a08be90c92114c5e39327088601a481b820503de3fd2324c5b917d22c1c98e84fd08a2009401580c1040e038c32481ef209206347a24649a00e0634798451b83d6192428d93270c96191c2fd451b80d2146c316904a8c9319243238b0717a62f8c3748b410eb616e42298bc7264e02e422190371c0e038433685e51ab22a5c1308fc28bf716e498e878309f9146e0348ce283d7196c3238be317a61b8c2ee8715160e26045f683e50b62146c44e889f111e07ac30785fb03d233845f486cd0e5219ac33687af177a2a5c039886103de128481e45fb914a21c442b87cd0cb6192c32386e30d06177438a85fb0872110c5e384fd0a0202c41558643046e2a5c3398bbd23ea16d45ed41eb97c62c1c38a8bed0a3622944388857113a227c44086e30d0617742fb81eb17d21b3499741eb97c61b8c58386830e2a2fb428d88a510e2215c2ee85f707ca4c540f58fde8c2b098c12f8d28853f18ac03940b397c62f4c5f580b30c2a0a7c34b8ce1160e2fb41f285dd2442229443888570dc64c540f586830bee22442688ce48c2b2f8c5e986e3160e1a0c2ee8be90d9a0a7c5f6869707ca488444e88a5113e21c4440885726662f8c5838bed07ca488445188871056227444f888f17a616c430a8cb7040a4caa65bc60f24321eba30acbe917c6183c5e986e3130207a42fa861505421ebc03993250de2156c2978855a2fa2f6a3d7c7150466078c0f08cb6853f2c1c5e98be30d22114c5e393270b5e110c0349037220a08143ac8ff5053e430a059cbe30f5e02cc42a8bd3160e) (q (ReplayFast.packedGroup 6 0x2fa42fd845725162ef428b8433104a43b499dc7fd084d4b4e91d8bed24de228499d921125a54d0e5ed8be30b524d0c5f48bd3082a17ea9a1cbdb0b5204840598be30ae62f4c2219105267f11bc2e95327a42215f2936c5a517a5487e211880b00a9048609085faa1ff0ecc1f641218b3e02cc5e9812117d243fc5e385230b6a2f6c9458bbd091610cc33584c6a1ff2fa42cf8be30ad610545ed8535086a151220ac4430d021774993922f226504865e9859f01662f8c2b9926d17da49bc09085230b6a176c5ed924b177a122c218854d02de1322090c59f17c62f4c9368bed24de229493e881f114e19fc05985730dc61c5422b85dd12fe2f1c2de84432266487c1088535267e15145de842108ea11b4331848321fe43e442684e50a1e15440da80b7082a04829a0c82711014cfe29a84310a894cf67cc85571f114576314915ca51f19ac21985eaa4b319a42f5525581120302059c0b3238f471c5e948558eea220a1d7c22906d502ce1d780b3251d0ebe0598be324b22f4c92a83af17da49bc4509211267a2fac14f8854a67b2f8c937925510aa4cee2b6924b177a4ce628f85d2a4b302cc92c8bd2875f2f4c0598be324764c245e38453160e110c05c8e03018e038c1f28f8503023be2059c0b306862f8c2cf83af17d21b5c99c8bed24de228c45088470eea456c5f586cd0dea4a4c5de924b1f864cd45ed533997c62fa45e9932f0b3e16dc2dc8bdb178e114c22191070bf64c9e9459326875f167c0598be317a649b45f6926f11421dd49988bdb0b6a2f1c229844326722fac8ed8735177a191c326865b0ce20eba99ccbed07a64cd486190a507da4cde1d883ad152e1a5c5a85331914248445f68bd30b3e15dc2de92d31152457c2cf834313062604925856d177a147c2ed81a710ee0f4c20483a707364cc2936c59f0b6e16e45ed926d178d4cd61ca83a5074e0e6c5a88a971766057c17f9333849a0e42998ca9719c62eca997c2310c594c4e1d68390a60f219c54b86730e5a0e541cd83a517662d44056824d03ca0a521d7ca9717da167c5e986e30cfe0f4c3a388a524fa207c38b85dd178e110c241921f09ca213439b81e9016202e411d8b0717660b141d79129258b08b41b1526d8dd21a042ee8443245e44cc30792cca45f121c297885310b248444108585032a13928cfc2c70592094410150cd84a60e2a3f7c3df0fde44ba3bbcf97031643321f2c089019102ce3bb922f07ca02cc033806d24da2fa43169125233e05247d181810312062c7868e1d21ae022406082b5260e4122936cbe301660f945e986e30eee15d491d8713223a2fb4307867f24de229493e85570bed1dde1f2925509c62f1a35fc64f0b190f965f1877707ca2fa42fd859f0b722fb493788a3108e229493e867f17a616d45ed86cd249649b21f2c77717a616d45ed852f0b3e2f8c2dc8bed24de02cc2ba92c522b61c3c5f586bf200e2c1c1f283f1219f155c86747778166019c0368be3178e1ddc5f4862d17a6114c2219077220e1bc487f81491f1206240c09312a657474c398477797c602cc2ba87130e1e1ba45f6867f0c1e2f4c371859f0bba2f1c3bb9132a64f4a4c5de53258a6a4c7e21b8544a4f70ecc1f440bd82521e943b840b397c602cc05e927b17da2f4c2d89255251e2154937852f258a155c2b6911ca00f1a54450914d24962ef4245866b0cb2094c803912f176549ee34993090eb62f4c360928f0b4a16bc5ed927b178d4a3e92a928f177a4c7628f92858916491205ecbe30bba167c05e85b70b6a2f4c5f68bc708a619fc9378443114a41dc40f927d2266183c64d8be90de243fc2e192931f122ef40c4848309c902f62cf80b317c62f6c9428bed17a616f405e85fb17d22f8c93788a3108e229493e867f0d9a4a2c936cbbd252649b2922c66b248902f6297859f24de228490892c5087202f4969cbeb053f0a7c0aa923717650a7e2978585090a476c5de40bd8d2a167c4c189810ada492c3898bbd0a3e122c28080bd053d4a165ed859f01662f8c2ee85b9178e114c5e992d30d02110c24386e30a5e2fa483b931d21860f9c5d981550b0a210441f927d250a44cc378855aa63b06740cb83f91c0e3bec81b931581123392989ce071df64c4604480c2a617147c24584fca6131a4c97fc6e90eb54b5611282c2a58b1b8c45288a324fa4a14962887ca5a72f4c5e384430d021b8c2cf8bdb0b7a14bc24392fb176605542c28841107e49f494285f7258b156c307855d0e254ae6247858ca567125439c5255978e2f8c5e9845324a94aa63498760a00f09241299007152d4a6e3318728a527183c250c66b094102ce05984e3178e48be9179291894a2fb2917c59f246a1b045e985a524f62f6a271c5af17a502ce05984e3245e147c5de928f97d22f4c8be8bdb0bf64a2e36692838cc6165c8e591d30e5149ee24a858ca45f02cc5838be3178e02e49168bd308a64c7a916c0e7018d454640f8840968319bc32444e3816614245838be3130626045a08bed07ca138c5e3852500e645442df862b0e25477e3388a96a3b719bc39a51cb8a5e165c445c4850af9138e1f2888b114a207c34180b909c6110c5e94b4181662c1c5f186e916822f1c8e1c6910b721d6a5a0cbd30dc6142434180b90886138c40e91e5168217da8c7c18b1b592186243857c894b16ac2d991c28943) (ReplayFast.packedGroup 6 0x4d9c4508775266e1c8c059812517d62f6c14f8597177a0b645f683d30ed615b49b388a10eea21dc66c909507e2452c452927d0c4e12848038be30c1e2f1c33f913317a521de4c18981074a0e9c5a88a97023a0bfc19980ad19c615340bf843110ed0b663b38be90d9a0b645d9815507360f1458386370c6a451c2978bd2960f0f141cd815525fa4c0444786bb22f220ec93887bb8c86161216ccbe90d9a0b641ca83ad07622d441b28a9706ae4cc444a889b108e457c3dd93830da64a4c37a47bba0c20f9c5838517859e101a16cd241160e0b6454b82eb074e0b3c80e42d9815a19cc671824d10ca089c1788529035e133c0bf85430ba90a7e5ed80b317d60a7c5de924b05b21d9c5f683d326cd0b665f4928b17a50a7e059812517d62f6c24f90b70ada1d9c88d8bed07a643448e083f107da2f1c14c848b0d2a147c281934d053e47dc88782b5057a489454b84670a2e410c800882505b21eec0fd50b797d21b34983888f22f220ec9c7811d272242dc1cd83a717662a5c17f80ad19c60934432817f044e0ccc9c9c14706d54e461ca83ad230e2eca9c7cbe916a20d941ab9086a71b04740bf538b85fe0cca9c4c5b307a63f7a999c3b126654e1e0c48e10a70b0a1c32c5383877e0f3c3b18693160d4dd695e877ea1ff07942cdc66d0be10496059897f024a15dc2e085c90b8a16d42db8bc717a62fb43e686df114622a4423915f27062fa49ba872507a614d42a390ff0b3604744248b5106ca1b3c1ab91df0dee1bd4203855f0ac2086c34c92c2a1ff049429a80b30b824dd42a385b717da0f4c9c18be9023a2d441b2835723be414487f905ea6eb02cc092938317d22f4c2db8bed0b6a2f1c3e688a10eea17045f586cd0a6a260c4c0854726ea4bf41ca811d16a20e7c5d9920f82be483a9bac66326e94e0e5e985b717da16d45e387cd11421dd42e0876917d64cd429a854726a62ef433192fd0da204745a85381891e4d7a9bfc15f22cd45ae338916aa6fb0e6411d8374a6f71a5432c5379908e1fa29bbc37f07d94dd69928bbca6e709341c5537185fe1b2a9b7c3c526014d761c8873b84a60fc220ac673015a133a092cbdb0b3e02cc2e085c9082a2fb439d935d177a12142cb8beb0ed22fa436a83d30e86228490893690a8e14b42c2814f02aa04940bc536997d21b541e987431152457c450921111461f54082811d16a21b3c1ab91df0636102435d81810b09477e1ca83a323be45b29aec0b317b610545f685c50b82167c9b4848b17a61b7c9ae923d17d619bc8b683d3072a1d0c450914d26db44bc092535d8ed22fac1e9925326be228454b87750d2e2d44909c11d086e153239dc0b317b610545f6859f24262fa436a873b177a12145e9852f26ba15f239dc0b317b610545f6921317d21b542cf8bd30a5e450c5f5873b26ba21c29b5c779114e1d0a8a1c6d50d9a450a9b4c0b317b610542de52138b8a167c3b48beb07a6484c5de924b26cf494c5e9521387a6167c8e08bc709162f4c92988a10eea219c9af8a96a383484c7ef87cf260d10562cf871f0ece1d942dc874b0e9e2fa45f58bd3178e10548e08be2a6c322843ba87288e7719bc0aa873b17654d561d99168a69b196c3328a97086e02b426652798116032292ec24d0f5d463612b84a584b20bba14fc6d116a2128421b8703023a1532059c0b3053e17ec5f684a5053e46345ed925d24f22faa92ed18d17b602cc14f85fb17da4d345f486d522fa14d45e392b90d0a2ef439f88a10eea4d528c6c29f016617ec5f6918d17d61cdc1d983ed24b94636059829f0bf62fb49a68be90daa1b348c68bc726c22f4a8c6c0b3053e17ec5f6898313021a1490a873f177a2294450881f0eea4d9c0d781ad07a64cc486b8a9707da0fc467182e500e615ac8c65367890e3e8c2ec8509031213829b2c14700e549e693c8734a1db1bac8765363891e1ce2313c621094117ee376868b0eb50a7e2fd859f0b7216d45f68bdb17a61b7c313829f26c32fa436f928b177a147c245935f152e4d1c36688a10eea4cc29afc673015a132a998c665074e4bf28a1d1430afa18d431d87290f9e1cfa313c59f0bf616e45f685b517b62f4c36f80b30dd6189c2b6870f26624d1a14fcbeb053e4d763bc88a7268d4d5e0b18546a68f0f4c3a153438c1e10e430250ed8c424d1a2fdc5fb21da2f1c9a18bed0d0a167c9a68be90daa1cfc450877526ad4d6e2ab9076a6b302e46fa535797d24d4c5de9355a66a3f0a9a9c48f0cd610dc99285bf098d4d1e302860b0c8e1a3c90c934703fd4d462ae86f2a69b02cc310934ca69f14d42a2534d81661bac966534b8f9e4bf29a4c1bd03cd4d1e0dc85eca68b0be41cf9300a68716dc876533f882e1132935c11d060249ac2a55301a5fa4b4e93b8372a1db02cc2de868b0dda1c7c5ed90ed17d2456c5f591c18b3e2f4c9458bbd1306260433584a1086e188c31285f125a6151429b8539089a18340dc802d241647040ff52d3930626042df856f099e02a403950ed816616f4376862721d949b60d785da8c4f15cc313870aa1db1a2c37686210e1a18143038223089a107420b919b0bde0c9498044e39f263e2426b8dac886708940ff412182860d8a059c43322fa2f1c2718bc7024202cc5f18bd308864414238933e88672f6c93680b326862f1c2918bdb02422f8c88b8bd325a6)))) (q (q (ReplayFast.packedGroup 6 0x53168e98582a9871ca48e98860a9834cc48fe9206a97f1ca442a86f2a97b009c0ff47ad842e1eb2a5dcf3b29733db41fc8f4ea96f215437b54b5904e223a906c89710961a7a2cac59509364832973c6df25cd52ce3ba92fca96319b414954af9146211c379540d8496093ca0654ada50222a48f854ab879a47c2a54d3410bed529e8f8863d06e1529637a94a3908e21b2a50c2dd04d14b8e1ab92e2a40f198490344a9895209b2a4fd3db23e152762dc85faa9370d5c17c887911061bd25e3d3fd05ee2f1aa4cc5b70eb5525e17b8786a92b15142a686c106561c3aa49c679078e5012a48c4430f9a16b4452948f903e1372a46c1552779522e1a683c125b64b469688406a9130b74203548784760dc2a42c60f059a1a82a41c1b903fd5206118836a894b1b24a3184a5072145563399154a8ff10dc33585f1065e152aa3ec32f0a9951ee0f2866d051d4fbe9f788a295f31b343688af890eb1f1c43a54798606044419954778cd6131c26685eb01da18ac3148072a8eb14d416c54738d821c42a38d1350e7d51be368839f25f951b68fc873ea8d7057c0f55469886e152a912c66d2449519e2458695272d133ea2887708993133c32584c8a8cb0c041b15463860a095c1c8546188b2104c084943f0845517e2fa81f6a8bb008c057945b83b6516633685eca8af0374412851909a25022a2ac0d5005e04d4a29d375021d1efe40787bea8a31e240fa82990181513e06a802f01ee1e12282c14701c6498a27fc4ff0a094a9e34587628f5b06cc95381f70f121eb40e5544d8846202c3ca4fff9ffe447a9dcc06d2771512e16e8096a8930bc4116822f0e25511e11682f0a88b42b41ff9080a8871b042a354418c8e193c26553978ce64e5aa1fc80b0f4550f68bc87f3081150ee34e9124a54f00cc30992a6a87329b40508290a86f1c24316543588be4b0aa19c07105e150c68b99231285f197436883a525f950b642587f8a857192c32b828ea85312ec2618658a84f06cc02687b50399509629f86caa7e703849f9542381fe1b2a3c9c0f702110726028804f00a607243da87a10f2650860858007012d0036028804f00120034a1043698e120da2a10c097283f4efc084541d81f20422a0dc4eb0899506695e8108a82f001c04c541580a2014c0e69411021d504e3c487aca8231ed43d0540f867a06cc0fc540d860600b2a05c0770175502604080e101851d0689a91790e81501e3fa87f3229a44d43a054058e36500c42687eb114a1d02a01c6b30d7250068f893ffa29e0dc29e9d22727a54ff617b83450631498e01e9262a7f31c8c39d87230e3a4fe49fdcb6507322a2a9fcc7230e3a4fde1d193f5872e2aaa9f9c081015d4fc6245935ea7df211c37a51438b46450a9f6c62f23e14fae3c38880a7d31adc1b853e781a2033c79d53e581ba034c6cb52c781ca0ad49638afea7c71ed43c0461f8f02200c30f53e1a7c22ba41cd8aa8a7c30e9c1cc8c22a7bf1b74910920510f94f7612082a6a2ef11b48bb53db908e228a9ecc1b303911cee1d3839b074a29ea1c6c3910e760e329ebc0e3018d4f5608592bd0f4d4f4e3468658a7a306546ce53cf8faa0c6a9e6c64d07214f2e1888d14a793094c3d753c7842e49829e2c3e704a6486c3618392a7871b3439653c1871a0e3c36186510eb94efe3c8879ea77b0be41cb8372a777049c60753b980ce0bc29dbc25307254ece93093b2a76b1b543a1412587ce04929d9c8350ac92f8e0aa8be2a7630f4c45353af8cc61cba9d6c24d07620e2a453c8a711321d143a1862f0d561ca29d5c155078a4ea25f1c39b078a2f8a9d4c39b227d4e9e1f4875ca74b0f8c42e53a385ee21ea9d0c64306f14e7e1cf887ea73b1b5c43d489f87b6090444f539b84920a4a9ccc249058d4e5e1248658a72b035404e51df8cc6477a966c6e925994e4634983e70ec54e3e0f28336a6bb0eb417f935d23111ebe1d687aea3130eb48c45383823a0cca9b6c7750e6145ce1d29172a6d30e945b85367844e0bc29a6c4870d12139299bc34d0ded4cd605c8483055619163bd864499231b9436d8c90855302e4154532b8dd618328e0c2f70da24702983c68523094a460f28338a4ff198c995522583ca17b28fbc1f30549477e3328ab6a38f1b940f991d124fe0d028e0c5dd0dca21ea8c4c2ff07190f5e1eb8c20a26309641c750d18c1e181a85bc8470ded407605c8689054d401e32b8292a003121c05c868909c12fa617d837297c746241b94bc78fb21af2583c223040921de30785ec853f19441c541258d26094c89840b381660a7c09287652521049614f8125016621dc29a87390b1e192c24a814f22da2f1c0af83bb17662a5c1e2937d250222a47ef876517d921de14f8125016626045ed8b0717da0f4c3b48be90daa1d0c450914d10ee45b43378671177a2a5c242936920022f8c5d98399225d40065f48b5106ca0d5c8ef905297c70bfc19b833304520dac9c98067262d2c1e14f8765016521de1ca936c853f471c14f42d9823a151a14fc0b3024a2fac14f87210a6a163c95c9335029e2ef4331815f17660f143f38bed0ece2fa43668fc32602223c17a82f922f22d449be8a970d960ed43a69094853f2fac09280b317b60a7c2cb8bbd05b22fb41e993671142453443b8bb3073644ba43bc0b3024a2fac5ed829f0b2e2ef416c8bed07a6) (ReplayFast.packedGroup 6 0x1fcc3ba913527da4bf2ac5c67d2b1514f629d81590b1e164429e849b005914ee29d84990b19576e24780ad0ce61332adcc6db2b715766016804329a9575e015841d29a957560ec81c4aba7069c2ea501d85fe4cca293c5290a4d1916243864520395746126828ea7df4fbca7255cf8cf20e8c16e916eab9b0d141e0904cab971d9c374875cab930e6c97e888f22f20f1c37092730c7a4d2a127c88f0c7a093aae3c5ab02aa1d143a1863d0c761ad48a354a588e611329f8c51f27e1521ea5286a0a6974d2c8f8539fa8de49dc9cf439d85f20e74a435335868e1b6c37a46538d124cd2048c65301214d8632e93608acb04e42b2553188b254c2a80c05b2a01217636a885ca45f16a4917531b80864c6aa56c6e1295904461da8110ab1f1974ac7558b8cba562a3a0c3990e8155f636a957caa770354a9d544f825e513aa48c6852921500e31c94028fdf16ac3f755bd85f656f2a6ac68b29a9532e33c94caaadf11acab745ff844a17faa97c46d2a5d53fe10594feab8b04d4084450584621412a2fc21128bd50de1189436a59b1d9c96655b381d656ca276c47309d9570e23e925aab830ee48b6436984620da2ab2c2252ac94f6610593d8a2671a04899540b819a502a9f3c0d327cd4f9606f93e4a3bf19748ef53078b664c1a446c6dd111921f636e887c90c71c6c431484f845a213aad4c0e12b5156fe3b491daa907087ca4154f381c253ca953c6ed254d4cfe236933e89cf11bc27348578372215a415c46d105552b61ec94ad23b956f611d83d906e1535637694d4812304040488160a9a30e5c16b94d0ab7706240c68ddea5cb0e9416b92e5285d4d869b094caab270c0cac9528da4164a340ab8390ab730d3437a52e38d9e4b8aa68c3c325a221fa800c5a920010eee1dd8648849f45e41b8411183ca2194a68824f049600b41818111066d56de317863728014a561169294ab6b1a3c30455b3844e09f417955b190f21f6c1a055af88ce037c3b855ad8cde45b2ad5c46f09d6114aad4c08128121a5406055a782664b0aad2c2110366072aa26c053009a513404e55a381ce13c498855a18d2a1402acfc22d27720daaab7c13f2add567601a92c2ab37194432b8506ab3300340e45597857619623d8c6470ca20a3a028c051009e1ec2401c0ed1005460e1179182ab2b0244047865889db17f4276844eab270c04016559184c2072225ac663090a165c25a54dd88c212aca6e8422a6e31c8c9b8548b8732522aac7c2dd266256368fe86a4ab170b5c35055898d821c3a631c46f089d316e6318c5b0b5231da631c5af0b4a318a164c71f0d261962160c2c90ca20b02153c67d054d561e334916cab0b22848a68be89c2338442ab8e02ab07076c0e2558181c64c42abfc65d28dd55f636694c8a213093c04948938482224a87dce112212135c87d557b8c8e1d8a3c9c12d0f2554b63c6955490071304057461d90061872a11c44d2a5a1142080c101284555e6257957780ee55da8a9c66b22a555de0668098aaeb09dc32c5573836607d2ab8c47100e555be3788568aadb11bc277844caad713e4a045569857a495214bc0e709de030a146c28d0c9a0a5aa0cc1492a4117fe2ff862c8acb1594a0c8830aacf155c2b154dda9ba158a1b4c14b06d155963008202a83711bca0d556382960daaab0c14b2a79557e2398450aabb537c0f3555b81b212b404c5559895e0262aabc0d9095e555603c8098aaa708c403955518a6a164aaa7c22306c555363258506aa9701c41b5554989a21462aa3c471089955162558422aa8708ac8d2553b8f1a1edca9d55418a6a163aa9fc6910ec154f6118836caa7712c4211800b013154e600a801b00e554de0de8308aa6b004c00c8072aa67116c26a8518a82f12c404c410b904a208c3ce878d282e042aa98c413243d1ec60298261001a072c3d887b30f1e1e7c04b8007021154be20b9177089a54b63468606aa5704d4a0e5529810a021c32c552781ba034c6cc54d9843e53623c2c0310f095496018813908ce1e12a91c28105d5548601b80e900e5547e27484f30cb154763488762a9f313fc24584fd28821a54a7c487f872e0f0c43f551b8d9a4bf23a0c3c704761d028b7c6e1079a0d1494b91f0876f0edc8b75519855e0ae432c427180da01bc300862c84cf099c31b8270aa2f00cc099846b278d545607c95138272042495f8562aa2313dc7d9550f804a0312a86c4f90899542e10581b30399542611882290bd9541e27c9310aa0b11b427c933ea30703cc8c15503806a118c9305501807e015c16582f0a9ff0c4c9ec54fd8f3e0422a7dc0e129f3020406054f7807600dc14a54f580f2025a952c1b325495086961877f0f1e4af4a1054f381020312a78c06900ce0db2a77c06f00e20db2a76c0cd24c153ae8bc87d09007200c3c054e9914245341b954e784620d8a0aec84525020dca0acc15d02b200b2a72c6790daa47c28e4d1c90ac5538e323864d058d53860e08308a9bf19b42f554dd900e20d2a6dcdd5080a378aa6cc1b903cd535e18282570715535630684330c09534e2f8822b0bd55346335842d0be1533e3398294a99b038c92a45958d921652319c65704ae096431950b78a5e161242ec3cd10ba0d3485b88a2a9971b848f85471a8e2220293fd1cb0b2e49faa64d34b0e7d44ce2ee9132a98f1b242c4912d0725)) (q (ReplayFast.packedGroup 6 0x1fa43ee8340a687120c34f934309b9521611282c0a5630944a42486390c64ac48e853618cf24d82329c1f30ca545a61d99168ac97120cb25571da29e0de2b8dc14f26015c6630885f6ae2f1b5492b5715a2ea4b9ab89c67925cd5c4617c831ea9d753ac18f570f87be0e72a00c3dd0d0e0904a00570d914245341ce48438d12120c421569f890e5a7a900d20111450a4e3288292ae1710b420f57098d0a16cc39f560782f205fc0418160ac07079cb019606ae0f038c0615705878e1f9ab81d0b5217e1bc482b57018e821f02b7fc1c7063144e61ab86d522715bf6809905c864f0c9c36556fb878a0d5cb7051f7846e0b3c8fb516982be45a4b1387530e6d5be632b8592adef1b54a5356f5807600e419b56f38d0a120ca02523186ae4b4228bd2310a2d529e1e894a6ade33cdc0c48dc6addf0e4c3618762addb226494d56eb908e5a4235ec7170d795726adb95c8adaf19848f6536b8e364534b6b48718b464dac43854a78d0e47c2a01c6790cba4d2a89cc3a3227121ee3f494028d7b190435e887b2502500e45194a68c831904a0156e9a72e0ef2b73c24907795b9633283a726955b8e11082e8a4931c7c3499248adc30b74968543380d650cab6fc71f0d2646a2b6ec35725c95b6e0af912cadb342f40cf8deaadaf1ae443c56d5878a5232b69c3c506e15b461e28374ad9f0bfc1d690cc8a2f0e9c28b56cd849248e28a3c48702aa0f142d49146ad970ed412691b510ca076494650cd87ce4332a4bc6db292d4fae38d82fb0db64fac99b56c98d161812b0fc2d72c3d57ce33b86110dae57cab63c6690be15b1616b96c4a9a30d5ca6856c58cfa1a92b61c03d007617c2b60c0e315fd4cde36d9336ad7f0d345a256bd9eaa0f2c3a98f490312375ab5dc2492732582ca0481b905215ae62ee8681090e21329cec5dd27395ade008879e8fb31f6444d45178792145ab5ac79d104946061f893ac8dcf49dc1ce463187361c541e082fb0dce18c48c092fcad5f19cc05696aead67147c2ea56b1ab261b2a35cc6410d720dc2b57c2cd05215ab623496aca90b07f4a4256ad81b25a6404c531385fe4c4ab55c46925855aa630784210bd55a9e1a29488ad4b1b0c38856a3a4ee4cc2b50c48310995a7e344884cad3b0d1418d569b8082010c30656898cae0a429eec2d70cfa5a249ee8183081558c633b963095ef2bdc1678a8696672b5c1678b32ad334ab428c56978762483ab4ac6770c221b5c2fc5693875a483aa44d33124625222b48c6110dae1bd2ae9c5092ba55a3e2868a7ea9130e9ca44568d8cf61a823b9c7bd0ee55a2e24a85b50b215a261e1824106e95a1e96d93792b715a161e08be8a5ef1774340884ca5c708ec1cb826925ee4b8aaf9d5f3240d5a0ea97860aad031a5424a85b50a7a094432c56778cf659dab3fc695092a1962b3ec39725c559ee33795c0acf30ffc2028f669a7b34fc2558d3cacef143434f52d187324b441ce567584460b02ae6c3972b9959ce8e7884b054a1a84868c1e921a1077e056963d03bd59c612082d725a20dc2aeac3012ba959be34586ed0c0d59b6843819b1bb948be221922f226559ae050817aac7b0ed40d681172c7953de376966883bf19cc3289441299e53dc0ef8526acd316e4a8e56679f42067c6d555d584965752b32c64b0cae0a52b17c48b2c5d522e16e948aacc750240bd543da87a2fa2b30c25103fa0712b2fc03b006e0a32b2ec1e90c0d128e25186a4acb700a40b0565982020582b2bc3c5079e2c526a0d07b095a35029d1c6db274559561e4840aaca7120c25c565181d602bab27c169052959367a081991d49592e333884cac9308b4174432d82d20cb41465647833e36927b2cd9b033e3d92b22c4032c7d106620c849cac872fac16b8b0a9b4f369c0cf8f9aac831004b1fc18d0312379a7aad5bb1eaa067c6cc563d815a05fab1dcea703323d52b1cce41033e35bab1bcd1b033e33a292ec3ab24b9493633d924cac6b0d340f99600ac6701a4033836aac63184435055fdabfa2e8c1a28beeabfb0d34afe562f8a3e140ab16c1891ba158ae0c69014ac53094c1c745958c6616541c856278b1e164436486570721131625e84c50cb14ede1f393b6ac4b413480684031e91588e323864f098d5886116836aac3f19f4350561d80aa58564148518ac1f183c0e385ec967f2cfcb078ae68c3b11a430e4ba5ac2a2e941a28bf0a4eb07a493a561b844e57b2a54d4a90de9586616182c10d2a4c42b0bc22f05e52cfe16e82cf167d404e80983f907f63cf2839d0830ab241ca809d01307fa3d42b0ac357069a2d5ab09c0f305e5493e92786570b2158466468c6d0b423212b07c2d714ed58366348c8b0b423202b05c2c319ca0b2ab04c0250185581e31685ecac0b534c31685eaac0757ac038847903ce17b2b00c6d70cee18442fc93410de957fe330826cabfb0d5c5aa55fba43257e62f691450be157de336827b0bda17c423c925aabeb0fec71855f3a9461bcaaf8c36b066957be16595ed81ca0bcaaf5c5f129a6079a929c3d30b62494aaf4c3cd2995579e1e985ab0e8557961e985ab0e894c9e973852f0b464c9c45055e3a40e578642188688fbf0d0415291cf0fbd521634782c3290a181aaefc60f0d41191634482cf046e1912aeec6e1226a45e48f8863d24e5338667084f50b254fb636a86cd0fea) (q (ReplayFast.packedGroup 6 0x5cc68fc96ecae570d5c36786f4adff1da48ad56ed85ba4932b6dc5a125055a8e36a873ea9571b84a555687a7b64b9a952c20b25495a060c48df2ac1f1b3c3ea884727fa583cba655b187fa4192083c13901f2041aa23c0eb05e538d6b6d8e34a51b511c2c248658ce609341d88865015a10dc0ed928d099951f61a193eaa88f053c989540d8b4a4a0a9f5c3ad023a4e2a9bdc25326f54e860e38266a6d71de4b7648618a5e1684430523f88c6119c25a4c9da2a610dca3e4ba1820a152a576c5a124fd2b1e0a7817691db0ed408e90ff2ece4e3c217940c8ac323b4366872506de15841f588370dde0f041a6839b0f6a1fd4563840695c703dc3c24ac7967e1dac832909911df0ed41b248ed869a0f041b7856107d620dc37788ef11da45ac1758b3f201a406c1dc836491df0e541a683c106de15841f588370dde23b48b5977491db2d0c3b58c9d20ca0b5cb199447205121e6307974c8f6b0e6cbb64781ad464b6a2b0c5612ee21584366883707820d341cd976f0aba1e04a3a887929122b4c3da8adc90f3320464587b58a5e18c23c0c39b069a1b3441b86db04921e0432e92fd112a211c9d086f48f03292c52697668ac31e04bb988370ac21b3cbb48ba08ac31e04bb98aed2eea0e5438e83c1106e0d34377836505f61b6c3da948b15a62a34476866922b621e429686c126d615843ed88830bba0d0437a8ae303d2183cb954879906e522c47888ef11da2b4c1e0829906de21e42978add2d024d4c5638abd07da16bc286905b0b8a418243cd48b07820bec36d936b0ac21f6c3fa88830d720d0420386f70dea1fa409982e30f5a48fa3dac83705f62b9c5d0968725b6183c3f491eb0faa5bfa3c0d7730dde0dbc8b5876b07825cc22b0c3c10d9e0e5c17d871b0db621e49f58bc72b621fd42af856104161ed420382e30f015dcebb98aed07725dd2576c837193a522c5765775906e5dd4a45958719395dd6ac38aecaee720dc124916b14ba297cbb357718dde1c943b58365069a0dbc1e083ed20c95dbe366933711065db68a6877524e65dae31b92fcaed3522c54655c787be571ab3fc7212cfd5cbe36f972e8a0b00fc282543788fe50da338c7650ce138d61d9815f2a1238d2bb3c66d076a047487f81e5052a4e3c21780a12b255cc61f69730aecb04d43c2571f96622cec2218b26ad930becb8f92ea8ce31cd421dc5b70c8e192ca4c86c10b1902de241850d0cf6138426e80b5016e10ea1ddc67107751f2637696c885571f2415557638eb646ac3af575b80de5d6abb0c3b90e6d5d7e3b2915aaebb19a4b61575b80ce14aa3bdc77b05555d668a692d384820dc2926c65f249947761cd92d30e5920de8ee8836ae3b1ce4a84c64b22d94a1e23591c8906f542441b83d90db647c4a72971d2a120f6441b94e5250e3222b8ec6850c7a5c746335287a50e20de41b91dda3ba561ab99c397063120de41b950987365cca948c11d252120de450914d106e4b6c093811d23ba1bbc5078a0d15a20794336938f06721b24b199509242d4e863079224a66b453490893a0906f049c5c688a1229a228c42387dd0faa0f6436d82fb068e1b3c1ce933506821bdc23582110266158c41b8831257a1e4c3da831cae631bbcb9857578cf21a7a8d4c7210d1e46a291fc7d5108e48fc18e5351894210dc30793510a895aa634f96a9096d485e2a58547086a485a9d0d3a10b095a8633196a0a50f16ac9435353a6a64d8abaac10106115d4e8be8b80aea3193c266574f8e361a1c120884cae9b1b3c99a574b8e3608ec330884cae93144c28a91c8ae8f211c43d574588ee152aba0c12715a15cd60938c7494eb29d41da8afaae630d941a690648f6b06cc3da55bd88d64b0a8eec39507b25cccb9891dd2e6a45f4ade97412b8f44bc8a795c6ae835d045cb55bdae6a45f41ca83d92e664774ade928111524a1cae397438b6231d2ba0c3b515b510ee21d9158ae6b0e541ec86db2e664774ba097432e6a0ed45625743872a0f6436d97332e6247745c09735869a577434287f323e25cd42045741ab7a4a04454930d250d5cfe94088a90fda1de429785a30e8e5cf631d8584ad6f5adc3c9573b8cae0b12b99c6db0d9a5722b98c6cf2e6547761dc91dca803184489951dda8021b3c1ca83d90db65cc41a695dd0fe610248ee863d23e25cd6450914d03022fa28eed1dd295a4a0433c88a92e6a4a1ab98d4010d9e0e541ec86db2e622284454914d22be2fa4b9cc34d2e6f06042045735ae3a2e4c2d18b88ae3b14d424a971ca8030e541ec82fb0db621ec42387d50d7a14b4a008347247e0c6aa00c3b907b20bec1a683952bba1fcc203840901b61b6c43d87dd0682211c99b81330d7a1544adc821108d650042b191c9106e000c4a887bd2d2207da3dac7b5039548fe37b8105247d5cce1ca86db07b20bec35e887b108e1f541a3933506361bdc07b846b0aa2544ab98d4e523e21a145be572f8d0a16b43a355c985f60f64ae4572d84920b12b95c68f0c0d224e3438892ae53028c24884ca885b19ac905842d005952c612694b0898f184443e442d885a131a9a6c0b926990ba612682e8ae4f56dc9a550d1a1a20d02b2ec68b0dda5972b92c65d0e51194e1f085dd0ca55c8e01e803709994f3e9e78894ae1b5c34a72571d87b20bec2c685930b3e053cb8e8742ae4308eca56571f83e6) (ReplayFast.packedGroup 6 0x60e400a92f314ae2974366983d2f8e225442397f30db62642bf9c039007a1bcc37a855d0686152436497f2b07300549798a5714ba1b34c1e983514565f1c44a8847307160f601d803d3077183c2f75839802a4bcc52b974d132160ae166982ab06f196cb615835807200f496758318cba1cbac17c1991b514bb678a83131e8d2616c1a8959068a261200ac03d006e00e42a68693305e4bb43ad85cf002a60c40098177259e0582c1ac34d06ae24aac19c039007a4b84bd452ed802a00e401e854d0b8660c400985b702c24bb2c18c039007a1534c17921b0b824e42c17c039007a60b6360854aa7a34f44755582b8ce60a424bbc977128e0d1c510582986ae422ac13c5cb0a991be642a86f8b04b0924179572787be0be41cf9726b047010401f86570c9e0b2ac10c5b10b662772b4cc5ab0b66277aa87d57709ae5a62237c0e708de13bc295444f81ce11bc277950f089d53b601794ec962f0f4c1e28b16a1c305dc0bc828b015d43762a086caa1b7436c87084d721b9436e26d84d921b54af6417856286f31b8417d8378800f1e3495e8006b03f0e9c2ce581d88b64982c0dc45f24c160060729800aa5b54b43bf4007800e026294ec4670a324a742b15813b026158ac0cc5572391605e3a9966928116056040808902f9604e3c88834a37308c48dc58118f22025a571c12d15c5603e5ad8b81074229fac06c2170f09602e33f94c8b013310c0aa8bfab00f01e406b8096b00b0b141f4580380ee025ac00c2b524a95ffe12f94feaffb12bc04e400fa8be17d40078446aff7002404b57f9841e0cf40fa57f78cf219fc56f57f5807e010416551fd8d4247f4be057f3af52258aaa5c06f2a955fc6037807106c55fbe0a5856d06d50cae0a1832aafdb052c383836aa57f4afc2b457eb845a584a586c3cb16195fa61cb8c26afcf0e941cd8b66afcb04140bf57a1af421bd2bf1c1710a8d16062438580afc30be41cf8318afbf0ecc5d84007800e5712b24c0ef2c914a6623d9298afbb19748b157db8cca546abecd03d1f9609846b057d78cda18842f657d5859e0b7448b53cfa79e1cc2be9c39b0e5d0cae1958362afa31ba43b39498a28714bc8a1529b8cc61b34308920d25355536323954ca21f443c70b84d7220152fe36694be8e8f445c88284d71c39125624a8746af9f120ca4856a38d0a5a8abdec68b0dda5a6abcfc99b024e259abc7c6cd0cba19e436a979f2f1e0fcc1fa9486af1f5e7c366865d0cf21b54a7293ef2f1e2292bcfc65d0d9a5e7ca8d542d85ae50b4b6247d98fb20c7abccc6652f31550e01d9542a5b3362c4158d889a5734ac69f822303fd48ae37083cd25b118ce4f389e50059145e28b97cf02be18ccb4591698b6216cc62a4633990216bc8be8c688a2f5f3cbe297d10c66145c2d7867118fd1656be6875a8a2f5f440af86330b5e02cc1f3859f165a280450185950a2e31f43b391688a2f1b341a6851707622b328b4c6e90eb6193c915463381660f9c2cf8b2313ce2794319815f22d216549898c6707622df456086d12f795f46be7859f24a15f3e60785af22fa300abe6c64f0e715f2ea8c8afe83f30cf40fc5571808655c2b91c6570c9a5c8a152c68305495f2634387e4af8f165c94d573f875a459299ac5b70a792186243886122a21392898c0c124aa44c23a3c6910a0d0de62d1852f2e7e4cd41bc88a10c7a1d1a910d221240a22328f1c6e323c55ac6390849b2d615f1624a85bb0e715f0e36085890eb55b2637296c8873b0e748a7972e8b0316a42c055e38cc2578a9ffc23b07420f1c3f2c7e52f861ac49ff57c3a3e21aac3f254cb87b2532abe0c65d25f94b5e306860708365292152c3d525d607cc96b82a4af7f0c1412b8392af7b0d1428b57bb9bca06247ad57b9866e0ccc1149392af6f59043a997b5831237aabd9c42f0a955cf689a883b0a5e168cb9e92e6a3c71a048f148778e6621dc35057b18dba53227eec3e11fb95ebe1e59172af5b0f2497257abaac60b62127c3c72b6e5c9c12792fca2eb45d49c457a9807600e419a55f180c600ec01c80612be150b6a16840aaf4f1b5c36d8be6af4b378c0c48f58913f1c6c44f4645879e1912bb7c39b2edd5e8eb429739878a5ce2b4fc52f02aa161244fc5a902aa121cb4f87eb1082227c35d85848c670e2431956e381ca0accb7157a190aa546abcfc6790daa225c44a888f1096211c89a86a10dea0fe4a72578f90965e3abced79d0b9617347d1579da22e173c7c756f982be5be498952098cf248229a3c6d5268d5e6e3e78744af3308dc1b353e98e8a1d0c31e93e8ad3f0904b4f53d581ee04b49ea57978cf21d12bcad4332f2703cc29557918b4a472aae4c6e12b91145e28b9330ad970e6c7e141df8ce6077a9d5c8450ef24a0444c93aa83bf077cb65578f87fe1a829f6c34d27da1022a5fc6d70cba1844a5f54b58cba5a54a5a8728af1b1a142d3873eaf170e64ae34b298cf619f45945789912e212cac557878ada1c3abc2c69109f95e0e33c85b10dbe1cfabc0c4fd2eff11c4228577d85ae4932a84d5410e7205aca84577b8a124e02b2cd5952cb144de1e9913727695de607782f2a77f4efc3c9577781120582bbac1190a993f7e2d98fdeaee715b4a3a57718bb613042a6576d83023da2606c4370992534c2934bb1981a049c5d8555388fa554abb4c1891c39))))) (q (q (q (ReplayFast.packedGroup 6 0x184bae89ab1316018c00a801703fe24842538a5d054a28ecb37829d0c42294214ed75d1356262c03080151242090493991790fe60f544ec4061aeba005449082d71489004ec1e801300765a1c030801311e65d7401d829b22a6274a14dd789285d018600a805f00c60bc4009806111e65d7401b803b1242245c48288ff0da219eca6088c10ce65c8c14842019c3e436415190088027018400a8013120a279433e975d13de198c479803b007a50bc16b8897109660ec35040138026005448b867b11e65d7449086d10a1a25dcac788c08027004c100406589b640ca009c667046e0a6c241887911e65d7400a80130a1a291438a83a90d2e225c44d92f722be28c495385fb077e1d9c63e83572faa101a009c05f002a018c4bb82ed00ca018424f852b002603144798037062a0a74130872919dd0c56333823700be0054031897705da1a24241806500c2127c29588f32eba00e401d8cbf1cba3eac65e831506260d9cb25886b112e1a9497e8a448537017c00a806312ee0bb4344848300ca018424f852b11e600e401d803d0b3e1a8c14d8729040208dc1678cbf205639747d58cbd0626592c44b84b2840325dcbae88df040223a2351c87911e65d742868a4511be1b441d485b714022bb450d44b38076017c0328061093e14ac7d588f30072397418a8cbd197e5d7401e84b309620d9c4358731148a60ec3514729802a00e401b8017007634046928d3106220a84695429b80be0054031897705da1a24241806500c2127c2958013018a23ccbae8039006e00ec01e8df919de36d46ba829b1b961384259826106260c5440d936d11d10a7602f806500c2127c2958013002a031401d80b91b690806286865f00be0194030849f0a5623cc01c803b007a1c54368820125fa1ca414e84b11f7e0c4c741429d807200dc01d8d010626349214dc037007a37e42588cee8403143432f86890906017c0328061093e14ac43c8013002a031400b8063112e223c40f884b0d4a1a7c307829d09be329c21c88430f920a6c1008dbe853b143432f8015002e018c14e82a1108607fc65a49258da25c92030c06110f3129c525975d14ba005449288f3285e225c425983d2b15018643c892b00c224d400a82d7123521e647986cf12560184bae8015002e018c16b8357124250bc44a88472d22244c0ff88f710f259ba495c061059a005401b803b12765f5446f828d125623ccbae8a45002a245c01b803b273e196c33182912e46271a49dc015122e0f244c0492b87622682030d75d1256291400a892100be018c178869111e6018401c8037002600ec01e80c1079e16e449a962f06da29444e983570cbe40547d48e53201e34bc6e28313095a0644a16492b925624d63748767238524ae47983a50da21c5400a805f00c60bc4030836d125631f448b8357197245f44c08a1b0792101c50087f70a5e4e8a495c8f3074a1b4400a942f112a226c423915f1256246c1ab9691080e244c1df94f6925723cc4c283cf25c923ce4a9801511e60b5c02f806305e2129c4b1801301822534495893b017237543a98dd10b5e2502495c013002a017c06084a712c61a442dc962f126a251c4959234928f2504bae895d094e258c3b3895922fa251c2d2928a929b005447983cf0026017c060895305ae018c17884a712c6371c05c893b033e16e4812492b92a6005447984a712c6005c03180650dda1ba4100894d12b218b4994892a9443407c69c82651f59273600a97d505ae2302152c241054926e600a824104762302484d0db1bf237ec26a8df6894f5d744848a4513720b5c48484a712ee23a2253c9cd121229144dc86870e2e005402f8037007a018c12d82370cc20bb48188d39198227e4967886b13a6129c1b34a07802a017c03182f093f300ec01e96c30bde196caef49cd8e7a4bcc3b549b9802a2424bae892087bb0e6c1ee97a0921300ec8a9803d12124bccbc5867900762734366983b13712426484978b0cba19e401c803d306a27e4af88a072f820e542a586c92dea50bc4a34a078d9a4bcc51049f9b06a00e401e89f90b2e5f1c39786cd0da20e54503894125925bd2486c13f23912426979888f226a5e2c33c8015306a2434af889092dee281a486c88f226a005448696f714415e2e5008015122e1a1cbc595f1306a286a964c6c925915e8612097c8af1700ecb43d153138d4f6e1d2934aa52f212cbab4a2b879a0b7494b95e8944f4a5c3a24a0d8cf21a824dec679240d25de01d803d0b3525c633c920723f257a200ad2f3002a5a1c4de983d141a1b344bb85972f8e450c44a88472b7225c24bbd687141a1b34bd0897726612836c1a97a12eba00545138a0d2f1626aa506c0152eba60d45138a0d0b4660f4b4386d5131628ac1e6895d0e864f6cba64977b07a60d400a96870daa00e401e8895108e1bcc37a855d0686152436497a912ed5e86bae9687002a00ec01e85ef0be2183c33688df2f1e23a2b43c9bd002a00e401e8a072eba29442a58c7d0a6a19e451095f1890a165c99349bd807626f48a989cc937b005401d803d259e5d742f789d30c1e271c366867913731b5401c803d0a9a152c2ae89b90a6a1bccb4389bca59f00ec8a94a57868e0bdc18c4a2b85fe57c24ecc34d080d2646366831306225e8200ac03b002a26448a989d893235d7400a8039007a26449678a2a9323) (ReplayFast.packedGroup 6 0x4bf42cb86cd138228d421b92f08d73044446c86971296219c0efc3ad023a044446c80350062165c4e083a7086e39c2088c8b702222ec40ef83a512b2252a0efc1df138204445d888b710c9077e45b81df02222ec435c894b0da20b444f0866325fa225c40a88190b2e49aa35cc24d005e00cc1d5922503ca51ec690822f23c1044616889e103be2444344839b04820f0c3ec894b02221ab435883710fd645544dc89c082230e6c0ef89110fb2252c1e1824105a2278434488b723fe1ae48c38897137204428c3c8b7230d47fe1cd87d9129622dc940889b230f4bf43318111822227023ecc39b006600c4368887f05f253aa0efc0330062077c5d8839b230e252c36882f90fb247fa8c3c249116e461a0efc8b7245e252c1d582ff219a28fc0ef926ba30628520efc2d113c20eac45b921503be2702917c0330da20e948ff88950faa4ff44bd51ff874a1b44be08a2ea25f16dc9b14819805e00d4b294039902a00e2168ca2f263a2704168917d14291f1e1d388d885a344bc5d8865d005e00cc01a8597090a12e44088819102a20ec3e3889723fe5f1c1ca86af0da2160c4a5814f05fe40741c888d9046a094c13582d1122144be517865d245e44bc940889b23fd48be45b839f0742252c47688d8a25f28bc32e802f006648bc488912f11b208ec13787c5112e47fe3978597263a2702897ca2f0cba00bc01a912f1382165c242872f23fe12e2897d4670e3e44bc51f522fa5d625ea913c8b707520e844a5912d1761485e1d2839b16b1483e95d9806a41753fc18987b30f3e27ba009c013253146b60099334a34b004cb58518f802655c2606c0131819077e00981de9c6b004c71a486580262192476c01311d946360099216a30f004cbb3442d802610b28c1c0132d2d44b600996928a4f004c293453d802614f287fc0132bb1436e009920e8223004c088500f8026564a804c0132529056600981589f7f004c8c14fab8026531a7d4c0132319129600984a49d07004ca3b4dfb80264f4a6fcc01324d537de00993169aeb004c9604d2f802644b2695c013244d3496009920a85df004c1774cbf802646b265ec013234900b6009802c80e7004c0394cb98266606265aca011565329e5148a0f13e2280451e4ba184c22912594cd4d04c23eda4d0d74d134222024acc3ab05fe1c8c08e895927d645c42a386cb0e0208a4ab14aedaf365f0252ec19d231d2946099855709ae4a72003c0d5000d21862d0886094971c54bcc4a4580664a92253c50d094d28ee391937a94631b44bf04a1b8e96605a503c64f25ad2806340922e93f31b34a5a43d587aa5b224f7c12d021d0d9e17f83668127125c04949e5874e5f6a2ddc20b2ae512562dd849493b319e459440b78b5e02da4e9c3db27b9273601196ba8c8b1c6432249c785f25cca4dcc7152d4126ae33094a093431b3ca4b432d876a0cb24cac6d527dd262e1e695dc930b00d4a984981808254024bbc01308fe08bc9554037895a56743c78099001600da4b1c0dd3039064e0c98f771f46068c6d641938326435c0c78e1c8327064c0c88df492bb1dd48a682f928de18dc1b84959802640741d5811d02b645c40ec82ee92a719b421b9153038e076c18f8ba1014b004c21b853905de482c05284cc849f1b7c127494d9c3206247cf49478766561a4a0c6470c96140249dc9ad14a620dc4c6492b81ee04b4a304921a3d645ac0f3491b8cd2570248bc13d02761bda489c4830a1e02d42704905808600fc7c78da909ae3e1247fc51f261613fcad4944091f7004c0548073237206b4bb8403d8026010c226922700792086410887291ef098cc0348f38026554a474c45f0545237e017952c9197104c22c84249183118401a80dd02761dfa43cc4132a89210e03580690c59137636c867b088618442fb92cb09b9206e00986c10e16562411893648f8714d49ab9540822f045c0d681768e5300c40178cf48d475c6caa044b38cf6212c40f850d268512a642387dd0db60d1cba683410c1e5972253c4830cf6137220dc23b07325b4a1b3c3ab06610c561768f7707f23d62176c4052b610a8e01993c6853b0c0c19b409384aa02fc0494063907645e48c34061802601cc94a822f0e19017e7a78d9909ae3d3201ec44d284611442fe85028077106caaf4037806a12b4230921e802f191c3288294802b16e4226401380c2004c00a803b007a017c47d88f70bde43fc00b80371182246c48b92db0c421fac489884b0cee27e200bc01700c6018400a805f11f60e6c009803b007a17c487f865b006e26e418a951a80c7018400a805f11f60f0447b405f802600f402f806321fe00da031c3c3002e0e6c1208013306e0c5497e86b125a645e43f982ed080d017e00a805f00c60bc4151806100260a7446543158026223c44d917922be0dc420382f506865ea2176c34330650a8e17683c305450bb601d803d0bde183c9678237059e005c1d3866500c21c544d089950cfa27e4a60886b0d5a1dd43e1979909521cba151c017074e0a8c176878113010bb601d803d0bde183c00b86b10d9a4b4c63e87eb0c4249f44c091d114610a8e01d803d0bde183c1678017074e19f44fc94c110d61ac4bac429d876a597a030d2df002500e644b872e806f0054bea89cd11bd005e009803900764b74bae89ab140e00dc01d8017072a0e6414688e8802f)) (q (ReplayFast.packedGroup 6 0x19f416b865d2ce61fac44b92d3085b1ac4be0441faa5202ba1d5c7730b7509ae1d5901d049a0bfc9c7866d03ca593a0efc4c1014610b2090c48d083d000e09081df000609aa222c597275d044633186b8800b06b403940038222000c0024039879a02ca002c039138a15b421b84a10cd6534c2a686291172046403980a91819000e08880390ada000c3e0888f285e111422a8005115624cc46284370cd6454c396c1db014a1512002c005076a32744674445872a0e9c1cd8005115624cc4628865125d001616c811d0d9215349c78437119d000e08891350072000c96684a113ae57a44b44003904e15b433b80390c1e18ac3148003000a1d9c024872d0dca17dc3988445136d1cc649a87670ada00d489989b3086e155c874472d809224d43b386290c56183c2b6872d226625b2396c969088b00bc01a84371aa622cc47d4003a26a19dcaf48002809315b43b380478dd21c3a002c9d7263a284489989f28007209c89a80050006012402386dd2f1a4b9ca53888d10fa11143df81f488ab00bc01982dd04cd00e601c86770cc61ae44088597102a225cb92848510761abc2be85ab0b3e205c439845514221d9c49a92cd2612183cb0f869f0a1a240a22ac6630d72204441d9790807300e41d383a51172254447688dc85a311d4295426b83be15b4090811104d645f4a3a934f10561154396859f0b6e0b4433b865d0e6224fc50886d1074a5ec2398c731024e24a2398c3a50e610b462b6947505a225423e1c22906c50b4622a872d0b6e167c36887c305a21f4489a926f14911cb62b6872c8f871f0c1d286d1115e22fca3592f90cc622c23e1c56d08aa14d42a3917d005e1f0c4d78a1113e6436c22181751ab11f0e33f86dd074a1b4401983d323e2228c3ea93fd12fd11562b694750ece115452488b912a21b7433f83d30da25c9cb72899f2306237222ac56d28ea1f0c1ca839b074a11523e1c7670ada51d48be8731127e24e44b0892926a616c498384431266229440f84a68e63197401986d1285e22543ea93fd25f2263a135c56d04d60b644a283a50da200cc50c942f112a1f549fe897484d71c5408885dd006614b44fb86e304d6251436883a5178e25d2135c56d023a15348bb89f7116a00bc019803104d623b44dd88d50cc60e9c398899d047609bc3e0917925b625d2398c11d075a39dc2ab8e728e5b1f0c8bf44b987360f1c8f888a1229a1dd439686b1228112de29d91a488ab22ac86d892e865f0f0cb38426b823a00bc01a8031086e454c2a58cfd03ba028c17741df8242077c4718665022209ac50f8a050b4a0cbc3e389ca865f4c7425089e90c1e2802135c12103be238c1d38665022245f429a89e904d61b7497c97090d621b444508957229a5be420d89a484d745f44f4812103be238c1d38725022200cc0188a550b6e281429d9541088616bc22a815f21423f04744832f0779077e45d81210222077c52a826b143e16dc8c1853b134a0e6c502917d13d211540178033088616bc8508fc1050a3552135c12104d6272c33980ad117610dc606806f2c0909ae45d802f006a198c2cb84850972205444b88ed12ae1b441d2873083bf1b740ef8a1f117609ac1cd83a5134a25644ab426b84d627a49f889cb0073198c2cb80390d7109ae45d978d242a22844e588ed10ca255c4d283c712b9077e33f86dd1176460c4d2839b078e47c4450914d0eea257489f8957029e4894b45860f13d222dc502412182425bfc8b588e303be5d7c52a41df8cd245b4ae083950766255c0ef89a48243293c2b68a4f022200bc01984b7126a296c8be8a250242239c50585a30a5e290c16e866124de229445087c52422099c1358399074608d432189a9251a256a090ca0b096e24d452d8111148645f4512867f117a17742d1852f25ce2294450884b24224c7433689d1090a197c2c2814f11da236430785ed03b60784488891f2e9e26a41d89333094a5a9409085469223053c45e869510ce05544d44867a666219c8da48d9829e22f4b0f891f0d2a05544d483b1266646d4a318867860e34aa25bc9ed10ce282c4c484a1259a274452d88d9114a205425b8a4291b30f34b9744b7805e00d4241865f0a1a12da433c60f1486219c4c448b7a26648143e6486793da04441e582a9123e219c52d93df0886282a433c7672612282c2db8a0114490aa61e582d7055120662db87d9af9a5f423ebd73b2b411f1e8e591d90d7300bc01a84850b2e12e2168c03300620e7cb8841df84760be4017803300625c3c1e387eb0fd21f143ea826f063e1aacadb4111822228e4ac381111472077c1dc894a83bf044451c81df0d9e5bfc51a41df872a044451c80330062077c18f82f92fbd077e1ca8111147200cc3eb87c522d60ecc46c8bb1047626ac51741118222236433282d113c200bc01986b9112e223c3e291350fb228543e3826f03be08ec11b86ab0da22ec4488978d12965b3c51f47c782221f1a0efc7d9142a1ae444b87c50222236433282d113c200bc019826f047608dc5d889111032077cb679163147d206635c8033112a1f54018894b063e0bdc4bd47d98d7222543ea88970f8a044446c8665005e00cc29a922704de08ec5d896f9129625ec36893fc8d73044446c86650d2e252c35c8a1528ea489c97e86cd0ada28d235cc11111b21a5c4a5811d0cca1ae45d883a10e5e) (q (ReplayFast.packedGroup 6 0xed40b687830d8a1b2436083350fc63e7c7cc8ebb0b7e14fc07c979d1efe15ec2328599093e4fcc6d680d10f091f8e07685cb0a9a1c4426085e90ed60b44348841e8f07047416c854b0b9616fc2608fa31d764fcc0cd8dac8abf04749c181790d92020c2a592251005112e181811d0a9612fcaca8df8887f1014002869d023a10fca2182d90e221b249c183b50ab60b8c225455b887e38fc74d85d11d1d112e10d813f08d61bc4ab7883505ba238c930443f887e17342e78e94887f38f42e58e44843f0af4a4141b59a1234042e58d02801b062c6b94005823a0c2c00281b5001a3d5c73680db026a043c3cf879105ba087c0c08ee4843f05b48448d45031a2ca49ca908d00ee12bc6f095a320fd00360da800505ba0b5c171811d080a390c1fc8f75043243ac9f58f9d001a3ae420283f91eea0fb40cc919c801b1e4c3cf87910f321e240b68d1d012e0274006807500ee12bcbfc8dab1f223cbc15e80e7018107ee0ca8daa836f060c6bd41b5800a06d47ab840320a906d6b3c8005823a0c2c0da804103f639b40db817302ce3514772908901ae03e403c810d0f3e1e44a7a9555282e0984257906d0f0641fc0788475000906de08e8e6d00824e0c19c90550d861b2442b821f232606dc3028d4504c6035c594807500ee01e48078de11dca112cac041fb843206d408e81fb02e6059c21f87930f3e1e4416e82e315c6115c2ad855f300e453c787455f82e6453c6b5455b80821b243608537066a215c0dc919329060bbc3028093089910fe7148ea306e306642e48ea083f706d4020811d270651e419c86c30d920c0442b821f2326520c30281b703f60af41b887930f3e1e4416e82e307fe352cc018de886e30ffc73c41fb859a04741b8843f0f261e7c3c882dd07f207ea0dbc11d116206da21fc3f91cfd0dc608e89f30a96105c01641fb9a9e601c77941b7a8320b620dac11d036a39b43c9879f0f220b740db817302ce3514c038ee4836f4e0c364914f212106d61668fd727d60c2c09891410f2603dc3cc87a10f4a1e243f182dd05ae0b8c1fc83ff15c6425c763833d2ff204a41ae81fb036206d40db86e3087e157c33b85f710a6216493e914d105a22241b886f30d5e156c2d2833d07da259c8d68bae9d8f3f9c0b981671a5a3b1c03c8b28a12f1e4c3cc87891fde425cbfc8173001a353a8a7c5cf05b145069f5811d07f20ffc73f8e791d46059c71483ed03321d4c750513b8f1e1e7408650eb95c6390a7f1c27d2ca13f5e7eb90eb043608347f150eb9fae3f4c10890169faf083c10e82191fad43a67f2820d20314396108821d1e513f06797820f1ead3c66a1f88ca9cef0874b554e73a02a41f434e908c86a30d4409986f69343177430889a09ce310bc01646f98d9a0e941ab86f92a35359e75581891b0d354e0cb818127a1348e0c08cfc9a430aec93c4cfd99fa0654c174cfd9afe067c75b4bc7825e04b47184b29a77e025a590c1710e6d2c6e58d8b211ace12ac6a94b21895a12bc8754b1ba1ca3584258911295ab1d1c26c84d51c0d296e2308036944311845714615944218545944a55a88a40f2527c3ff215929266be81951c551df611d839925b61df44d54a43869a28aa51fc42b005928e621785ee946b16e4a9f47bb82aa20ec8bc87bb22750de60aa8378945f175c2e988f3828e03c4479457f8a5e16942bf4a258492287e3368658943304cc2ab8566802700fc0094a15844e09ec1794a1193de1e7c3c887b303a2073c02697fa940b11ac10e86f127650006255846101b2146441288230ffa1e340009416837706ec0f349f78d9215124f9c089011e0b1a4f6c46b027a47224f4c03128412786071950d09f25822007c789101a003a079c0f308fa14aa2a4c44d267e14dc2a449d78aae03dc2b2424f85f20e5c368824e9037206c2a349d1a9221a7445b49cb826204bc204495d8b5225724e2cd8303123a92010c0230041270617c82fb16ad26ee23385689373039403949b39366340406b8e5c9367036406f8cf8935f26bc68080dd19e926be06c80d51c7926a6245868d0a0100860108308934b010411280728d0f19e43438a70933f183c94b499d8cfa19ec33b8b20931f1494291807292ff192c323803f0086141a4bdced91e061a747874861888621824bac64d0c8e5fd24b6c035006600bc6914969955e2ad48998ab092c33d2478c83111c6d00a6014802b06110f5656a8a6d07aa2a524aec1551d6e25660c48d8e92af2ee417b8b6692a30aec28d86588e4f18d435787270af9252e368839f2b9124e624c849b005924ce06480c7004601a40ff492f83023d1248fc2990be607cc5838dc307ca031c76480e303023cc2488c60f2599240e17c839706e123ee24c91a4916722cc16c48e7a91e210246ed58529952366033836291ab44f49bc93bc8a9f1b648f28847273a17dc2a786f2918b0d1c36d86f6894719e411d82dd078e0e643a08731280a21a425148bd911e5f4a45dc22b04620cd245cc66723d922d6231842491670eb425248b1ae8a151a457c3c723e2453c9de48ab8496560a446c22d04520a3243ec02f01ae4982439c65f1096128c426482781b2555240bc39f12b90dd611d974b0fd60dd2408c2dd059e2c6a3e3c1050a8d1efe80496748ee71aec1b94731847619e416e97012bfd1ae624297c70b2e53122ddc2410736) (ReplayFast.packedGroup 6 0xfc2f6864d038a0bbc03a944a97431284168954d0bd91eb677e8d5885bf11d465f830b13de1e7c3d987ad01ae0b7c69393d91a591eb6185847513de1e7c3c88031197e54bc5d0803f00e608243d685ed0c9a07141778075012e09847e847ad9ac6355c3d68cb8974327bc3cf87b30ab6084c0e8950b04c234b23d6cd6308ba355a2adcdb7032a3b02291c4eb1a7e156c7268d091ca204cc06b8ba089d73a646838e4b1c9e3a2c09980d704c2117452241fb831a39b20dace87000a0c9c1948509023a0c2c292852303f615742e5814b0b7e32fc27581b50f5a339c27782e31de51eb609a810f05ba0b843cf87b303a206347e741b58a1239140da80db09de33fc6848d7d1c9a3944097826105421eb2275c5230a4a052c65f85bf0b96147c19483b50a1205b49f98e6b09d6339ebce8729833e36b2275c0db026a348c16e82d71d863c3c3d68ec883f73a1c8be8005064e0ca41d6811d06160b6429c81fb02ee339c27580310e5233ac0268d7299d73a3410d8ae308d634640288f208e53036c67544eb89d61ca47168e3f19ea390c10b826103a211ac09980d727c5339e29c977689d704bc06d8cf709d633fc10d81891aee339c6bc846b005e15548e44cff831235ea0fdc0051d0e14941938329023a147c26883b5061605b405793f300ea3a6c6c0812d021e1e7c3d981fb043633fc06882df03a2365267fccff09d633f20fdc1fb1d71360606d8135021e0b7416b82e10f321e7c3cb87b3017607440c08d809d373a6c7228e210b8a348a74dc181031235b20dbc1b71c513a5e07b81289d0f00142508f071d0d3a367918d1d04260984acc8ae29d0f1284002832706520eb408e830b28ea0b642a68539267e0b4406580e701da05dc67b8ceb025a043c3cf8cff1e4634741308a1099ff04b4018821b303635947c14ceb826a043c16e82e10f3e05843c887b300ea074404b818919d533de2848e7f043634fc7438cf70b8a3a6c7468f471c9933de0978d3f043633dc74b81911aed33de67b802f197247242aa8e8899ef33dc67f8f47806632e2783c47b0ada58cc2954ef3a3663bcc7c48efd88be2b8a779d1b321d63c8c68e8f2f036656420dac1b51c89113699f844d083b10742a541b581b63a8c7468e4d036a394422f812f17413b960178cb89d8f54d40b04e878e52156c65c8e3a9cff390c74c8d071d16392c06d812f005e11742ab8213239139b66918f0a9cd739140c08e2a9bd306047144d918312387a6b9c04f1a8935962358ae29a9f01dc5944d4ba01e00b40dc83369a8b04b4087879f24c221f40688ce89a7f11ac22f8e86999746c47cb8f8708ba43aa527cdab01a243aa0c7cd531ace063c6c84327823a001419385d1028e1734a2182d90e161b241d7c3af066d230e16e82d71185186607881470b9a047416c854d0d9211d419b8229244a0fd6a9a8802864f001419382ed029604740bf80ed08f632fc2df83f5087e086c16e82e30c323da4798920b15c63c9422f8229231e3e2230cc4030c07063485e443f9f4a100c85f43f5823a0c9c72284031cf50c9e2e582ed823a05fc0bc808305b21534364938f1005060e1fa8f46800b10fc002869d059a0bb483d90810306453c2e486c91ce64e0c0b381991dbd060e08e80050d3a10fc7358ccb2102086c166830b1e9e1a6409a810f0f321e7c3c487910f660b7416b8403209e060c69f9395012e27a4258800908d6117c309906710de07dc83c90710a7e3ec47f091770c060c9a0c1c3b9023a05b476f8183030e376c7398a1b0b821daca21871085db047421f800505da17442e685c71cde4214847846b0abf03dc2aa951285db10fc002821b023a0c2c52781771a8a157c7ac8e6f1a8e04d408787990f3e1e243c882dd05ae0bb404b89e9001201dc30981f71bc63f9407395688abf10fc0028a4f1a8a04740bb855f076a0ee410d93eb0616172c2e2947528860b642a687110d8a1b243b583350bd20b746a78d4b0c323d4409c846b13d1186609a89e908d618648418acf0b4a2b626a5ce3307fa352c7344d4f9a2a0ff469d8d4b8ea259626a2c0db01ae3452527c55f076a05b43f18f591dce060c6f193f30a3e50223f1c3b5077204742e5944305b21b1436487e30669157e08e855f02fd1e0e34e82cd1ac242b447b897a887f1e0c21f81370616043c3cf8791000a1a741668d4b1a9e35946b080d7149e059c6a2897a949f1a745274d65826e0c2c08787a3107255bc3cf87910d3a453c2e786c91ab64e0c06b81671a8a3bf26a7c005087e1e0c6a5869d02e64e0c364914f149d352e09b830b021e1e8c41c956f0f3e1e442e885cd05b21b249c1817302ce359478380d71a8b0b74a7a485988ca2b8a3c1c43f026e0c2c08787a30fe220e43cf8405000a086c34e811d2ade1e0c7c591a11f1a15b42e0979d10b20ee41da8d030ed6345c6a2853f1ef621f26a2c0d7026e0c2c087879f0f22086c2a58ae305ba1864309809715c2239403a842f201e466a681c3b502da3ac42bd8599093e4fcc0cd8da290b31a74416c3ff1ec11e0e21f81370616043c3d18839000a55bc3cf8791080a1a7408e8783105a0b6468c86c901ae0cd40ee82dd012e01d403b82ef007e3692416c137021e1e7c3c8821b0b96347c06b82dd012e01d403b887d1b5a117c14b8f888f070c2c08787a30fe2086c08e855f0772)))) (q (q (ReplayFast.packedGroup 6 0x1a740c78147036a0b642a686c9066e08a41b88263006204b43c9879f05b643c416fc2e330350b6e3c987a3107204b423585c90ac6155c2aa90f484c7047471285c903323a420e7c263039e013c002818f023a0c2c0be83290b9e037c16f89ef0f3e1e443028ae304260b6c76098071a4d181623385131ac6209c78242df81be341c74e8e4b1d3212bc10982610266119c8a44263809e173c002804f031e073c16f80e902e6037c0a3811d05b21534364833704520dc43028053041a21bc1318ffc90df03dc2e495130aae1554881460581ee2b8ca92842988b643f21b8c04308da01ca16fc11d06e238a20e7c18f036a001408e830b1e023a4c07c810d0f3e1e440e78d5f01ae23dca7a90ab04c20ca47e441cf85c606d4002804f01d2051c2e7811d1d26510c2a6910b039e2b8c1068ff904c710d465f41cf88ae117465f952f21ed063e002804f028e06d408e816702ca063c0e7869d04363a546b090ad01ae098c5718b2908ae117c03b90f900a2383c0218fcb01c608a403941cf861635ac75180d72232448c85f84af04c602743c7879d13dd063e02785cf031e073c34e804f02ca059c0da811d05b2510c2a685370a720b8c10d82df0f262b8c3cf846b08be1e446ad90f1012e010ca9780751a950b7e10d8ae308d6429c1318d5a831f073c10d869d009e05940b381b5059a047473a8d0104c6173c08e81651a0200bc4d9816705b2510c2a68e8f0a6e14e423595a70f1e025c03a818f2a5e18120e7c04f0b9e00140da804f05be037c0e7816502ce047418582d913de14dc29c879f0f2203dc214886f1ac60b84a92486f81be2ca404e8075095e144c0c78ae3041a400a214c0df05b654946b1826321650b7e0e7816502ce051c08e830b1abe42ac88880d704c61e4c594879f00ea002403b87910f6621bc706809d1f9200fc07184b1045201cc8718457116210a457185391a9608347fc41cf82ca059c166811d1366341c74e8e791d26098c257809d0f1e1e5441988290b9e04742a68e990266119c2b185190aae134499f8e8a809f06d402781cf059a25ec0c091a2839f06d402791a3000a0b3408e830b1996073c34e821b1d2a04d4087879f0f664e341948fcb2fb207420e7d1a30616073c19482de999706d4027816d039d0b7e06d8d6b1d4604d416e82e113d256647e841cf839e468a027c11d05be05dc16f804f036a04746658ce70d3a38f43c987a30fe233ae2e091652f3a340c7c64ce799960b7c0278eb90b8206647d04ccb85be013c0028707029606d408e817907720ed419483230ed615ac2e0871f19961a741fe8ce70e9a50942f74ce783023baa665c71f03f6038404093f3197e030c47f966f26362c1e8bb982c85bf06d4002811d160e332c185817f06520b7c34e821b1a2e38f478f80d700a22b8a665c005036a013c583811d19961a74185817f0652170467382dd031a35745088fc699cf1a740c68e909997036c583804f036a047418585c11996339c09a810f05ba0b843cf879115c6063428993951ad1339e0c68ea09997063488a4b07800a06d40278b0719961a7408e816d029615ac2e0979d033e368c01f80e1281201cc9598229053a45c4b034ccb823a390c3c9879f0f6605b47b3814b0ad617047d0819f1b5600fc0708073197e08a479797ff1e452e861148336960f05b402781b5160e1a742e08403031a42a2583c16d009e1704201818d2175293e235944e85bf0b7c7468e428ab7098c04e443f808611b4039977701e9073e21f869d080642b20dbc2e315c5013ea3a81b5000a0b3408e830b288617542ed82d90a9a14dc29c804f0d3a086c2ad81cf02fe0ee41d683292eee03d452785232a5e181401881b7237a3512302cd3f0c09293e10d82cd0616115c2368605006206dc6a24605936634047478ee51d09156e08e854d0bb617540bc973f0652086c27581b7237a3e2c7588ae32a2a03442ab8da32a0a3e020dbc30b01b604d41fe810f036e1e7c7dc9517218913ae71281811c79073e0b68083031e54bc27581cf0436036c2018d65214d13ae71e84031ce9073e7c091bd1f1603dc2ab9512809f0b6429c811d0a9a06d42ed85d5288651d400282cd06160b7c027817f02ee0ee41d683292eee03d42ad85232a5e073c275455b88ae11b473f82e115c5148e65f822300ce0d843b585b90e9e1d4c2a493110c0a467c583404f836a0b7c16c85390a6e04742a69443000a0c2c027832922ca020c0c7952f1996148c01889ef026a1e7c17084032156258c8514523880639e2193c1dd05dd063e0208d4a809f04742a6843505b21b2408e833702da0eb40da82df0a9a176c2ea9443009e54bc0e7818e85bf036c06f8f90839f0c2c4f7879f0f66332c16e83fd036e3fbc9ec8fba836f1d4c1f6418f9bd2390a027c11d000a06d4a2185d50bb60b643648337077205b402794750616010465f809f01c20bbc0d8818f13de1e7c3d982df036e0b7426881cf1b0236dc03f8ec085bf46f47918213149d06de16e83fd0b7a073c3a98fba831f06dc721404f859a01b41b0876b0b72286c3a787530a9218148cf8b070ab6084c0c7804f01b6293a0c7c18f199506d60da85cd064e06d416c811d288615340788005028e11d465f952f02ce05cc0d383230652142418585d10b8e148c16f89ef0f3e1e44171821b08ea32fca9787ad1742) (q (ReplayFast.packedGroup 6 0xf5667b86c9023a355c027800519d61c2408e854d1a9e33dc36294750dfe0d841188343020e5d842758395075a356c5728d451186108430785db0a12356429386750d16197434f886d10d6479440982dd12d212d41ea8aa49ab713ac1d6804f000a33ac384811d0a9a353c67b86c528ea1bfc1b08231020e1a4c2ed8d5988f2178c1fa965902ed13ae027800519d61c2408e854d09d633da6abc3b5271d0b7e08e82de9a9f00140278ceb0e12047467b854d08f214e4a3a83610462041c2eb85db05da0ed41d683f502ee16f44c7801902c10fd607683f499ef013c0028ceb0e120b62675cceb000a013c1189393023a1534002804f0bc6181464e83ad076a08c48a28cf7020e33fa6a5c6c92cc22b7267fc11d0a9a14d436086c50bb658cc168868d2cb2107c0bb4cf785b233ae002804f039f052ca40404f839e15b402786c927060ed4002811d11761b040e7847f0c5a33ac0a481af00e634044614ceb823a013c3648335000a22ec0e7847f03ba17943169383076a1b149f5810715ba230c1778cf702ee33aca944cf7ab2a33ae3458cea95bb1b04362868f1a020bbc55ed529012756540bb404f839e15b467f81072ec20ed40498ae5023a013c2a580050bce0cd436181cf27d6183c2e1976319ed095616e82d714e5024e67f804f02e6059c08e80050a96045c04982550bce0cd436181cf02920ed423f93eb020e5d8430782cd035e170c2e689a52a825d8c1f682c30cea51041ca8d4b05ba2b7432e978f18b62af26a5c2dd15d62b645748ab92be22b3a6a2c691274d34fe944875d0c8e58124f9c2dd05ae29a2027c04f13e5299e16b8a6693e7041c9f583e90629013e0e7856d19fe00140e7847f059a013c36383b527d604742a58117004a17fc8d5947f0bc6565469681768bff04742a585e30bfe05dc68c8081290917fe04489f30bfe0b02027c005023a013c19a41178bce045c19a4d2d883e54a40dac057201d045e0da8117228906d634781b495bb2aac2b08a9a957b55f43668abd15ba49fc5694d27957214345614d198d861b1c316842f0d1e3404a94900e9a0f0b6c9f94d039cde351c6a78de28d730b3435c4d018d1e5a6a67fc005023a013c19c4cf7967e0b7416b978f14e533ae1f583148d734c6420183ff1eb1045e02d8116836b1b0cb4d8117885e403a083c005020e08c4bf6811d000a041c3828ceb07721dac1918329075a0ed411881b528ea0b642a694430a5a11e48a291530bc633dc57286b9022e05dc0d782628d73053c16e82d714e6299c53686cd0d7133de34597bd023a1c7cb30965905de045c0bb8cf5835e54d2675c1b5023a1c0c302800499cf1c7c345959521fd1c0e2e7817e820f041c1da83b9059a00140e787030b8206d408e85cf02ee339c572855d27d60b7416b8a7314ca5dbc5314ce7823a0ee43b5871f27d61a4c67386c90d8214d419a85e52cb1339e1dc876b0d26047438f93eb009e152c19a86c30602178cb2c853d0e72195c9874ccb8d920b62437cd6d03123882395c2550e560b120dbc11d036d06d600281b50e0a08c443783b90ed65fb44aec71f023a0ed4118854d228a1a2c64e85e32c66107a437c005036a0b3414e478380ae027c19340d181a2368a14ec11d0c0a50dc14e804f03ca077436085cb0b9e459404182ef00ae5a6c6fb864f24890a7608e8337053a454c36186c90602152c8a7842f02f2020c01680572d361ec46fb4605823a0b642a684eb8d920b7e2f38336836b00140da805107720ed40b68173039e11fc381876b0b8215bc16f822b009e18b413185370a720774bde809f00590b7e9f5811d066a1b2418183010a960b7c02b809f1ce10b7e181811d0d92152c18086c32a821c7c2848005059a2694131805b05b64fcc0578025010a178c01e841f09fe1a4c16e82d7287229a44ae8a6485b70c0c36480a31bf1098e31697bd00e5073e08e8005036f0b642a686c9036d06d6002811d020e0ee40da83351176013c36281b70a9a11fc381876b0c5a1a2c0ee85e52f7a54a417741b78bce0cd20dac11d020e05b40b98005036a1b2416c84eb0f261e8c3f88ceb080a060476f41b5823a063c36483350bce609a0c7c5cb05b1041e0028051823a4e0c19c86c9009f04742f3854a800b0b3408e830b000a06d40c7805112f6013c083869d1d2a358407c80d7021a1e7c3c8878329ea0ca4bec4107861635ac75180d701f204343cf879129ea23dc1308fd1065242fa027c1b5031e0b34028897b000a013c0a3811d061605cc07481b70d3a086c74a803101f204343cf87b3025a041c0e78229231e0b7c87c41cfa15a3a5419b82631f95041e0db869d023a01440da8e950062086c0c782cd12f60c2c886846b05c6041a0dbc04f01d205cc0da818f059a01444bd8005028e04741858ea301f204343cf87b3100e06dc88c80df22460b6c114918f220e116c43c8ae321de083423b81ce85b742fc75183371fa2098e364825f29fe22c40e7ccbf265906de185811d036a0144751818f059a25ec07c810d0f4620e402780e902e600140a382d90a9a1b2419b822906e2446488f91070272119cab3405184c6073c0278005031e06d408e817d0652173c10d869d05b606dc2358d5b00a23f1216dc21b059a26cc7128d011d1e3924017846b026609849074263809e173c08e804f000a03a40b981cf0436) (ReplayFast.packedGroup 6 0x62c6d995171be1148e70689bb0eed003608e800d1c6e06746b7400d823a0624006429d853a3eb2028c11d05b21b2402882ed00ce153400285e50bb6175c29181772b46204a291c16d0a45179616c86c900a2019c1d683b90a720474a3a8093000a1dac2f281772eee0474002809300a20b64364806707721dac2f2817705da0eb429c947502c2023c3ce82230f061d44c024783823a001404982d90d920144176806707721dac2f2854d288608243c185d500d201c4b3489b30a551e760f183348f0717142dc933f0d4e1b167308e5d19f212bc43546a78c0a46f46cb93e715c518160c48dd31b9a293c67645e5823a15342f28a1b0102200c2ea45e585b21b24033816d023a0bb41d680692886153435385d5100613043f1808505a2088ca8e869130090bb6113822d0669019e08e8ba127050146033805105b214e408e854d28ea00142ed82ed07ea0eb40bb96130bc9019e02882d90a7251d4002811d00ce05fc0bb83ad22521796bbb881280cf04742a6800500ce05b489485238bb6200c040879a80cf019c16c86c90126001408e830b05da0cdc6fb95b3093e3d148208e67209640f4409846b13de1e74a2b405185b214e408e854d28ea024c00281b707720eb43b580510a4617940bb9777023a0014049854d05b214e40db83b90ed6014429185e502ee0eb436486c5288651d40b0860501ea10d4a9a46058ed6171423a953501960dac19a85e92cb21d443c188bb00623cf47a18f331e8204b42aa8a048bcb05b42f283f588ea0fd2291c3ad023a0b6429c86c5288651d4175961305e6039434985d500d603ac3a985b902ee1524b2c81610f9219340118203059504ae08788e90f3d014604981b707721dac1d682d90a720474a219475000a01bc033812b225218140bb805106520584044852314a322ec4aecd97033e3d0245dc18d2c59148e18585c50a461d4c4ae810f0f3e22ec0c4818b1b8d27167328e471cc6397c67c8e310066085c235855501aa47224d9c0930941257671881891ae122ee8de8d971a2646cca76486b9cbe39744d98d7114a2396a3c1ce532bea395a302d12907721dac002816d0c0a4fcc35386a999fa27140c3962c8d4f1d4c1934605a2521dac08e854d000a13042f2c5d50ea6286c193cd53138906de16c86c9023a05fc0bc833701060c9c08e8057094237da049c04f036e024a16fce671a722ca403b8dd4836f0ed430287092521024e0278005036e1c1411883610e12024cbbc811d0dde0c2c8208e6713de04e43d18839035e15a465e845d206d024e02781b704620474002870506c21c242a682d90a7211e4364947505be0eb42ed97eb07ea024c40941b7809e15b40db429daa163f620a6c1ad035e01ca049d77702ed014608e814c809f013c1da8605039e0142027c09304624e4c3538093053a0ca408e86a90bca013c175800506161e0c29f8f451cce3eb409a810f0f3e1ecc40390312a16232c7ec8601206d1e0e1d6811d0d5215342f18c9d19fd1a9e08e80930d4e1aa61189437228a1532353c09304625fb414e83b90ed61a2c1d685e50a6a1b043628093023a15344ae81770bc659622fec6a90c5e1a9a14ec5e50d92013c1758093046204740028605066e05fc23f814b053a1e0c40d80728bcb024c11897aa8127013c08e8005061601441dc82eb01261b1436485370a7222ec19a85e70a9a11fc31685e503ba17f40b38675800a17fe2e185cf020d17f633a876b2032399c8188137021e1e7c40388cb206e010c2fe85fe8ceb5ef434585ff957a00b2049c04f00a20bac9f580050cea024c0b383e92052065c76c40938cea04742a585e7066a024c03486c3009e0bac9f580050bfe470c06388128ceb04742a585e7066a024c02d83010d8e0b64027805105d60ee41ca93eb0c1e00143b5914f0b8246b443585e3085e10dc8078add02ee565433a86910ea22a94592d025031a3cda56ec3b90ed61b1c175839502da34b49f986750d221d4456e8aa5acae25a45528a6c95bb4094766819b1b8d2a961e483c3176929b65928b2f166a280459c49698cba1b348fe486ba7d60fa495345ff87d6045e80c8f4507f640a2049c11d0a9622c421b842f0bc618b42f3833506020c0c36182d9009e014417580050ade024c43585ff022d21ae8e1844d29a9045e1758005023a045c0bb881b201e0224409481b807e204e6ea81891e89045e363816d1a5a0fd4327868d0bb255442de4093823a152c458842f0bc618b41dc876b229e098c87f8ce7013e05da027c11d009e11fc04986c9117618b408b95630669045e3608d01023a1b2445d847f0bca077456e82ef029233d2049c04f039e04742a585e7009e001419c81170032024c8a789770bff059c275c5c3020f3b640cc9048812704742a585e7066a045c9f5804f08fe024c112822f0bfe46ac363811d0a96178c39540938bce047419a86c7022e013c23f862d0bc61a3c68c8092809f047416c854d0d9211e42f388bb0c5a0cd42f193931a950016002804f19d61c2408383d5876a047416c86c9271d041e1ea804f000a33ac3848107023a153423c84eb118606bc40d46ff85ba0b5c53644eb809e33ac002870905b20d8408e83d50a9a141423c86c928ea08c4083860f0bce188419b83ad059a06bc40d919105820fb449a82dd11a6235c46d8a0111a112d668f8b291c89))) (q (ReplayFast.packedGroup 6 0x34e42e48360853b1e7c3c89579032a3b4a095c00d0256179414e80668bcb003409581a3000a059c2e885c7020d15ee71181991cc50d8668581991a69068e08e829d05d904ae0c9800d023a001409580670d861b2417f82d90e06170cbb183ed06be40a482481a31ba90d7e113822d067104ae1048193001a024c08e800506160ee41d6816702560b64a2186c905da0ca41af836112f6399c07c810d0f3e1e44277436185da17243b581e30bda0cd4323864d044660143b1435f86be1c42194c36119f104ae00681670326024c08e80050616173c2e1812b065113be6ea903d2af24112095c20906160bac113822d04420bb414c86c30d92152ca978a49096e04ac07c810d0f321e5c27781991c3913bea05819b0e8d12de6b08cf31ad6034c3d6432992f6399c81e8dd51a72411407c913b2af104ae7618ee71df63c3c194812a889755dc4138dca86c333b469b8d3101a61812095c13702550ca606680d91b19064e00681730126064c30c9383053b17346654193802600340748093023a06b414e81930a990a76006977902ca19d20c9c435007b54d425080ae802700340b281730126001408e830b00ce1b240f18339044608b48a7897b1cce03e4086879f0f660a72006c093000a0474185800d002601c4104803d02ee064c04483270652568c2e583610896206c0188135021e1e7c25b80d5031a411cc0d9034896f063469a444b89de11321b0c0051e890ca60498013023a00f40bf819302ee0224193800d0412001421083610652399a1b0c4210ada04740bf8177077217043b5886b06c21d34474818b1649108621080d501ba34c2210cd1301b23cea1b0c71f096d0c9e02d811d044e0bb451c900e8327003400283270b96064c2df836083270034009803d064e172c08e817700d2016c038809305d6088417686c70d861b2418183010a9616fca97844b0a56108415b8192889734ac8bd44218d92112a193c11d007a05fc0098093000a15ec3c182db04120c2c1938329865223a2193c2db045a1f8a16dc2db08420c9a2bdc013041200340498005023a17042bd822d036a1794435457b801a170408e857b0a45179645d88e88af700f400685c101260c2c2f282db08425e740cf8da2887f10fc6d1442181b2034c67443279a2e03346d142db81aa03740678cee83ab40441fd9020831f3cfc7528f41017715ec2cc403d823a004c01e80bb27e602044e2816d00d2016c0c781d5066a088c0e2864d0caa19441288afe831f0bbc2a58103147d00f601e8005102600f400989c502da00340028326801f117c007403d80260034034805b023a0bb4361803d04420b6c057808505d6024c11386c90a9617b432382cb0c0e27140b691c508420eb4104830b031e16fca978501149200c40fd8135021e1e7c0c4818125b2258c6c641fb9d7606546d6418f8eb60fb201ec0930026271408e82ed0d860c0c364818f044e01a4038805b05b602bc0128301044205b4104800d0616170401e89d719fa04d408787a103f603740678dbf284e36d20fdc135021e1e7c3d9803103f6606c6918ebf2a163b124ebc11d10df348c43749c580d2016c08e806705b637da4d9d03b303640ca474cf3b1e8618162348ae28bcb179430296371b4e3d5409b810f0f3e1e44abc858d833e3e3a21fc19d1ed903d66ed83fb1bdd014680b83fb204d004e08e805102fe003404980050ad615bc07a803f002601cc06580e5087e399c7a28329861604d4087879f026a40f48258d3908d2513c151821d1f5a0ca480c443f8ad615bc01f807301ca032c009811d0ada05fc1dc830b0b821dac435858d1e7e344c79d8f431e8212bc2348bc7021654cc28c843f1e71163638f811d02fe05dc25b874d164a5fb41fd962a896f022401f83ad0202058429a84b70b1921ae718881b831a398a21fc4d1089903d62b7856b087e21ac07a8073103606d418586a690d70c2c17980cb0d4e1e0c3f1832910d63e947c98f25025a03dc234980c90d704d40878d910f3e1e443cd8469054634a46dc95791f991f8e3f18fa51f263d64427c12d01ee087423487848fc700c409a810f2f4a36443cf821d24c211a43cdc1891c1d1e0e6be81891c891a9e2e097ed0a46179430296371eaa369c09b810f0f3e1e44abc819f2f3918160188d991b4636ac09b89ef043a11a49ba45e59eaa06242f2818d19e2386c10e846928a917960c68e0a8a4758e40c4818d1af110fe2e585bf2c260d867a28dd503224122028c00d2fde00342b5856f03fe511c049800500a205b43cd83278b821aa20ffc03f01c201ca028c11d02f2020c02841b7819e383a0dad3e727ca372a05dc03f1a0d014608e93830d92152c250842f036a37da006c093000a014408e94430e220d7c1b081b706520eb416c85390e161bbc2a6947506164b3400680bb02ee5ddc19385d5087e1b142de81610122568401186a703fe013429191b2864f171423a832702c20064a9a898f01964cfc2918f3d1e863ce423589d68a4704d43028189021e014c6e98daf05461e7a193cbc7138902ee2a6816d017600fc07093f3086201ca05dc3ed064d003619483ad05b214e4a3a811d06160bacb0982f301ca213c14c85d5019605dc2de816107da134403a800d0a4646f4096810f0f321e8c3cb8839017615a46d24523826a043c3cc879f0f461e5c41c80bb0a46) (q (ReplayFast.packedGroup 6 0x2694166853f0a861c7c3a8874d0d9600ec0bc942b070e040418481c3143d00ee12d85c10b961c7c0b6828b04f21964312803b017b06c406f81d11c6638ec7168e2f1c823884098845b0ab200cc19e80fb01790746571879308b61e7c7a68f1d0f660c440e841b1af3a0664758418f8ada00141b2856d0a8614fc23b804d0ade172c2e0809f014e04ac0c792a722ee03441af80df105a1a620c7c4770ada150c29f804d0b96170404f80a728ba1c7c002874d0d9603440bc83872ea90346142828b0bd9027e3b282cd0e3e00149f980d106ca027c2f3818f10861bb4345919b254e26e40bc838702020c240d881c103863c441628ae50e76214478b8ae30d8a50520c7d3f3015e020c67e409fa7e6034416691bf031e01a404f89d7254e45dc1af49d78e3e00143a686cb137205e41c393490e3e04042f6864b0e7205824dcc76511d20ef20c7c2cd237e4fcc0688765000a02bc6fb8025077a23a49538451031e52e2474c71f0e9a21ae1bd86ca86bf063c7c08e3d1dfa3e42157c21304323c520c7c69d10d5034606f80d0809b11dc2a1856d000a063c104856f0b960db409580a701d6013479985e7042a3c4a095c20904c604aa026c04d1e860d7ca6c91ae831f11dc2a1856d000a063c2b785cb0eca0abc7188f3b11d21e4c57185e72a7a1e7c22d8f131e661ecc79c831122ee1804a858f26855f03acad982af0e8e49a46fb825b117626e44e2c22f04c526e60758df704b605e43a3966f22ee21ac23489b38caa2b8c719465582622b8c7168655148a38ba0dac7f10b39063e23b85430ada001406585cb031e179c2b78263134a54f41178f271e6638c40da8f13067a06cc3c9808128a21e620c7c5cb0a8600142e08765136638c479f81b51e761e4c28a87a30fe2063c2ce816d1e6a485c92094fa9367032c00295b3055e37dc14185ec8f07034c28a878316e522ee71e8f611e3e482c796484f806a4b0c3c784b1282e002c90f40378a12213c571803690d743ac22d8f8690b3142406c88e8909f1184234902e90370ffc7ae47e39c621a7472147ad9e661a747ab4619ab66150c0bf861902ed00860108160855f0abc2a447a1a36e2b8a3cece391efa3c6c7958f7906220cf42fa8b4e8f2f118406e959d08c212aca2b47839b2a0c346cd47478082088403946c7a7963442362d2ed0ceb0c3c1888f16855f1c7c0b6827f05d64fcc1de8693055e4edc26292e08cab2144719830d1c590ca606980dd1add0a8e151846906520c440c48de085472b8c32a87930f3e06246f082a31b61195610a821d06511866113827b03ce0bac1de94d904a21a4c1bf82ca8c0b142416d87930f3e1e44302884f1ea63454abc8d988c0b3e746d595791a3917feb2095ba8bcb034ca9380dd061e366a2bdc18b1bad0ca60c48db68257082409583288a9309fc1759447077a1a4c110825307ce0b2a277cf3b03023b3a25acdd5095b065476c446d94ba37d40c48f76889712b4aad933b0f1d10c6018945286c3062c776435f9c623c9c7a1821111d106de06e81b6865343947e0432788c21092049ce5d207640ac0499010860739147928f3124163da2176cdad1a3e01dc25a41a39ca6100472a4193807e26e209cd535015d00de72e8e6519f2394c01b8e5882570104039410d8d265962049c21d10b100de09d821d08ca00da01ecd530316359a002c093244a0012009cfad203e3f649058e66801b3d1480f840120310016009800d025600fc08e8005007a0b642a686c908ea17442e3814d0346019c0b38106807b004c2e6800c8027003409580e3007e04740028139021a153401e81ad002634e41768005023a024c73387930f3e1e4416c86c900ce059c0c9897a807b043408e854d0272003409580e3007e06b42e48013007a0bb621a8072807b047416c94430d92153404980050412019c0b383610af61e4c3cf87910f3a088c114952f05da00f41939554807b3af476b95171da1004e086811d0a9a003409580e301264fcc009843100790bb606c82ed1d9d0436006812b01c600fc0a4810d0ad601ca086c139025600fc0068005023a004c2e785c31a720434c0a817d00ce403c18182ff0a760582086c11d000a024c09c8e67001a0c2c0b3897b01f204343cf879103250c9e018812d15c6144c4d942ed81b2066481c42b9a356565c1f44193a07a555c8224139801a04ac07181a70126047417582f3056a0acc15c820900260d7c17681670d861b24193860705b2152c05f882b0b9e170c09c8193053a2b8c74081971c550a7614e911908be43e214ec46908b6441a0c9c0d91e060664bce41399aa2065c687412b801a04acbbc813901e2024c08e85cd28ea0b642a694430a7211d40d685d10b8e54d43859393000a4fac0b081068273003409597790326024c002811d053a0ca42ff846d0f261e7c3d18791107204e422585c909dd112e225819f207111b62ff854d1cbe39747308d710d8a119c257957908da15243ca84d12c2904e66e68dcb1ba6119c09c8ae30c3626ea194ccf91a6e34c469983290f2611a409c861b257d0a7608e8193053a00340959779000a1c0c73385e51a7117fe06680d91b9517969df84ee889755e40cf9042853b00340959779032604740028167035a06bc2ff854d06e21b143c9879f0f220d8414e8d831b96373c257844a853b0a740ca8ece86c3) (ReplayFast.packedGroup 6 0x1b0c04982c3011e04acb774093844e57bc1754037800a0744026856d04fe4a9c14386c50076172c2b58703305a1d8ca8e869308a60a8c7eb80f503fe027c0d1803701250a8e13d82ea850f11fc92f418fa4b211fc0c7427f809a00ec002827f0a82044c3a6871f0d960a1c0bd83872a6d0a1e38f874d0d9623a4a9b427f8ea20744026803b0ada1c7c002856b0eca1c0c0bb837f077a0a1caca960503b6152cbde82ee83a3150c01d804d0bce00140bf827f05464a9c8bb85cb03a10a8e01d854302ee05fc29f804d0e3e00143a688e9284a0404a9b427f8e3e285413d822701ca53640f382eb2692094434994250e9a0b2a13bc00506c907fe13b81fe809b17040264193831606246f7405180a20ff42029062809b00142b683650099027e0ff87a1013d0236072819305ca03040638025011a1144bc2427781b610820ffc42101be035c68b41c1804a596a0d8d66f29c2466a0c1c4ff08e20702026c03b0ada157400281b1254e15ac3b2804d0a8617bc2f8859b24b618b4323864d044a1d8c16186c3011e0e4c095c16b0715023e1de817b029e0ef4047812b07fa0fe40c1412b877a1a641fd83f72015023e1de9625025657f439d901a809b06c402685f1305a55ea026c03b02ee1c0c2b585cb03624a9c8a9856d0e3e157429f842f22ee023c1d8925102b6055c1c183810d961d2402685e30c5a57ec32c805b038a34ac24e404d8b9617b432584fd009a074607a81d105c6068a0e8c0f5031607420d1c2e107fa0d7a07ac1ff164901362e582eb19ca582c16d852304421a9c07a8f5507f6181402640f5825a0b6c4b082a301ea067c863408f82ee0e543b292a7000a0ef412d866d2bee17b4148860f1086194432b808f04921ce427e80c504ee0b5c0d18a6d04fe0bd61ab8f5484ff29d4bb78aee84ef2c944ce8aa483ff07fc13b869d031a431a13bc18d21a907fe7ba869d1ed907468df809f1e76216468941b180761c7c002874d036215042a181130d9617c42cd864b13721ce40bd8387004106c63b2856b0ade1d343a883bf007615b438f855d000a1c0c0bb814f06fe04041de859b284a00141de866d0bda183c17a839522a60c241258291059a57dc4e282e70362101cafe81d10cfa16ec14d896916c5074632e81a315f24c020d8c7f90fea212c8a683730346587cac5865f17f5068e58a8b1315e2197437c412b85ba0b5c5308a6f14e6299436b88d481a336ac0ce8f74807b00f40684085aca23f8c2cd404d8b1a368a01dc5c10ada00141b280850076013498e9408821f0b74545404d82da17fc0b68169015a127c0028f551b4e3d94b1c830f025a043c3d187f10b3a1cec92082eb0d5100ee01d804d0ade15ac09581ff0412172c0e8827e825700ec02685cb010a00142b6849f015a15ac3b2856f03fe502409581a30f3a1344104963b2c9a206c0d884610a322094098959c834702b41de924729f504ae1759247056a58ec1de86751eb6065c754404d800a33f43b2804d0a9217fa042c03b010a172c2b7856b03fe0824095827702d205b4c1694092a3a60040d1818d207242a41ff907c834704bc0c681a320d61e5c84341a381ba17942308ae3080a068a2f2d02d07fe426a13fc1810bc907460978181031a3bdc3cb8f08825702142b693f30ad615bc0ff820904b603842e5803b000a09fc13b816902da04ac0e889a5045622ec3c1865508c23d7471c8f1b24163caa3c1cf4b144238ca095c12b01be145479a8f331c620c3c5b9834d168d09de042856b0ade00eca04878302261a449f9871f007e07fc2cd828904ee074c69586588f3b04ac06f964c8f0715ac2b781ff01c2020487094d284ff02149f9856b0ade07fc17294fa810b15ac13f816d0bfe0212362d4df29b1021613f816d010a3d547b286a987fe257234ccf351e6619d639d95fc83a3074404f44938312362213fc085009a33f20e8d1bf0f41063e316822b2d8d04ae79d882d1e9d021601d856d01d656cc2e5818f254e496c042825b04fe15bc3a385ff000a4a9c0e081d102d2114c8db812b11763d54b1c8655025a1e7407b80d30a2a51846d041d1817a33f20e0c6910a0613fc2498450810b511c175965104421a4c04282ca831f00140c781d1038117960c68efe8653136c83841d184fe17fa0e0c0eb0ada001401d818f0ade1d1c13f825b0e9a172cad9812b19fa05a445d81c123c208bcb3791b703a2034c28a83292a4e17943c18dab0c222dba0e8c169136507063a382e500e6463c1318d011eaa369cb1c86750f3a12ac49b418faca2020c3b285490bfe33f2026c04d0d5103469e88d53033a35fa04fc7e31c7900ee21b84770a8600ec2b785cb0b82027c9539177025e062c0c4818d218239f48638df308b603dc06e81ff04121e1205ec18103160634778409f8ada150c29f84770076170404f80a70ade1c7c002874d0d9602f40bc8101070e034418481bd28ba070c2f1828e81a356cc14189c50bd902f613f816d01a255840c0818d1daa1014771409f813e4fcc0c6818b2d01027e002871f0e9a26e436581791bee03fc1c3808300d2015c9a4816122fa46b439c81c10c96281cafc404d880a3d5201dc4770a7e150c2b68005009a15bc2e585c1013e096c053818f0bce558413189a5025600ec9539177017a05b445d80df03a238cc71d845b0ca900ee05384770ade)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6bc3a385fb24b6053c3cd8ad5021e22449549763077e1b4c09b814d05ca0b6c39d980f072e301a16dd0b90d36353209bc55d2f3e27ac46a893c821f1e6c56a82eb05e2096c1048227026e1a6c25b8d088027075c2b6817d000a00dc39b856b0b9a00842fd82db246a54fc3488183305a00fca6682bd06ca45dc0a6889109fa082424e88b1050e185400988bb0e76043a45dcd4d1cf64bd45088fb6916323a4428829d15c61cae06b80d920790b6e01b80210bf611c40eb856d0b9a1cdc002817d2b021cac1439437051a295430a8ad505b62b141d292f48e5723a4412869b8f362b5425783af98622da41d296d883af00dc8ad81d70ad600dc01085fb0ada496c0028167117609eca2c41d7806e456c010856d02ce00142e680370bf61c7c0eb847f0c5a210c1438225075e48d434881830d861b04c16810322ee178c27e8aff0e56195c16543af82ce173401b80210bf61c7c23883af01864f5c7d9808b11221a4c4b043af875e2244b73827e875f0ebc2c6c1070b1a20b21d7c3b10cda0a44328827587d21d820ebc1670b9a00dc01085fb04ea48d434881830d861b04c16803f020622c48bb814d09fa192c69581d70bd909d62b68167000a173401b80210bf61c7c2ae84710d36224495486932ec60ef41b286c1049222c4987814d035e0ebc15e8fb304ea08ca34dd3d7006e00842fd84710ada17340b380050aba0ebe41288e9020e1e6c56a84af0d3a1a6c6188b690df230ba199c3af0665144e073852a884300dc01085d8826f24bc28a851321163f3474f9005026e1082497cb69305230ba3cdd117033e383a2c6cad513e5162e32e958d2f8115d658d86151429150609a813b1cdd0e0626d8e0881fb33f46918091831a3c32027c5750ae624ba01dc58d2c9900862dc803b009e03f401b802107ca16dcbbb816b024900862db80210eae28e2010c04f0a82150c2b6803b006e1c7c365856b1a7e0e1c0104083af6a3da2027c381009e16e4a04404f8ada013c1c08083140a1bb405680050b7216fc353408583761962041c037007615b4027847f0702020c38f879b2ca2496c13992890d161bb450f858b012202141c394248f3715b401b803b0b860e04041879b015e05b4b19800c8f3715b4027847f0b8600ec1c0803702da029c2b78263046200321fbd00f066d013e25085bf0b8600ec1c08083009e594401b879a86070d94006404f806e00ec1c08a390ad615bc12d816d0b7e170c041856d014e00143cd8fe30e8e49a4027830287035d7c01d838107ee1d643ab85b70b8605fc38f80050f3a0ef21fbc0372512170c0bf85b90b6e0e0401d8005077a28e4988931507ca5ddc1fb80690d260b0c01382028f3b19b4b2c43818b8616e42b685bf007600dc0ad817f02ae0dfc1c08383075a4a241658a3926224c54a78879d062a28fe0c59028859711fc316828700b608940e282ca9473170c01b846c8f371e746c888130d3a1e6a027c04f2f49288615e83e4942b2ad45578cb5156103fe06780d519e5008607f800500411e6e3cd8f928f43383c6b080770f41281623f862d0456454a4dcc9b92095275e848904b2232441c8778131138b037c4c249b99fb217d481b49b38d3a43624cec54302ea13224aec6472ea11f8e19f833d20c907ee3f181890302363201dc03b0b8616e42b6817b000a07ea33ac0eb138907ee33a803728120d940fd406181d6478402d8060925f018402d82f0905b383c0ca8f028b370ad48fa41fbaf4a07ec027c4012f6d003635c800c8077013c416856d006e1c7c2a185410ad60474497925b2ebe1bb401d859b117524be416804f023a150c01b915b29be22ee17593c50779216645d8ebb032e3dda027c03722b616e4416856d006e24bc23f85430a82013c4ae885900d208ac06393c50b360ef242cc5b90e3e18b4944868b23362164690837b09ea258650f83bc92bb00dc2e1881a925f16fc2e1803712f606043ce48e99a7235ac34e8d60917706040c58ef490b34a24376919b0c1a0dec15e94bd29c121464288e6685bf0ef412d82de89ef13dcbe548519d461a7474a482d8b8616e401b81772812206a412d113208a1a7489144939b3e0604249481b83f606040c48d92854f0b5c15347e39b46065475847e1853a2b8a3d0ce9516523582176c92f1db10b7e16f82ed080a340a3ced1a31e891e5e0c08f088f073db40cb8eb08c0b06243024749831a3be2381c083015d1aa6368958e8d4f454c92294d9140d01960328dca86bb1f841ae4699a01e0cca33ad4090079195615882f08c0b063470d45e5acc20fa22ddc53b038116360c681811da9152633696048a473dc40cb8eb4893b192c80342938c8e0a4a165c2ef059511c6238845284eb09d49c24421862229121fec34517910fe6262982c87ef092493c435f86be0fe42028f7286bf40941fd8f40861308bcaf642dbad1e29f201bc5cf006d0b2ebd9802c854754e4763410fa7ea043a13fc6930589075616e82d714c107461d28a7c83470a24aba419b8c965a22095d0151d96066c6e240f5a976075420283fd20b5023e0478e3c813f3f0c53e40938cba4834026408f9e9e0c4478f404d8da25f0201bc0050ada013401b814b04520db201bc5c1006d00ee113827b26921b2a01bc04d007615b42ae800503a209fc95382870d8a00dc3b292a70bd6537c323864d0ec6) (ReplayFast.packedGroup 6 0xb6e15f82bb09890b2616485a70b46315a164cc5f0b5a31ca13bd1f323f2283213ac62522ed08ce69e84af0962419a112c7ad1e9d074e43a86a083070b5c16e8a6a826f3e6c7c784af1a3504d617382e500e5041e1c383ec81f324e4aa8409b892e4422046c1e128b1013ea3686a4804300840c6879680433ad40cc8f9a802700dc010804f002603e40b5811d246a48ec1b2809b0d861a44a9f808d05be09da07ec0e724a9023604d8013023a008401b804f24760d9404680f9804200dc04d809181f2060404840f99d7606647d1409b809e004cbe28543004200dca9f923b028a17ec2ae85cd030612dc01f80e3017e0af444882b502c605bc2b5811d022605c459080730136183c14381350cb60a342648b1b0c2a2aec55c86f914f9026e1b2897b0466026c2648b1b30121cec083901f0d3a42b204dc8e904b6074c016841100f2132458d809b30121e3c90b87fd213a42fc2328422809f013c01b802101fa04dc07c8021006e08942ec4137806e008407e8137044b0894027c037004217ec2b680fd009e09d4250813684eb004c2a18037004217ec07e84710b9a04740b88b2105b6132458d8605075d041e0cc912481fb00dc0108013020e502413a816901f909d6083822582de004a083c0130a8615b401b8021020e13242e68529023a0d94112931109d10896264895d23b61c7c0bd80fd018e146c44896e8820f00dc010856d0026089408e827508f6041c29594f1011a03f213ac03700421764112c0130a8615b401b80210bf617340b881632a8208943078287051a15d2112c0370026058c2b685cd12f623a441280212a8215ac0b88b21023a150c2fd84710a9258142f786470c9a1b143ad83651fae1b0c1c8822521de12c44eb4225844a066488b422596361a74c04873b203d04d623f9604820f11ec28940eb870243ca046c16b0019018660383971701013e23f925a8027004c04680eb006e00842fd804f020e09d491a404f80c2004c04680eb009e00dc01085fb044a1a442ec847b2b8604d413e945884ef17fc0874135a7e644ac0574107802602340278037004204d42ec80f98976130c05682eb25520ab41644061806e008400986e9261202349dc943300c102360098021006e023407c923504ee03e40108037246a1b0c348953f011a004c2b6804f0a0e1c7c083851b05964fcc0d1828b066e0c0a083c021006e004c0278a51020e00dc010804f01f903e6046847b006e0084009856d009e141c2fd8471281214ac528849f140a130415c810f0436036c07c427584ea09de260982c84eb2c1ca7c4135806e0084009804f0a0e023423d852a81f303e4083c16d2c8a043a07cc86f1a4633f42498135130a1d22046c421009f004c01080370e3e013c056808d05d622449548693055a0fe4bb1408d802603a40a4804f015a127c2e68173006e00842fd808d286e041c428940904ee00dc01085fb286e15cc65f803700424c242fd847100620a743cd8605025a17a41048d75118626e44f1408d809e004c2e68165006e00842fd856d140a03e42fd9235160e23fa027c01301d2008401b804f011a08b41789309272502360098037004205240b9804f011a041e91a923b0d860ccc1b2408d806e004c0a480210bf6013ca1b85cd10a2059423894090f360a742b68005020e0db406f820915c5013e2e68037004209d402785fb011a54fa027c0370042004c13a85fb08e20b6c0a480e902e6059402795b30672173439b856b0cea0a74302945902720824252841f105912965718a48883f034c28a8deb18620e945b4404f8dd24c240274275806e00842fd8275246a2c1c0098021006e09d491a86c30d82059408185cd0bf6060c9f9953f096e0af415d8691261e13f44558d2a84eb004c0b980e9029205942e6856d094a502401b80210bf611c438f80f908fe0a1c4d282750d2609fc3268249083d09d62c687b104e903e60099409006e00842fd847110a21e6c4bd80f9020e186434e8219212112960099409006e00842fd84711122518c103869b08fe18b4143805b094a152c2f195d10b191a6e4bd88511fae03e430cc031053a04b43cd85e90a2a1e122f8c1db0be1181656a879a8bd32b54b0e85bb81a6037c6ea450781da1762274ca511eaa101408740138ada00dc01085fb0026281425044b78d2217340c180e30182009424b978085731814b33410f8e523e8a009c10f002615b401b80210bf60ae491a953f0d221b0c04695c305be05fc0bb837f0b765dfc283864b0e6a60b400286190bd90b7ec0082b5258e0fa4a9193cc811b060c15a82eb28664ee404642db8b364aa48fa42b9821e004c112c037004204de2ec856b2f25043e0878013006e008409b82250e3e54fc34892350a4a0b2cc1685e305710b2e4a88afe857348d4c1684e92a7e1c7c002817f02ee0dfc8ad82b9077a17a4a2c4225821e11ec09b8691006e00842fd912b246a1b04361953f0ada004cc1691772b360b6c3168225059609fc081815707d10b6e34885070c96566ca9f85fb0bda464c13f83e925d205fa09bc56d021e11ec00980370a5601a406580e7000a475c8ad813683af092413f413782ee05fc16f837f08d9043e01b80210bb2004e2e68037004217ec0eb817d0026043ca9f98010305043e2b68005002600dc01085fb0ad6075c39b85cd08e205f4ac0814924d2)) (q (ReplayFast.packedGroup 6 0x2254423889710961974a5f89f9084658c4b48820d0a2a04fa3c1c5ab19e90f0e1e187829a0719e4bcd98308f071b5c3c148bd80c622f209fc13f18ad33fe34584b283db07b42fc42b7a3ea039415b4cfd909659da67dc5ab2e851e0e33b971885733d5415c86f10f060634b234783a70e3e520fdc1fb0b361e0a50fc34d18f925ee626850d18d902f64bd80bd143d33e6602850d17f13006604850d17f92e2e6008b8a908711a4421422180d2088249cc5a312712f1e1cb8bc68e5b19cc3964259829e09624f9c9f3249d1efe03887be99ef0e6cb82486f872e21ba398c3990e6112f604384bc99eb165c92592570d56121435a936b0af91a9e94286a68897118422543518db60d423dfc05b0f7d32e622e8cb8981b19ac6064cef89561472676c39712bd1b8e371980a8e771cec9fb93fa8faf1a543eb42e585ca2baa62fcbf10782309219dc33b18bd33ae10e820f042a3e9a674c2ef0a8d286650c90e8832f065c0c58ea699cf49e401e485190a206040ca8d988fc71f8c7f8442988d2119c2144ce5826604bc0988f5099972894a6c4cbd8daa527c37b4cb58422606a62fc33f1fc9215ea718856897b12f420c4be5806200bc67d47ad8daa1b843d6428b86ae2ed213cc2790516196212ac25518f9215e124885705212dfe577835716111eb636e8be481d7317c07543fd96fe1eb41fe4c5f89aa1364700487598be21d4885846521bd210e34e851c84e309c4300884298bf119c62f4857a732215c16040c5840e081401180690189327626c84d51b91317e230846921cd21d6231846b21c506f60de887498bb0d5c63e4c5788ce47222b3c4670acd2bde0ea8af69863155c8584b8b96960d345c54b7f8f5a2dfa46cc06911b10216115866b01093086262854c98030d141ab8bd497930b5cb2a4bc787820d14a1e48c58d9e23125d0c629251d24e62978938964b2c946384b7396e6169c2d18c5496e731742d68c70907b14bc41e4b6f90222ada5b1c2cf15992ce60c18b2c8d6318441a683c92c6a1ac48e34b35869a2cd2583cb07169a0d345ca4aed8dbe2bb259ac3c9080d2ca636686d117152c965648b852b9e2f3a590c60f28b12c5e1e4868323ed2c56b9887cc960f0d5c5834b138ada1752396c56d22a610dc3964aed8dc22bb2163c68f058d2c3606c961c960f2e541a28bdc87874d04b484221844208bcb3742a784820f0c1534af98d9a1bca576c6d517a92b7636a86df182125a628f85d887571b341d5490da2a64d440ed80a48f9f5a8c3e793c28d3f12a43f443ab87565dba288c65d0d9a184436b97c112d2225c44a927d1096211cb4a85f70d3e5a44379820d087a14444864ad5a142155484f4abd8d1e07f43064ab58f9a3002052c673014918c689a97128757154431843778c221b5c2ee871b0d9e0d5c17c972b156a580444185310a6645343e983770632091c12283aa956b1b3ca4d44a985ee12a252ec66b14b92a962968a758f8e0c6a539c3452f5929b622184a694cb1b0c3874a618ef222649d74a5d886e57aa52dd0b50aaa42f2259c65f096529563088968907b121c41e42e984a60ba2527c3c729d21d12524c4371d05291612b8305038928563648a148caf195cb774a398d861c32208c41120511076bbf9177083925ee4bd80bd1ee5287e0cc81a11d55286610782191fb109c62398271134928567d483929423046408e8362940b0f3c1e283cb15f927ce7d58592937308a40f3478393721e0a1b0c3611d66065c7b74385a716070434c4259832e275a081d463070a0964081802c837753640dd497b817a25ea4ebcdf3032a3bc223cc47913492706b7e90131ede101481149bb855a0fba4dcc18103163baa1b0c18106c126ce0c590d6930b37cc0c48f728be319b42f8497b832e3ada4b0c0f72ec90f5e3608544807300e41eb495d8d2a28924acc5350a8d0f5e1eb80b287532a9c1d48b60909b5d0454d41bb83760b1203dc07d00f621324abc6d528e21bd249cc6792e2a1612497ca9f17ee2d64ae78ba891d30f145dc48df8cba19e49ff48bb8cca4ffa458c7790b0922460ce8da8904b20949de487998fa30842b08bec90eb19acaf5486f8daa0f1c17c97472279052e0a5926890a336140c48ea68a47148c0c581811ddd20963f487d52cf91ff61e288170fea5eba3d6c34d06ae2d223cdc03f008613fa3cbcd2b0a051d261e78b0c8e8f0f0c969472985f60be45a642b79f665462156c2ad056e196237ccda7031a062470b46c58d8a065c0ce8d928d8b37d40ca8ef48d371a6c6d081951d5d1a6e0c081891b1519d61ec8cfd031a2562152c2d70549043e087818d2ed1195606c8a5a8c4b19e4576449388b6124a30cd63f1ec90b7e16682de8bff0364bfe4221844219521ecc14f1a450de61ec83788bd31c64b5c458d827a26ea2bac45d1431152e4e089568a9316a49a644a38cbe128a28dc45910f1144e105940e8a0f04b474b44e98a6e5eca260c48d2e1512de315808c894b197cb54449781aa237a249c0d92a1d11c636893ce884719dc94d44218316416a20fd6f1033a062c6cb44119366432218ac3cf162d045e18a811687f324ac81843afa3b60ef21c0d68b1f66164219cd54122fa5602199d11728764122181c043005a0bbc20b854a855f0abc78982151e650b96556856115390b7e3278657261e230a164c2c92c21) (q (ReplayFast.packedGroup 6 0x31022a5c2f9072e21ec3ea86cf06ae2a9435e453f8a7e2d642a58bf917ee0d5cac3916b17520e545158a9e8a971da48b59761125d14fe0028bf6865f144461e832f054a30ec29f891b16d514fe1528c3b0a7e1da461c8c370a2230f4a7288a3108e1f5436a86cf06ae5cac30791eb128e071c4e38bf48a7f14fc1528947187514fe1528c3b0a7e30dc5fa82a518760e5c2888c3d0cf20eec5589721177514febb08b6a8a230a94baf8c3a854b152c2888c39186e19741548bf516d60be41cf86d1085a30f439282a5078a1a4c98097d10a7d144661b867d185219ec1548bf516d60e7c2168c3d136e1444abf8c350c82225233ecc3705522fd45b5839f085a30f449a8c392afe223c44d917922be2eec1e2973927790aa661b842d187a00145b582a918721d9c97d8bbb14e62c62154c00516d650bc44a8847055210b461e83572d2230d4320cbbb0c5f0f2c25442a9885a30f43668c390dd21d9c49a92cd243630a43078621186e2c645dd82a9186916b636686d5280510b62168c368b070f8c37086d105ee0e941a285830b5a4cc497e862f23e2228c45481230faa1f748af93fd063648ac8b982130366072ca0895c48b5b0f8c447889b226a457c9d2818d22e5160e1a283a50da245bc203862f29661fd2216cbbb2bd222843ba8005285e2daa197c3cd17750a961528c3a85ab45343ba842d0e8d0a965fa839b163209044db8bbb05f649cc3f59179239e212c3f982d5186e0b5c33e865d065e0a945e482a72b161a941a4813b019e187216ac39b048249cc8bc87f30fd2211c59a86cd2ede56e41a882d505a64a1a2a5c005186d14fe0aa8c328a6f18445004515911e5f020e9c52f0b4a1eea09bc66525f900e609b915b0eca00e45f6818f824e320201cc56d026e31f48ad87650b821574ac383b307720d9401c8515031e21bc367885d181d063e5b0856116a100e6aa092b326ee45a401c80b3069a418209bd15b0eca45ac2b6855d000a063c09b894714f62ab455483570d9e19e465e83cd151d04de0c7800522b61d942b6855d026e251c5b38c25182a0e8c1ab86cf0db21bdc44488831102212c3e981d3181245f460e87190a5e14dc30792070c72152c3c3453796ce47ac226c1c727fa2ee20e9c2dd0cc25bb4b46929317f904de4a3844d0872063c8ad85c1026e4d8c0e988ff0a6e22944259293137914deb898ab4826f15b40c78add089a10e433c82dd000a456c2e785c10b9645ac2ae853722fa13fc0e993f30a7e229445187c51096211c09b8b5916be12149939587072a34a209bd13d17f2306424285a31272060409b453f87a647ca29bc00522d614dc5ae8b5b162a2d6229bcadd2b9e2ed421c867905ba19841ab86cf227244f4a4395f3111222043078bb1109644d48f586a52e2e536426a95b5161d11360c7800522b617042e5856b0ada157429b93632a824acca84815f089a14fc5ae8d2d182114fe29f8d2d180a33e42d690f48a7f2d6c5ac85ad0a1a43d229bc679000a074c1ba85371a5a251c5af4537972a573c5ee43758dbe4b9c2d1852f2401074e00281d3128e2d720e9d5cf128e2eb20c7c00522b61d948b5856d0aba0dd40c783c70cf2074c164c3990cc20b7411d873109461d04a499407005e21a403e8407081626f435280d5027609a604c8e770f1d074e33c81d315b22a2456783970dbe1fba0e9c56110de29e20c7c36f22b61d948b5856d05ca08ec16e8661073215b48ad85cb0b821d941ba818f000a173c98e81d3059232146468c4d0a5e121429b87eb0fda1f14425877904d257fc2fe81c7012a12bcb6385830a862b1a29bd2db17e10b2616e8d3f0ac22d5a0e9c2dd0cc2183c8f581c70efa2fc49718b56831f00148b586410732198416e823b05921b0429b853f2a8e19a4af5818f2d8e17ac55e81c70c1e27640e98268859345ac320823b0cc21c6c0029587133a0b24b7d8b99171e2ddc5c184850a1a5bb42d0867b149d0b266468c6d0592121c4bd499d933a51a24bdcc6d0cf61984626897b2dda293e66f95e08c830dbc1724375800a456c3b285c122d615b42ae87392a824accb8e8481029e0e541ba8a4f151a2bac3208ad2949f08ec16e8395078a5b448bc87f3174a101a320c3c51a6d0dd61e386790c820dd45278d458b6216cc55f4a4f878e237433c8a4f05f229e242ec5a310ba2eca69fc357078a4b42696c6cf07a619e46964d3dab9e2ed269bc6d911a934ceae38ad89a63287c0594d2d86ae32f243bc9ab038e21da694c6610d4a21dc25793a09a470e9c99882dd2465348609380b29a3f155c2aa90749a3b423c0c68f588447088cb0c46178c2e16ac2d88c709a37435c0c68f7698b71ba4bb144df98b6137c2d58c5a9a330e945a34d17874a0e9c5414c31869a0e9417b831b0246544a5b7c60f2ced2cce2d285a918b1299e1d6938a817f0e6c1d28b608137028405f809a8dff1bfc59948119022299c5b74ad595aa15646184d13966e0b5c64449f998ce0b5c59344df8b6627e215fd22d057e25420c8c19109bd344607e810e9a1f039c9884d0b82aa462a684c65d2ead341e221854899f71a7420645158a2a31f245ec39b11791e5e348879699cf339c1c94bdb99f62f6a30bcc8b0b4a32021acc6d706b2185c37a4bdb990e169464749f98b62314228acc8b17b620dc60b4423aa964cba09fc6cd2e4a) (ReplayFast.packedGroup 6 0x33cc07f826522920bb62588e1884bb09746be82858252378c02d8a1084bb01046e180431c0e016402b805b00ba482c12d8139093e24aa0dbc0431c0e01046e1805900ae016c02e811d1afa097407f80db036e001c1768db92416096c1fa828502710bb60218e0700b2006402d827d1fc60fd4142c49f125637f212ec30b023a35f44f7879f100e00c409780431c0e01046e18cb51c3e09746dc85e7119637f212ec30b023a35f44f7879f0f660104a858dc28253010443782ed02520a1412e8d7c861b116422e8dfd0a863852142c11d02520104437892c8253007402d830b061a36e40f38129050a09f46f583ff000d04a602d830b003a0c346dc81e705da01044378dc3041e04c40218e0719e600bc0948d7d0a0e0c3c3d48deb04f6001c06b887d3036116470f85e71bf904a61858cf300b600741868db903ce096c176804110de04c470c84011b5a058c6c9819901f6387409487a70f1a17fc2e38e0e8803109c2008dea884f0c2c02d801d061a36e40f3834304f6536a186c311061a35f46f5817102d636b41fcc1811b250bb60218e070aae156470a8e1d0b7e0bb43cf83f90f2635f21fcce0f0086381c2ab8e150082370c10781310a8637f426c87b70caa2304679816f1b590bb60218e071c1e010443788ad0ab238742ab8e151b86083c09889630b8636b215dc2f1000d09769ea850683470c4c4f7413d82861f0a085c13d2b790336149849d144901f6066802f0f9655e2036cb850b622e62005c47d1349001e003807d00da399c005872b0575002e03e810b208a068c82085d300da399c12e800b206240f423381411db20bb481b83f902de34e40178079092602646ea878f0f2a00fc07188332b4e20a42ba82090a3a186c931904a87f312bc15d42ed80fa042c82281a30ba640f417684b509f255acb838d3900ea5562176c07d0216068c82085d300da399c12e903d08ce04ccc09400ba07a119c09994dd0ac6002c20984b5106240dcab5878d1a721caca0b425da07a3b642ab903702de34e403c825d089640c215dc16f1a7101b60858ed9208a04b407d807d207a04243cf8791034641042e984672a26155c81b825d206212ac4138d3901d255ac2dd806d084d0976a8281951ba9068e275810b8216058c733410ba08a01f481e81a31baa04b407b810a834701f481e81652b0234e426881630e56399c09680f7034640dc22d9045042f12bc28c96b50211068e07181631cce03dc096807d02ca34e4ac089c7034640c427c872b207a174c0a4918f0212082413a879f24c211a482541a382c6399c07b812d00fa40f40d181651a72000482241a389a256046ea90450217042c04ed41f2af101f62e385cd2092410404e903108c601f2085c1651a7102762e390490b9a4104662809d082e042c73381990abe3b64235904b0bc613b4aca819f052e3752085c09d082e55b46ea8163095902762e390490b9a410481b845d00fb157c733819902c63b62003cf45034634e408581a705da204c4e3818d2092568c81e89b70112146c51f812f19863304003816b0286411480f84af013a082410b904b00fa20d408e836d06d21bbc2c69040813b4b0c8a48849303d001e003904480fb1e44402809d0a32147404c825d0cf601f4af14217842e08447d6821f1fb1001e73380f7034634e40858343034e204c0c6904905da568c81e89b70112146c0c58cc3198205fc1ca84070ff212bc00395c510461e7c28c851d0f2219ec2ff80990cc201ea0d1c18d2092069c4098a3f05da331407095a929f605a4a889507057a0aec73390371fb227641058fad03461c0c24f84c507f127660d382ed102605a473380f7031a4124ad1903d136e022428d97648217069c176800d021605b469c410b831a41240d3881305da003451f816b1cce03dc82290192b4640f44db80890a3604bc257976514320d4c510810b2a91271e018802f1cce05a469c49b788b6118481b9505206126ae20b941a8a37032c06e80c309e240f2036c05900da01bc0a64427825a03dc571810904121e7c1b88807084e40c226cce191bfa146c70743298652377c83e84d720e90ca61948dd909aa376a194c4d90651267668f907292f741f46a18ddf092641d2497c30702ae4cca48bc167248123fe0028c7c8fbf07cc16782370fbd0a962d282a491bb3a246828e91092635e243dc15f01f121de349875c90df0cf46e1485d800a2a223ddc5b90f0f004c2eb477d9e5206246dd477387365f0444b888f1136473c8bc915f13a50d6e48b835b08110fc61f88cb6892f128c24b47478c1e5e3a398d17902aa0f143b987ba8e4b198416e87198f8a212c43b454b878e152a35ec65f2ced19f616e8a910c83049c19746318d265f4229fc397078e0d144c588dd0fe65cda1dbc32f05ba14fc55787cd11421dd41db453f85ba45f41db8ab30c62223a1dbc39d000a2aeca178a7c873b251c29f839d07a60cbc36f8641076e19f42d887428cfb2adc450914d25b62ef2320c53f000a0e761e9832f0dbe0e745b891f3114a212c33e839d065e0f4c5b886df23e622a48af88a1229a229442587c50c82125e33c8661073208ec39882dd26fa26ac20386a508160854234813b092d19f64de8641a2d629f21cec3d3065e5bfc36f916b073a152e437855d0a950e7636f8ab92e1e0e749408c2f11521d0c2cf85a32566)))) (q (q (ReplayFast.packedGroup 6 0x124c70581952b0e059c77f44938a1a0cbcb3d894306ae33ecb954481890200fc02184ff0036006400e801f149a18cc3e690fb114215442ab92111c0643d40ca84d31df216140b18959143912060d3803f008613fc24089f513d6561c1ca83b9226e0d5c49e4481808600fc07590fb0aae43d42869587008643d401f8e03026605cc0b888dd1aaa03dc04e444ba26a4ed221fc043007e1a6a15dc05700b60a6416b82ba887754244ac443982c6510a075c0eb221d109e2d985a9191d104e36a94af29c9100eb1d818d03023b8a18bcdd109ae40e2125c0b904950b9e1758b3f000d0b461a6834516a50a9e5b18b2c810b122c00293f10109088611082f083634b445aa4085894202148a9419184aa0c8a066d42f0952225205fc5b70b22163c32786c1293101862db97cd0b6e018401397d129321b041b2858f2bfa415c0b38d1c80c316dc013876722fa55049b18739029e192c240864f00c231ac6258c2318fa143432f867b16a60be45f795fd2d0a2f1c3f587e9102a212c3ea924d2cee0b8430780bf192e17b430984a5038e513c18b40bf8cbe212cb3b860f103e143433d86ed0f9212cc21c819080c316dc9b1954122fa14d439080bf16ca307c6038bfb176e1b6c030860f0c222ec43768101036102fe2db87390c9e55040a7936322fa14d43b38027256a57f406686ed254e0efc1b987eb0fd2212c3ee82a7017e20945e58bbf17d6071c33d865f0a1a22e4b3b8b2115350a9e5cf8b8116ea2d5432f96770db64342066d2b5019a2e7c5c08b7516aa2e7432f96850c2233f43f540cdaf4e03345e58bbf17d62f9c3088060819b1b3c1e0968511aa1fa42ae87d514e902fe17c92a7077e1a7c1b940618cbe5caca519676804f45f42008403017e109c00980cd0b6e009c2eb85d3035e0b449a74027880201842018397171a16bc0668b750906109c2868ced017e46b401385b70ece2e8c26e8739173a1bb420992a6819b10042018ced0e760e5406682e7054d109e1cb8b9e880710048be8c07135a1cec1ca80bf019a307c5fd850d0906100c3b38c23084e1bb46098bb10b5e1372213c401017e16dc8be89ad072a1cec06684030e72193c60f87671846301c5fd84830a1a46b43b18027180e304c2d784dd1762104e50381b929c21792201cc0717f6120c60f850d0b6e10ec2fd801318262ec42eb85d30b5e13740d78c230a561ba48ae40bf87da02fa200c3a507360b1e5ae81271689092ebbe882104b90336066824b23590336b6f80cc84bb19ec241850d09c1033605693810a5248e49b394ce817f0a9c1d2839b017e45f45ad40bf854e0e941cd97e7019a2bc439d84d12712229405f884b0cba0b5cb62977b04b903361cd83a50e760e54124917d019a2d6c3429389017e229432e884b08020b1c5ae4401a70248a4b6642c787360e945ad921704ba1434be782cd058e2ec2153c399054e0e5c1e283f52ea61cec124839509a21a142d980cd017e5e5c452884b171a10045ba938123525b342848b9d059a524431a86a48803143492697cf059a0b1c5ce42a7873210041fa8afb054e2e04b45814f11262d52153c40115f60fd41cc92af01722e3405f972f239a0a9a200c39707310b9e1f78721091e19cc4dd96cc819b1c84a0480cd05ce4c547d9955087f35f9cbf443f5afce2e9a1cccbb7024e304a192c95f073624c205fc0bf173d0c8e175800686275e442cb8a60861f16e4b59430d8fd622949f442ed890e0a12174c56f2ee90a161cd81550e620f1444793a92f821fb435788b08327064c21f427d9dce061c8474265878a4ef210cc219043a1a8212ecb5b249a2d620f2c4af111506de36a854a834719e41e38497240d04e62ae976e8253121449c40ff827204a407f8deb103611b41bf979e8273010c70380ff027237aa094c0ff1bd6010c7038129027305c40b38d7d1b26066470e85c70b86383c70a845b0aae5452094c36f01fe37ac0948de300b2015c02d805d1952206c087846d054616241b1836b07da0c8c37486ca81ff06dc1cd813901fe36b40d1816503ca082e80e979e83cb06dc1d3813901fe36b40d1816500ae016c466931305d2094c00388c311c106de07f8dad034604e4bb0816500ae016c0db825b03ca26b498982e904a62b9400341e5873206de07f8dad034605bc6be81392ec201046e1920b11d607946dc413981fe36b40d1816f1afa04a46f180411b86016409c920b0f8636e209cc0ff1b5a068c0b78d7d072a04a46f1805900ae007402d805d04b626e409c8db916820c4c1d3895e83470a1467981291bc601046e180591afa06dc6dc81a30f8635f418589ef0f3e01046e181b71b7204a46f18325025a03fc6d683950086381c02d938f0bce387c108845f10fa5de400341b784ca482a0d1cdfd025a03dc0218e071e32042207fc395034e06dc0d18db9041633cc07f817f005e016c00e81e704b604bc0218e070082370c12e8dfd0bce150c70f8e150422155c943425d8086381c186802f0826232c3db877f05da5132105c1b7034636e402d801d03ce09f42018006834704bc0218e070082370c02c805b0066082c12e8dfd061e0fe46be920b0346096c3cf83f512c6383a1fcc16907f10c3e12e8dfd0082370c1058033025e010c7038cf301fe09949058d7d061a150cc0c8e1484bb01046e1820b025e010c703845904ba) (q (ReplayFast.packedGroup 6 0x3d452382850c660a6c50e8a03088610fc0a7815f19ee268a14dc6ef24de229493e881f0cfe121c50188b70886478ca48837509ca0844234813301a64a7a142d2110b3e16d450e8a0323964a144e440f581ea064e5078127131903d632e859f24de22843ba88a5109619fc07a86a1032659dc00282cd285e010401f8497092624dcb96864f26bd064e166942f0086010401f8005127a1f5c24b40f58b3e49bc4508775285e010c01f860f01ea098c2da8941000a007402d89490bda33d40f393f1126d03d62cf926f11421dd407a819284c750bc002893c832750bc002894281eb183c93788a10eea50bc452881f0886129c00284a1126d0346028807d0b3e03443b38769149a297c0028a1312ca50bc3688897103e03d430784a113b64a0c51685b514da27d207ad42f112e212c93e865d0cee010c020803f053644cc49389f50d420b343eb40d180fa01442f980d101ea12a452f40f58be61d942dc85b714a6291c3088ca681a3016c02885f300fa017431685c90b82167c01f923d0ea616e43a785b701a227ac63e81930a1a12844e740d180b617cc02e862d0036006400e801f0d9a03443198a1d14065b6c25089c881a31b3433b861101ea010c01f877701a206242ab8e0481eb00fc4fd89dd2982121c142819311a6266c286824d076214444c0923880a3014403e859f01ea1d9c3b4826305be28cc51e89fd2f0622840028775285e253a16fc043008212ac375860d0c161a3430789e713e2241c1e8958b23f25e5a131c043008227d4520868d265503d6028807d0b3e010c01f80f52f7a098c4fa8a590b6a26a45168a1313b64a2c4c98a5f128e15844d8426380fa010c020826305be27ac5298c7d0d1a19e4262860885bf010c00d8019003a007c01f86d505be18cc52385b512822874ae095e712aa260cac383d511450b7e2cf8043007e5c5c45182df135227c4337967b127a25bcac383d5872a583a16fc59f2e2e2294425801d00b60b7c4f889b50cbe0f54307891b12410f56020803f141a26f4b0f82cd11a2469c48342df8b3e010c020803f0d1a1824280860f05be0e744ea42dfae2e228c42388a51096197c50683d522d60b7a1eac98d2e9a00144af4263af7a48f207ac9e3146e16e4258923d1479014603e805101ea1d9c131848081eb167c520868501ea28dc3b48a3d146619741ea894f074a1b44a6486e112f90f560028a3281eb29042e0859f2d4622843ba80f5096228f4366933111b60f542cf96a311421dd41d28fc307b112c637784a8895b45acb0140f58dde016c02e862c80a301f42e085c90b3e12b425880510c1e5ef402c80570086010401f805b0ed6246cac3916b128e0db41ca82f309aa183407a86d305824c3c1df823509b6259449684930d0a0d3451344dbae56220c440914d226a240cb5189b089ab01f42e4805700b612b4bde876b096245ac179805912360db44a3868f01eb0c541f580f509aa0d5c1a6892c89ab010c01f84d480a35ef402c80570086010401f805b2b6a18241b582f10c8e1dac8b683b3062a0fac07a89c11d5a014437884d5a0b2135c6eb44d3ab9e2d4a262cc7d0c1e45ac4a388e5134e1d0443489bc8963261c0938a08895b010c02086eb0c42182a24bd58b285e23d21eac3d5129d1206bde89fc84c7167c02c805700b60174bde87650b6e098c51e8a37142e4a2c1ecc4a1138501f602c804300b60f64bde876700fa28cc51b8005006e27f41b68481129d01f601f804309fe0f64262805900ae016c02e876704c6010424b84ad0962380c7f990f50422134c87d8133031206544828ef902ca03ac03e8d5489a700fc02184ff07b2131402c805700b601743b38263092e12b42588e030b9e06247c24497833e0f6401f804309fe13142d7803f008613fc1ec84c500b2015c02d805d0ece098c24b84d51c0a280c3088a08892f010c020803f092e36fc2fa8dfe898b016402d87670086279c4f58005006e277449e84b386da12061ab899c87b3120426284d309660f6450985a7242a10b426d85d51626157450486cd0daa5a8c451884725261bca26dca130d0a069caf288a922be25ccbd78943000a280a1ecc481098a12cc1ec81271325134e2598a5f141e0f662d38487008600fc3e6852f114248442c283d9032a173c70844c58902131452f8a292a82134c0af856d1275131626289fb09b3049c4bc44c580861204259803f01d64d8caa0815f09a6173c2b6979f09b222544478847226a1574021803f09b6276c5098a590db216bc26286cd0dee2be4482850b095e143c10e818912c233c40b48f6a89b70f7c7ef44d9aa82057c269979f0ada4d8c26c89db2d96296226cd541008600fc27f84b5b04212d2269c5352a824d5c2ea44c5807e010c70590f50312155cbce90fa896b053c0af8cf72f3d12ce01f804309fe27d44f884b313be5504c10814f02be33dc4cb44b3807e010c27f89f513ce277433c97132be222844da80050eea24f434b88d1015a10dc26444b1808200fc2fa8dc109ae3fda256c043007e440c70d84d7222912ae3758d00895319a424ec01d00b645ac48d9602892f010c01f90f709b63832249c8c705ba2552240c7690eca00e42404317862e40d2240c03f008613fc2ea8481304227d42d78a128903069c021803f09fe12045018a1313ba282436a934707a6228c454884722be) (ReplayFast.packedGroup 6 0x2d4bde8193008e075c1788201075a0a0413d8a471466260c48c88e103e60e9c1678fd48503011c10083ad00ae016c0eb82f100a2016402e8ce3203a14ac2dc893512fe0dac982800c84f7015c02d82f10939080602381d703265ef402d805906c6015c1788041040209ec519898312aa246437283c9074a0d1417b868303e61f7c7ed83b111c109ee02d805906c6127415d83b111ea23e41d282a084030104523898d12be0d1449183d505ae3f4a0ebc3e7092d011e100819306ea0b7c1de82bb00b601641b1804703ae23d447c88fd07d20f0497741d7808200fc0eb404780260a0413d97bd00b6011cafc42df876a015c02d82f305be291c21f88ea85bf5ef40028a331306268c470866504764b6c3f59281239e226c58b89e5123231f434989352fa20b7c2f48a1c86eb0dd4192c00504010a6e192829b072e26b21bac19300b2006c00c805b06c60dd40308a29131a26b4676895f02c205541a28eda86eb064c028829b00b601641b1803f0542260c4b9801314b6171c04142a180823fa419e905685370e94192427f8e2a08dc32941938776015c02d82f30326010c020803f0b7254fcacd873704fe49ea0c9c05100ae01748ed852a81eb25fc29540b5816a014401f80ff01ea064c2df81891f31064e05a80f5007e043a07ac03f01fe01442e385cd033e447205ac0b500a21424526800512ca1b4445f82bb074a249c07a86ef0956290433b858b01260b8c10d861302664a7a07ac96500b2010c02d8a5906da0d5c9ad8a12816b12a4526405f87da11b2028c05100be080402b8043008200fc02d8415032602d41798481000e230c16e83b70fae234490a84b111ad02d6028805f082a064c10082bb016a276c493829b145a00142cb896522260e94a17850d2172223c4fa83b122f203d44d883bf29190a6e021803f053627d4302850d21f20dd450940b580a2080420a8193016a001449b942f111e44d4af4896a816b014420a84ad0326080405a879b053603d42cf83bf19ea5e5c03ec8a10eea50bc03e40b580a208040c9825b007e03fc258969919ea277c28682a1016a20b40b281630f4112c600284b1127a160c4b744b18a6a010c01f86050a1a0a8441685c326ad12b610081930576240400288f5285e223c89a84ad2712241a256c79b0536167c67a890e832712b41dd8192895b080402b805b05e6001c16e915b11d512a624083bb14bd120602b805b05e623c421fc2dd000d1056100801d000a10dc20a8a5c86eb0a842ab85c322190a6e2da879a8403280c093898281eb010c01f98232b41017e02880f50902017c1ba40f58536006c00c801d003e18cc00997bd0536278c00f801d0032006c31980f513d6184402d805d0c5a27740218041220e155c7ff40f585360b7c02f97bd090216dc07a8a0313fa266c4fd85dd087e227c32d865d0e6a283a07ac03f040203d421f4201af7a0802240c043007e181221fc05f087e1204485443f80be10fc240c375261110fe3748919002612a4500890f0b6e174a16fc9dd024e25ba100c12712f9017e24097bd04020b7c24b829b095a017c09389dc80bf017c093843e85bf0804bde83e7096228cc48c81f30036006400e801f05be0a6c31944b187ce0aec10084ad824e242a100c98304020f9c15d88f88403260c24097bd00b6017424b88f9095a1d74374862d040112b624b88f92f7a25f4021803f0d2225bc05c805f1bda110c21f4481890212b41e48982895b12041df97bd00b60174256862d07920806bde8041007e261c100897c895b0efc01f86e90eba1a441f080f512dd1276461800689030efc240849712160efc2408497093a247437489190536241cbde8915007e004c2548a01121e057c36244a98c1e1c2a24ec3bf0902125c48c829b120e5ef448a8043007e016c02e86ef0c2218b44858443033a381224bd82312ea4922240c481078a0f3c47e42018c220802240c3bf0e3e015c020803f00b60b04c1189750d26609432c443f92e607cc4fe405f8086010401f805e87b3165c68543d5947a248c0f9898c86eb00fc07f805900ae010c02d805d0b6e0a8c41684d7032a3bea16fc03f01fe010c0208ff509ae3fea150c03f0086138c0c480fe853716e43cd4285a102135c83b40f5817203fa068c05b00b20dac01f898705a25af203ec0051291017e6de8feb09ae3fb2028c07d00a2034407a829b18fa0a1414d807d00a2034407a8043007e017c4a08a472b820a8202fc29b13ce017c1a6898280bf014403e80d101ea172416f805f0be6016402d818906d600fc02d805d0c5a378202fc059008600fc02d836b00bd0b7e028807d01a203d42e4805900b60dac021803f00be010c020803f0efa06242fa8dd885370a1403e805101a203d42cf926f1146211c36e829b05be18440028375116e5cac49e4375ae56250a16fca5312360a862f9801d00b619a4256429b80a217cc03e80d101ea0a14021803f12820a6c24e8a52853701f4268805b00a217cc06880f500ba18b4142859f24de2294425927d0b92170426396950c220a6cb1885fd0cc2197c1508a0f22d6234a150c45b05be034c28c88230ffe16740c48f9c8537010c020803f059a1f5c14d82df0542248c8b588c285bf00fc2ab8e1285370b5c485428580fa0144068926701eb167c93788a10be6172400d8019003a007c37787690006))) (q (ReplayFast.packedGroup 6 0xeee00c872c876f006452441038032040a1c2c01914290dd600c89f286db00641c24135803204d207cc01901f10c9600c869885eb00641fb414d80320532179c019145d0bbe00c88b285bf00644c741df8032077a162c01910cd029600c80a4857700644a942b980325062154c01912ed0a8e00c91b8854300648d6429b803223ea140c019181909ee00c912c84c7006471a420b803246320ebc0192305064e00c852682c300644764159803214f207fc01921b503d600c900881a30064a9040938032056203ec0191f7d01ce00c8fa880bf00646fd405d803235d202dc0191a5d016600c8d2a80af0064692405180320bba016c0190059013e00c8072808f197c5b74043a41a546a020c18d1b3900fe33c804e803744742ab91048033010c00d80470032291c1928955049e280a00cc0470036010c1e3836f003201442848679000a0a6c01f865d0fca16b41ee864300fa2d4c47a84ab1286253c36f9491097224f428f968b126e165c4a4403f808e0f1c02c803f250222a48f986df141d00fe002895f008e19e41e380510a12015c020803f00ba21fc4818923046a18dcbab86a50c1e0b341628695094214aa02cc86913162632021c01b008e010c02c800500b623ac4af95cf1319016e00280470cf20144284805b2f06250c35488d280b72294450884b0eea5b5ca1788c680b3010c023801b00321cf452389a311c2280c92988a10eea1a5c9ae89548087006c02f856d0032014402c804300b6082c0498a4713462554501933307620e943618ad506c61714bc3409381a215b400d801900a20164021805b012626b44af8a0f26661b0c1b1898d2f0e0d142e2899c81a30f4c02340938cba006402380510a12016402d807d1262250c99986df0d8647cc1b188a5133e1c4203ec65d008e19e402885090086010436883a50b164d2c049922305ae1b7c30789fd2b6a242a02fc0470e7a006c3b5801900b2015c02d807d04160db402f9333196e1b0c1df80d1000e0bc468087ad01ea02cc523858312a903d602380510a1219e48f988a510961a942fe865d0cbe4a4c4ea40d180324ccc36483b100a20b3435c94b10b9a05bc2a3405f80b601641b680470e7a1dac00c8931134e0d5c02f407d808e1cf400d876b003201f4002935d134501f602b805b05e6001c00c805906da124c02f82d106ae261a02fc03f01fe00760ca8ee68037246c8b596ff128e0064023801d00fa006c02f89668037006c49688c92e1a261a03ec9830036268a02fc04700a2142433c95e9114a212cb6b89471199006e1b7883718fa134c00d401d808e0efc1e683c726aa259a00dc8cd106e239200cc04700be006400d8769003a1b5436f8a08803b014402f8019003603d402d80590ed203441b6801d0ba2011c01f8f5502c2064c2d8807c8327010c01f959b00b601641b68f55008e0f4c39e89850e8622848a681931292057cb3f83ee82c3011c1e9805100ae017429598210e8622848a681610327053c1ab93bd1446057c4d34161a6c6252207ac05700ba25fc337852a81a3014402b805d2cf603d4ae0407d80361da40a780471412280c4fd86d50cf2057cc10899b12fe22bcae08942803b006402f801b0ed201442e88039029e011c02c805b003a147c4bf839d2b8212141b6804700fa24e40c98c5d12a901f601f8a0905ea250a00ec5770032016402b805b00ba00741d982a2803b017402880572b5a14aa00dc0510072015c02e85d702ce19245a080f48033034400c8a0f0036011c00e8a0313ba00142d38943074a1b4400fc3d30c49007600d814f008e27ec0af982104f5006e02380510a3e283c0b0859708590066068814f008e0144140815f0032147c00d8a29148e04a44ea401b808e006c50e807d24a5006e02385972e7a2724447942f000a24da00cc28102be053c023873d0036006400e801f09be075c15089df2e7a223c13186328543011c3e688a51142212c3ba82a1008e1a1402885090c6a121c24189bf143a50bcb6286a505ba252448782cd11ae0eb412992388543011c3e688a1242242dc26c41d78e7a137c51489f107a6075a140c04700be014401f82810542608415c92b7057626142e682a88577011c39e83ec857312d402342a9808643042ab90ca854345f4140c05900ae016c02e82a283af20f4b97405f83ae057c02885c70b8a011c39e803f00bd09ee4cd8cf7141d075e06880510b8a016402b805b00ba0a8c91b81d704f627ec5078597055109ee02885c50b8e00fc07f85bf0086062499e420186d600320ebc051008e1cf428f85bc81a3034402885c701a2014401f85c51299034601f86f9008e01442e685d101a244842d5982102c345f44fd40d1808616c48808557223502d636f8870808f014401f80470b8a174405a80d10df102d605a8051149a147c4fa867b008e172c2e28509000a25940b095bf14be0e9494980928327010c4ce416194b225940218a1300b2016c25940d1816a011c02885c50086172c509805900b6276c0688a2d0b2e297c3b4891b14b212cc4b240d180a2015c02e917d0a5502d602380510b8a015c021803f00ba02d424a93630a5502d602380b500a217142e8801b003200fc0b08674816b5ef4023805100b601743b385c50ba2172c31680b500b601641b5803f0572034205ac04700b61d9c02c836b27d5011e02b804100b6) (q (ReplayFast.packedGroup 6 0x32ac01a81b9195e03c400580f700fe01142f085df0bba1e4c008879900ea01dc4068ca5052e01540614079806a173403c404b806a01e426d8035030232bc0cc85c719b1002e01a800b0096333a03fc035006200bc6558ca102de01e60dc8cae809715542ab8cd91356334201ac03519aa002c66780790622012cbf2407980f201fc0448cd3009632bc06e816901c232ac0c5818d0182333466c82bd056a541c6598cbb19a2083422d896080ff012c2758cae80f3012c65781811959012e0058ccf006a335423b80450bc2177c0a4804b195a03ec03f8ca1005e01e43b68799032a3294071804f015e507465540af8bbe17840258cad01f601fc650802f00f21dbc3dc8cd301b2002c667803519aa11dc022806904121dfc0fc846919b501fe03f816f195501fe0058ccf006a335466b8477057203a40258cad01f601142f085df0062042400887a300ea1fc403e85c319b2156405d8cd1093e02bc13a808c80fb01142f080fb0062177c008807f194a04243cc880d00ea17740cc8cd92e0e55ac02ac4d108923342025c055006a33540058ccf19ae058c65580f7029211dc66980450bc2177406c809d021232943cc80e3299a1e240278299041207dc3c28cb308d211e466d4035806a32bc02580f701f6136c655404b806a32bc03e8cd308ce17842ef804b064e32b410b8ca509c220bc3b6807700a9085e6698035195e012c1938cad04c232ac02281652b0232842688cd701b2119c10b432784c232ac233951484c301f4233804509c64af203ec031005e1374655404b806a32bc669804b194a06546568cd7008a058c655809d00ab0594650404b8aaa012c66c403599a6119c01a8cab00aa063466c405581ee0624652804b2a2500d66698181031206346568ca519b2335c0b48ca1006a012e0058ccf0aae54146684035831633340c08cad03123294c008cbb031a037423380450d6618e431f86ad005e12bc02a84051052203c41c8519108600d42b384e50dea211c40e40358bbe17742ab84468017002c66a85df006a22d2005c0350bbe10941308cd308f60c9c657814901e2013c104807d1956119422c800b19b633443dc83ef2a864654663804b19610c9e13081b919a5098601a85df064d01f601a85df00fa336c232842480fb00d42ef8425028a1784029846108b2334c668807d197606e4657800b01e21ee4aa191951962072c13084dc837306040c4818d195a3294ad18cd8806b00d440488010f7a139c65781b908ae014c231846108ca116466a8cd319b633442198cab03f2039c275c189194910ce2f085df01ee1db40c48075052e32920fcc5e10bba051415189a5198e07e465941b989ce32bc405803500ab01140c08189031632b46528ccd300232ec06d8055041a086c1098cb319b632c40dc82bd0865002e2ee846308c2119422c8cd519a6336c668814901e2002c1f795431966331c2898cb089cf202c3d184e70f2632aa273c801006a138e2f085df02de058c6508cad00f203ec3b641bf882e13b42f195650c0206fc273865889c301142b143118a8632aa025c5e106220732022c045025e32ba022c045025a058c6554045995a01140968caa808b012c02285e10bbe05bc66b8ca100f204cc07d8cd50eda1e2ca0b8543199d13760b78ca089b7058c65644d7a12a067c6f2443d93ae08560cc819f1b0d072633b94868013085418889e913de07243cf8009302110ee348921c87f34cfc2a643f5874a5cac42a8fc2866b0fe41fa430182aa4dba008c01129f909b62d2969e83e300e421d41e58a720c1c36541c5afe20712036c5ab00d904fe32f86f5290e2224441863d0f8a212c908826d03ca17f2001c0030eca1d9c09f41ed819a2254b758bb0838b2364a73852b028e176a001c251126a09440018bb102a71884966400389ae198c19a83010be61a4c12892ff0b3e1bbc0018bad17fe302c37286810b2e4b3430784db038a530c44b888f0a6214cc40f927d1076244c2fc81ed0bee16040f8843d023e054c8ac44db8b2e198c357888b1082212cb3b8c0e89af456c1808c12866b18c412843018d26094418097d1024e2ebc4888a008603049c5d54251a2b604fa0e2d7c704a2302a09fc3990956071418083351816303c09f97c7000a2ec444a8b5d0c5e2eb219ac1c5066a12ae36886cd11fe2d4a19ad40d024e2eba09fcc0b1332303c2cb813e86033044a068c18838b094434986712fa2071403042518c6212ac0e2d475023a16dc150873904a20c040ee864b038a0cd490c9562895718c4be284d7180a2d6c5d581270955135e31884d718222eb45ae84ab88023f0c44a87d5108e2314ba6846b0955135e3188d210b5e120cbe2850d0b6e0a8439c84d71762137426cc1271769135e37681fd83fa281a26ac6cd296e4cc2269c56b009d131e054804e898b165c84544b99622049c57e44b585ba0c8a259c3a50c4912c65288f5507fe1862256c6b50af90ac6158828e8597039c165415d82aa0be41cf815d216d078e31581e30bd90b561cd82d489571b4461843c38cba1b34a00844310a647941e1877510da5f041ff963089531b4433193da893b19dc1cd8a54892f194432680e715fd12562b7804e892710bc016448185ae001a21fc0bf0bae058c4ac401980322432216c01910c9105600c887a87ef00643cb43ef803223ca1eac01919d1) (ReplayFast.packedGroup 6 0x10ac028808301390a9617f97b8852f0bac09586ff01c2169477181951bbd085e0d6828083730f9c3a88753077e1d9c0af815b07120dfc1c382a5034e17440b185cf02ca06b40d794cd2f72085c0dc8d31160e0a0413ac7670eca57f42558b8b05a2348ca068a9083730bac3b3876505020d94153871f0a9a09d41b2933f08320a5c19481b90cb2165c2f18c67166639ca13ac50309fe45dc1b8827510be59ba153cddd033e421a10bc37f054a0f9c0d781650ea2085c17882272cca479a152c71f0ea61d341f3837f070e0a9c15282eb02be1d9437c8a510dfe0aa4572859710210aa61f382a50e3e1d4c3a8838906fe1d9c3a68387054e0aa40be811d285205fa154c2eb06ca12c2153d4fb01fa05fc86e85d4854b0e1c1bf815f07ce10b4135874d0ea61d943b3871f054a43740bf94fb05110a963b287670baa03f4144c61906ca1be47aa8b072bfa165c0c64279ad1648b433a4273897a09e2130d66d1dc109067708199210d088e05c8c02808b01149224185830a103a10fc12d0861085636587012ac504961ca812483ef068410a4147858256a416140e980d2088a068c24d042e0e44a58901d02de03441b2856d2485034606887b12856085ca31824d07220c1ca5880a1203a1b0c0b7962701d209843ad92430b9a0c0c27e940909be18141fe908e81d3085c1268391296205bc120856d14c90346a5880e9042e518c1268391060e028414482a504c2087c80e81470d86589c14185cd09fe0344327875b03ed034614194b1042e518c1268391060e02840b78273005a1b2498181e101a107de26f81f6854b5c1c060805914750a5e58384ff065231440938bc4850752c410b824d072205bc92142738292490a130c24d042e0e44a58816f0483173c9214147828e1f0a10fd4b1049a085c1c89463060e02840b78302842f0594a58420f87fa16a458341f7801207dc00341f983060a9462241f787fe423a0f2c3a50ed600220dfc88d06d506e61978ad5031a0ca44bd85a5185506361688d192bf903ae58383fd0b2e03aa0c1c5b1065d04ce39d831507d65eea036c06d18ee45ac30b8005164901b65ed8c770c2e04cc19783d300da1b845e7406d8cf212a4002806c82fb0eb417f93eb00ce558c9c985d482674c7426f40358c4e00d2097c48f076e15c4992410d877a1cec00441098c1a52943034103855a0baa07dc2410d0607cc8e8886310b606543bd40f78cc612141ec40f3a3f633ac831406d8e7a01b2078c5a905d903860c182a681ab19c4030408386fa020a03fc4fb00fd0156038805481a71b3c52b40cf80d21efa065c72303c902ee1cb8376815f486c086409da5423082041c389020501fe07284f680fb0cec3f1407994ca1b0c154870c80ab10d4aae85ee80a715cc3148712809710dc922866b29a6064a018c4f312a2125ca8f40098062002402a8f68801300c40658009216a012c52d8557214a01e46f595072ad6014a03cc0090096296c03c803080a701d40be40318062012e00490b500ea39ec07b812d19ba544c084846708c611ac22e804b0f3242b484e90bf214a178c3d284ed0a0e06fc7f4833f067a426482b82cb07de020a018c009216a01d473d80f7025a296c2ab90a502121e7c01895252a06033c856403180ea39ec07b812d02121e8c41c879f100a002485a8557214a296c02985690dde00c47b4807d20ae5c0c10782711fd101f60298209028e01f485f821b0c36407c07783710b8e42748568cef217101f60a380751cf603dc09683ef08e642b44f080d11bd6353404e90b88063069c00490b50aae429452d80830302062c27c8ee9213201f41f2400980123da402a80751cf6020c0c0818b1dd24264c008007006225840048f6903023ba403f90ad031a42f4041845b08c24294a82909c806308341098fe9043e3eda004c0751cf604b401881490b9a170c85690bd21725b640cc81a101c63ba484c94cd02ca5604c0082bd1a9a13440038fe901b212bc000820d2c3a427422d8469214a42fc282954320ae3edc30a800880ff3da4041818d2b4642f203ac075015e01d403f90ad0332171c85e407f81763ba403f807501c606546f5407f80fe01d42e180d280ff42d4233813301763ba403a8141217201fc6a6802f095e0364aaa878f0f2a20cc96188290412147402785630ad2155c30d90a508e642fa03ec59b057a01f400340d3a17a01d40b181991dd102ee0b18074815f058c774407f82de01d603a8f69025e015485c807f1a9a02ec2a185bf213a2c6c8568461109e54ec41185190a3a060404184d105c202bc77440bb9ed2176c04195a30175033e4d5909c81770604774407faeda01fa057d315203d01fe0b48ee880eb180c7b4405581ba42b406d80d5019e01d480f8d4d1bd6147c02a407599ba036c06a80cf203e35346f5807529e612ec261951880fb08347f4407981a6171c856407784b612d203ac46f214a502427890bd00ea06347b4407582de05942e68e7b1dd242d422e85532a2901569f9825b010233747f1827305063edca8f94f301e60a6415990bf08de3fa485281b32b4a504ca2f404b88ba118c85284172139011623e8521009d00d6335843729a6128424584cd24ca03b423e862d009e15c4bba40118436036c571400b806a012c655807919aa002c0dc8caf002232840b2807d1959004603c8cd50096))))) (q (q (q (ReplayFast.packedGroup 6 0x62c203409da7762eca00cc0110eca1d9c00c8c23176a0f2c63e800509562d4c168942f14e60e9444a889b09721f548af800304924ff42038bf9038e5aba00cc0110eca1d9c38f80d5176e02cc366865d03321a4c001824917524fc49cb8bab092219ec00280fd00322d141df8357285e582c44b81e9109658045d886ed25624a9c02b8101013900663668005015a2d141d28357285e225444d87d5108e457c20382cd0336071c18c86b70031066650284b92dba00145a24197a0a61d4c82640fd815a0d941da963d037d02762e487530139035606a80112775035600280110eca035436686cf16c9035600880fd01aa44bc8be84012f820f2c44b819710962d6c5ac977d031103f6008876501fa0f2c1cc819716be2d64a068b5c832f0d340f6942e8313000c25c40fd80221d949f883990312220c3ba942f2f820e545ad865d0ce61b6c1a6867b01fa02b416682d7273612e20c4c6db003105dea17888f22f20f144818245072e1b4432e82f92602106c44d915f112a1f541ab967d080e102418d82132a561e7c3d981ca8257574c20540fda526521a069d2931401031e0bc80a302ed03062ff84af036a1e52051c17504e61532045d6630079022625597c080d70e6c1e281d30a5e451c447976a8087121c22185a111ce42da01dc65d0085008657d8b3116765c7c36783570db21844a5440118ece1d940108011007601ac06080a3017a1d3c3a585b90b82167c1b08cb7007a02c404493b72c520bfc1ca8d312bfa0ff45c584870cf612acbe08897103e155c2724089807a339c06482eb12660bfc01281091a620ff4168808905ae022a060c5b7249d028e8c48b0681170f3c8ea406b80d61d9c3b280210022167c2e085c50b7216dca3e814f1a6257f41fe8b07090e2e2c85b87791132022ca178b5281172c1c243814f171642dc3bc88992bfa1b34945808b2f82028c1ca815b02ae1534a6b842b0059028e0ab815b02d205aca6b812b0059022eafe832f216e06348e997c080d700ec00880210ece022c05192511a62004c035939102e64902035cd3100261754687820f130a030492193ad05d601aa060c16b07e61862051c7670022022c698802100761d9444e9669002617541878525288605ac92091310511022ea3e801080d7083c1af403b804217242e785d100221d9c035803a811302cc5858b09160a0f0c580406b82ce058ca219243053e1d8a01dd24f007601ac8c4820f006f096421e819d1b1d004601080372312004401b8767010b0eb40b182a4806f00443b38365004217242e785d1006e491c927803b196e0a5a035c6910cae140a01dd24701c6031c060869101165bba01bc037122e533201bc163254e055c0b394d72482081c1fb803b006e26741948c531fba2f0a01dc037133a0ca458f403790561532008c011010a008401d8d99033a3d22008c0850042004401b85b907ca027201bc021017a0214008802101124a9c06080fd00d2175410280130166049c5968fdd18f100463b3802104a61a4c00892a700d649049c880a3006e034c0b9c16b2885034e920839527221b4c3b287670aba004c0b58c7d305a05cc05986cf227a220c3ba87d301a6071c0938c7f026e51645664173973e1b3437b88830eea3f0c21b8b7080d7005492d92d50c59005623f847d0ba9004604285c1014616e49888ce500d201ac2e28a1b262a07fc12980210d260224b05874b006e1d9c38f8011002a13d420b8271199625b443a8197016605cc7a991bf1a2a213c7a5417382e610840c4821b0316049c62b905c802307fc00882030f9206640b984210316417c69d905d20b200bc2578cb90aae0cbc10984c90bce3eba0ccc1ff1ea63d347a78d151ea2155c01784af19720cbc15785e709910046a6b8abd02d618b40088e33237e46ec571401182e610842148189031600447344197844a05cc210869d0313062c831417383164032095c42b0991028e0428021013b065c76e81811e91021601b876706c9020e37f8ae506260382039c11d22e100ee0c4857a806f0bfc0108037233601cc3d74037804200dc3b3925d0f5e19341c18257023a055c533817f2c66108c38181df0bd500de8c480218ea606e404180212e7e1d9c1b284028043020c0dc83e70ea600841d8817b29f619d2010c34327d61d9c69880370ece1d94afe808303720f9c3a985d504f22c1c17580210cea00ec2cb922d0a3e2042041c1b907ce1d443a987650ece1c7c2e885cf035a06bc04193d729f65b041c080c10c96193401284fd26260d94095809d160e57f45c5871f07ce5b0469893d70c9613f426894fb0b4a028c1ca817106260bac268854d06e208240b980851021028e32685a507ce0baca7d8391095627dc1b88209281a028c0b9d039207e34d40988467005e2c32095c3e7076252c4a19822108a10276175809d15ca1bfc1208597014719ac408409d9d96066480a40838b9e06e41f387530eca1d9c041809d01460bbc075c2eb06ca04ac572881104c2165caa086fe814706bc1f383b101a20bc4117822728b1027604181af0b9e17440dc83e70ea61d943b3809d203a075c49783b12bfa518c06883f72866088422980eb065e063456a409d8b9e06e43a9809d2a8206e43b382ef160d02763b38d310106069c1df82750b9e06e417740838b9e06e43a8821702e605bc05194630a9a) (ReplayFast.packedGroup 6 0x1a06dc4b9012f0bac24040398ed2002c04b8947007221e2060c611039100e68b5894701b6025c0058039000a06dc5b38aad06ae1b3c1d182dd0cd2030460e812b2886151c2a6852d182a10dc36c85a517fa04fc30786110bda06fc5d8412b836e251c0058097018230748b58aad01b600145b395870cd2041408c817505022ff460a848505ba0e8c36783570db214bc2d2813f0c1e17b40e383210fa21f5441d87f70b0a061420340c1812e06dc005894722d62ab4ac382dd007245f44ac81f1018230040b8816b0b8a04aa0dbc1b70016025c3b4894722d60b920dbc3c501b6002c2b08005012e0b749188b5683632a740938ad282772d5c0938b8e81b7251c06d9586825707ec27740db8ed231f404b800b184a317c8b583b905ca2d4c5d296e0812f1da406d8c7d0276025c09583b3077206c209dc097025645ac3b480db07662aa204bc12b072a45ac3b480db18fa19e40db81cb0372036c8b587690276095463e812b036e1ccc38e82350c8659fc5618097091e1964567868f13a22b8204bc0db0ed231f409581b722d604ec12a81b90e6608d4b3f8ac3048e190c17082e3078e0e5433c8ab91a4e16cc9c4830d1152205440f884b22be129c35e84a511c6025c48d878f16a650d40e6c1a906aa10220dcc0db22d61da463e812b036e0e54699413b8ed2036c63e812b036e0e548b58679027606e40e5d4ad153106e633c8637039621a494986a082771da406d8c7d025606dc399839522d606e411a91270276072e4c58a9882772ae432f88e3078e19e43f988690816101c35086a50276086406e8d270c3a59fc36e87ef15b106e63b480db18fa04ac0db916b1572197c1e3839529265bcc2428ac322fa2b620dbc3c7072a19e411d87410e4a501c3e088690fd6068a095d5ad025506c669e8b5282571da406d916b03621da406d8c7d07a604ac2cf9797114a212c1ce867909465b5c0db85b504c633e20dbc59f0ed2036c63e83d32f2e19e416e88a922be00145a995cf0746289c2058bdd17160604094412b8ed2036c63e916b07a619e400581f1007200140368b532f2e2294454884b22be06c416e83a302565b5a0d8cacf024e2a62036c5b10b5601b206dd587077245ac06d81b1001615840db8a788363036c0dc83b3036106fea6c968283730ecc399839501b606fc0dc95e92c1e228a0dfd16b151d06e68b58a7a836345ac55340db928e036a0cbc12718e1061e0938b8881b7036c0c38bb30daa19a4ac3839512362d84b0788a3274a145caf38c16830f061c52183952b0d061e1e982dd01b65394454915f0cd2561c1ca840706ae251cae08b4481b70f1c11d81870cf20b74a7288a501b6561a0c3c00b0ac202ca0bbc1cd04cd036e33083950e31035608c8192818300e44ac81eb02d656b205ec42718c216ac6374065862e327403240bb80161daa051c5b70f0d005e3499367002d0186028820b0232044c0168051085e1514a6984d2807706844d98fa280230384003400b8ece1d94005801118fa02cc1e5932300431b6c1a682fb0d9a0e6c1d5976f0f6a1f6c3fa888306820d6c20384092b72083406d89ff250d00463b28011001600640bb871b000a00840308b5512521b341cd865d2a360f143b98897112a223c44d8aef24fa211c8af80a3169e19dc36b8611093a5a541ac803b06b62be417195af18ae1e242a782fd03e9028e00286ed01462d342db873922fa07f415040a3878a0e6c0e98b4a80c3004c1cb86cf06ae0be4030865d2a3622543ea8a310636071c08282bb28b2256430789910db22f3c19780878b2e22f2030c2f906ae1b3ca68839700261c7c4c4806116160f145ef86930492055405d93bd104a2f9c3f49179038e1f543f9831b080e041416692432cc219b451283d5010e0a42010c00502ee002c3b280d5030e534405186910d261a2c01040a38eca002c0bb87670022006406a800500c2061c051834d06ca004c38f80bd0e9a065c0d380c0832f2f1c0aa973481831e7420140bdab9a1d8ca21816b02e202f2051c00b030e0e5c3b28005002205dc06a8061069a0f043b383650032096c009871f0b3e17143a985b90e9e065c82d905f0146030469d4187800a1d94005817701aa049c5c64021964e19ec01041778ece1d9400593210cba0e6c00284ab16a60be40c3830102ed061e1cd97c1111e45e444d915f07822fa40c0917282ef0e6c5ee83c50b6e1a8a00cc00b00221d943b3801927c205dc5f78ae907824b6c16e91790fe6101c00295fc82ef002c3b38765002200649f0817707820bec32e8199000a12ac42e8365077a0b4498087fd030e065a0ccc4ab0f0105de54c83c5000a12ac5a986e72f81006600c80d507361b34be0888f22f205dc2cf85b70e622a5420d80050e5105de0cc823b01aa0e6c36697c1111e45e40bb92712da2053caa080051699066606a817701fb001453c40d587361b34be0889b22be223c8bc97a280332134a4582dd078a0014afe81b080171d9c3b28011003202740058c23176a2aa41e5800516a60b44368948880171d940088019013a03545db83cb000a00443b28bb70db60d343b38019013a2aac16e83650e760ef40308b65032e41442038cc90016306c36782f70af21fea06ac6cd000a1cecbe088951136211c8af80d5069a5a445d883cb0c5e522453d40d5951e2d1416e8357081e)) (q (ReplayFast.packedGroup 6 0xf2c1a6861120ca108c86c40c186661ba4376833d00160cfc1df801101820d5406282b317a65b740ef8b4a818b0d3412c8c5518f202e40f980c484b30d34358825925ca09ac5c340c18dd21bb4005833f0eae00441538b0116562cbc59686cd069a004c32e80c12d22175c166888301a21dd41ca951a86671b0c36986e90dda002c008843b065e0ccc1538b2b165e2cb43dd861107ea4ccc0428af286671ba419e833306ab0a445ea8c7d05ea29cc5a943338dda0ccc15982590d6208f2199c6ed0dd20ccc5c5834d03be02ca199c6e90dda004421d832f0cc61b341998bd117a60b5c06043338dda002c19f86c30dd20efc008833318f21eec9729333010a2e1a199c6b106660e941358b88818b247c7f280c51bc50cfe005833d0d860d2419f832d06aa29ac9ac8abe86ab002c374925d06970d945c590648693002c51a433f879e0f2c580432d865a0f941c9427f8cce08f45968c5504fe31e219ec33d04b61ba4008433d8dd21b0c1f390cd276e0eb40b383651716002c954800b022e16e498a97a486770e9c1d28a8086671b0c1d8833326e5004605d801086671d3400442f584d62b3a14bc0570999070e42587c505ba190c31d8487091257fcb6b96ad240d063606383ed1eb505de1978127175105c638792cd000a07120a5c71100521c2a0a0c11d05e904d65f0812718ed040e17b969c820305dc12b40398ada00e203acf0d032a387201cc16f023a05c40b185430b9a13242e785c3028201d4aa081c306ca04049e0803901a24ccc08186c30eb500e62e78163278a004c1b285c32a8204d43618038826b470c69893d7052d00e62e78163278a4f0439185c321ba0e443aa864d2d8234c401c41018ad605342e181350296173426485cf031a08ac58d8615020106362e684c90b9e170c58d81f9066634c4847414b8b9e17342e1814b09922c6c0fc818d211d04d6068813507e1070e2e684c90b9e170c19d85cd0992173c0098b1b242e070a19dc31700da2c6c786921705f901d62e7807483a303fc013410183a204020fcc1f906050a361468b1b0c2a2ada191c2cb06450cd62d785a918e101060cf8040865b094c93c432982d2200c2a6432780062fda17ac1dd05e9020e041881086430eb4b1341d982b251940ec942b066e0cb42c8402980521c1ca3a43198b0e0a6a075c715238100e601c80ea817b00e405e40838072020a0f2c03903c9063601c818c862f00e419a40278072009a188c0391a250c3e01c89f8861b00e4986430380722f6a180c0390e750bf601c980885db00e4b9a42e5807257f2171c0392c850b2e01c8ae483df00e40f742c38072256a05dc03901750b0601c8988857f00e45db42b980722f7a159c03917ad0abe01c8b36855b00e459d42a980722bea153c03916610a9601c8a0a854300e462c429f80722e02148c03919050a2601c8c1284f300e45b24275807231d2139c039161509c601c8bca84d300e45f9426780722fba131c039193d098601c8b4284b300e463d42578072321a12ac039184d091e01c8c98847b00e463f42398072319a119c039167908be01c8c6e844b00e462742198072307a10bc039191d083e01c8c88841b00e4649420b80720ef2103c03916a9081601c8ba6840700e45c641ff80722e5a0fec0391515070e01c8c46833700e458e413d8072310a099c039177d041e01c8b74820300e455d40e980722b6a065c03915a1024e01c8ac4805300e4014870701260ef429a895902d605d40a1813d0b264b140cd40938dfa221c06583050829016e02d97bf06ea0e4c24c849b060e00b2014c00b02021c1401491ef2aa100a638386fd110e25640a180ff02c605a4014803922fa024c0e1946511b2041c962888d262203a4099410181fe1c8437e81fd020254dc37e888683fb550409e85c902f1040e32786470e3e040c077801683f72bb48f941f5801652720f4d22d27ae176a0d2c841108a207c3d59001034a14240d385da82e7568cac085da814700e45498a9b152e00640028a79074a50bc4479135024a2a7436f867901461cfa092c0050016004c0868009278a05cc90d40fd8d0a12a2051c5b11525018e549803915362a5c03188a10eea03f2031c063153a5e0c54b406380720494547800b15360e6c54b98310012223c0318a95017e059c051412580162a5c09293c503d1049601c814f03e22a540058a9b152615fc3bc889900320494c1841f18016057c05f40fd924a03f20f6c0050219006653181e9007207c45478a9b00322a740f68a9515261b7ca5388a10eea50bc13d8a7883db00e454d800514f207b42d18a9283e300e454d865d07ba006454e41ed8da20f4425941e9952e025c53141df80720a6416b80bb000e0baca19925b2449072e1688b7e821b00e408641c982b64cca0bbc039024e2fca008c2eb002103768b08742806300c415f40c787960f4c4744099a542031a03dc66105ba1b841e682770cf257a4452884b2dae11a4454915f0f8a573c1d3807b08aa28ac205823d04720d2c1a480dd0efe1e348ca809902ed01ee16e86610cf21c5c4b88a2b2bd21b841e6834b114a4d2c3e2884b0d5a1154aff96d701b221cc03d8268837f0be41ef837281831b5c06041b99eb2060477341b7a11642042578d46830b0d94773406980e201a4295413f8466350483440398072456a095c2eb0dfe) (q (ReplayFast.packedGroup 6 0x3ee541859714f903ae075856d242503ae06980c5074e09ac0028ad70b2e2ada069c0c5072a03fa062c40102c203141d3839b154d033600180aa818b0014200408f811e036436389ae81570fa400b404f8156013a05fc4370be202942a240b9902e22841cf93e924ee452a039c69716a500ae148802b182201cc642804311be31f2021c073190a00ac608829100862d4c4a58bd480872b3c05c83b5008502e60158c1107360a42039cbd500e6053c0158c1105220e6cb429281113602260158c1105220e6c0448c7c812f002c05f4073801600ac60882910736002403983b5159e06645ea407380e6167c5a9802b18220a445ea8365171609f43fe407380e602fc639407380563044148839b0012082c5948b530056304417c829107362f8c39885970fa20aec197402b80223214148802b075a0bd41d3804381760022015c29116a6160c5ea402587ce005a010c00b0f75005e005801710ee045c34995cb004a31f405983cb024e08f40108c0e804b002c00b887725520d2438f81170d26004c012817310b2038c7d98005144a0432012c00b08da170c0214017804a005c0158069832e02ca012c017004a0d240059289002e01cc0348c651646300c1ed90d30b2e30b494980fb016501a61a4800b2512005c039848700d212e459693ab04d901a61a4800b2512005c03986890172025c5d88c0f00d2165c0698176812f0f6c0aa8df507ca3bd2039c239047a08cc1068219090e341c8a8826c80d312e45d882231806218460740178022002c009834903d2010c3ae846d0d8a059c0d7816503da005c149404380161b1421c846c8057002c2db875f0ec21b0435f40198d920c1c090802c8023009400980910016486c8e18011003210b4015979524da5122015c04300160094048921b00320ec400483a5000e0b5c0028aef024e2bca00cc07700320bac04b8007024e2ce2008c02500860244005921b00ee470c0f8802b00320044175812b0322025c1e5800714d214dc0028a6f019a0752015c02500260244005921b238610b41d8802b00d2176a015c0250762004c1418091001606bc01283b1049a004c90d82f1044e00ac0b2816f24864cca015c66d0529009601280430e2a0244005921b238607c405981971a4231e44ff8b2d18aa177434181f307c2121c05c8073159a10b419786630b2e194c0158243047e1aec299853104d6061c1d283452d6e11c2039c23714960aaa015c1f10122002c8e18d2118aa0cd490d802518f202cc0cb80430b2e09fc4458acd107e09ac0758186804b01cc015800b0122486c01283b102a6012469080108057002c34580912436470ca41966f140e0424115802b23ce079a012c073001602cc04885fb2436470c01280c51266054c09f85c3035e06b42a6933f08f21f220a9c15306c904fe0058049143e5e92062c00b23861a2c2748108804b01cc005868b016602442fd92892436470c08c813f2cde183408494e7267e009402480c9143e031442881af0b8e05bc11084c9051904fe08c8073001602cc04885fb2436470c02189332a9e012450f80c528c62144a6a85c702de4cfc004813f09924da2062ca1f02c65e92039c00b0d16024490d91c3075a4dc4aeb8109290601ca021c0910016486c19180c50122002c90d91c3032a05e40a781f1085a010c0b8c12704e1010e2d7817104660abc0cd867b0a5e121c28685850086210467f82ac82e334841df801302e2069617682b882e302e42d7800b0a5e121c0d28584818b0244005921b238605e41f280c503e208f413a82a10026072c216817083970a9c11e82d701720bac0658ca30cc219120bcc0910016486c0bc9333064505e60ca80c50122002c17f837b0ada299438588d92fe2539c15181ad02f10656048800b2436470c060801303d21b1400580912386486c94480c100261d7c0f4875d0ca21ebc062815b02ae06542ed95ab03964eb417582cb083d072e364830514ca1c2c01684c103890656048800b0eba19443d7875f0c9e191c8e185c702ce0594265838b14ca071438540c58122002c90d91c3032a1d74060865100261ebc0f4836505ca03120cac0910016486c8e181950396176c191842d076201a6bad80692f2a08020e5c0c1001602440ca81df0eb6171c8e1921b27ae06bc0f881cb0442001c16b82a7024e0b8a0e5c323077e0b3c0038311061e09640e5853705ae0ab212cc2a70522096415942cf8646567ca1982f108a6089c1b382e5210a378c9ad82850541077e048800b2436470c3ac8323085a0ec406897950ba5065600980c18166049c11e40918016045c3ab83e70182176468880908183065406086c102c634840098546832b07c408b83e70eae0efc00580c10dda1ba46908013024e077c2d28f0d0036065470e844f0ba5077e5ee82b902562c0c80e96dd1699072e0938266822f0d2400586c303961a4c9db82cf022e077c8f44117ab024c5408b42cf83961ba4b6783648397072c36193ad05d5072e005833f022e1b0c1a4832d0dd20d2c9d68007018a0b440e582cf01450d2e04286c4867f1b0c1a4832d0dd20d9419f808523110cfe005846c867b4194199c18b1eb1077e00586c3219a0d2498a816708d90316832819d1bc50306374833d001603041f380c5159e2f5492e83cb06950316374833d001603041f386c30dda4eb45498acb159a) (ReplayFast.packedGroup 6 0x784030c0a70142018205cc035001102d69d9856506a60c6a04fc15f00b50246174808d898e0a02044c0352f81021636693370aaa4e92032c1672a81018e2db843e807700ec68d405387920f3453b404380c615dc01a806507a6014c0d5808d010a45f404488a3114222a4423877522be010c20386d51f864d4c55788cf012102261e98fdf24a62afa021c05300c645f4032808d07a600d49a9809f0da2010c0448a7e813f477c97e404380c61b4404f80432ee62a0204fc6d10d5601941e98085006a018c046914b1152457c203935322fa027c0698a7d0ada120c9a7933f150e27448768a84813f018c029803500ca02341e9808984f651d42b681810fce0222048c6850d9a32f437a87cf1f86086c08588490b31021605a803500ca0f4c0318053011a0214369874311421dd49a9917d080a0d0c04880d327d602240c08cf6812301941e98063011a1b4c3a1935322fa2294425856d014625642c1811d150e29fc9268a7c810b014c202806300ca023429a8084811b167c9598d44810b02140318721011a03fc0af886b00b5023603283d3011a2aa405c8b52811b018c03283d3006a15b49a7814b086e183c31091df2fee1d1445288a110961dd450692fd0da22a1a042c06300ca0f4c01a93710536455c2c98d45029e1f9cbb98aa880a7018c29a806500c6455c6a2809100a60f4c0428035011a027c0a787e701122aa4225888e813f164c2c7829b01b502360328063012209ec046409180c6019402983d3006a02440a7815f22fa15b444389f712b2351499f816302d61f9c7af8f630aae2a8a048c0630a6a018c2c9858f00a6018c18c8065010a00d405180db0b060312029c06507a6018c04280350d821b4c8ab8d450e8622a48af8409068602448b385930b1e192c04f80a30b0603141f680db03c6014c7bb86fb05b1014e2e480530299036e105810d0b920632062c0a304f6049c540409f8e8622843ba8035018a022413d80d306ae027a069cac3157203f45a940c58172031442e8c7c818b00d48ef951a811302247e18aa88123053c0af87e700d701ac551408d81460f4c2c1808d16a502269a98a9e80cb018c04281b080c700940328135006a2b2492988a10eea018a041c3ad001101960128065036101ae09380a280cb16ac1e9803500ca01ac55b86251a06001436880fa80d716ac67a83131599019621b866b00ca534c174819280cb127c2d583d3004a00d421b9153094219ac922928529a61324b1195b30c1e5ca424685bd281202a4a52806103ba06ec34395e5114a2284454881f109648443ba915f00d65f045608a711396242403290010a920b4c4e2406b8da21c9c5438af70d41018e56b8005009a2a0a012c025012201ac00b800b00c6028c1f480890cc6165c45e8250804b0094035800b010a00d4041409180d6002c042803501220094041c2eb0106001a048c00b009215b496682f30b3e01ac00b83bf00c600d40f68aa701ee2ada035c00b00d6122c2dc81f50a3e03144b4978500721072035c00b00c600d403580d30012002c04840d3a59a183c5608acd1402189c56f406b81a6018c5608c7d0d9a2b340358011154d034e005803501a604940c840d38cba005c1df8063006a546c44780d3157e074c0088aa081a7002c031803501e2004409280da818b16e499c40b5869a028a048c011000a0eba046c03527d9018e031808583e202ac34981f10b6e002cbe88097029e5f0c05192b9010a02261978ab9075605da042c0a3006a198c00196852502226ca8d81270111018e031800b021a024490d812a806b034c01a808d074e345c031c00515ad00d601a83a7011a018c1d28a8d000a2b9a01ac08d018a1c8c1ca80b5029e00d42d38487010a5e344509211216e1614296833b05fe4fac033821505b1021624385a70d6a45d42c24035811a0e9c01a86e1014500d607595e7011a00d41d283a711421dd40428b530d9a5f1c98e8a7c810b031405a815b011a00d41ca82ff010a04749f5806702fe558c19480bb0bb503ae04683a5074e29fc0028ac0816b1cf401a80c5074a02d49ae8b52816b0e9c04680a30e7a03149ae86cd079a023406983a5074e2a1c9b0978f252603ea046c0c5085a0e94075808d022e02d401a83a501d62d4c046914306ca02ec5c5908a827f183c02ac66d04d624bc02a408d816a1cf4062892f006a034c1d2839501d62d4c5a686cd027e2dec34294ab1146211cadc860f0cda048402ac5eb011a0154217814d005a056cb35413f816a034c1d280eb006a2d4c39e80c5072a2d34497824d0e4619b4090805900be25745c98b910d622bd2090c66d049a0c14a6b81db11560ac48c040eb84d6031205ac03501760314031842d04d6034c09a8035074a2ddc5d283650989018e00880c4806b031400880d3018a0e9c0758035000a15b413582ef00c62b5c5738acd029e0f3405a403581d6034c06283a5074e04842168a83151a2a1cbee803514fd048607580d3018a0e941ca8121027e2db45bb83d30b56229c3bc9203029e518c1f88b712fba2da43368695058904fe1d2813b01a60e94084813f0b56492a09fc3a52bce1b7c3708b4a8243034c1d283a7150629f4546848507a616ac9d8924b0e861de425640eb81d604841d380c5085a028c093833a824303ac06983a50212045e2cb8641168d04265a681271709)))) (q (q (ReplayFast.packedGroup 6 0x4421683b116ee0794112407983162242017d40902d200f2012c6932dbe004c339802f004a0cac1b181ad0131012e05686730096454c21b811303b60a5a03bc303008a07e42cb813480db002c1f6403b89ae06840ce8de6805f1ba4009870e803b096c16e8007225204340088077258a00741df802f00f205b40b5816707a60f2c01d833308da2d5c1fd80e50612586ca8395a306a6023c3f08e44805f00741ca801f04b60b74086801107a60f2c134806d1136457c0c5840e803b096c16e800722524b14086801100ee00bc00f9065056a4ddc00e8de2805f096c03b82dd000e04340089129258a01e40ad80d526ee05b40b581671eee35442a0846d007606ac01780e506125b8cb0d95072b4603cc7f8807d1f7a0a740d984ce81ab02e400483a3040e0346093820280f3043489492c500f2221464d961701de206a03cca3900f20c2440d40c1a4121d1205fc011016702ec0f640af800a0052054d7492ead01461ea80510226124c2a240a5803e0d0c024409d8512049c15f407383fe0d1415c401f803e018c583805780ae004c00a4063803e018c5c58017077e0b94037801100e6074c28a801480e701ccb5f8b52803f027400f8014813b2e942d985ab07fa45f4583401f974a0b940378035003d02161ca81d080e70b44145406f8d9a1b445a9406d93ca01ca00cc4f9003101a636896a680cf0ec40684063806a0b9202bc00b00c501060d08040809f057c19040458e7a01b2016c0352a35009638f80ae802b009400a801101390056022801500ce03046408313002a01a2012c025078a00b4033815501822e2436882f923ba165c027402d808a019c06085a50626074c44780a502ba18d4a37402580ce055402280c1078a00b40058009076a009402b823b26fa22f494085971136546c97e8c7d0d5e24d42b69147292a10dc616402d808a0054033857700de185c398888e802b02cc03385ab0e7a030401a8583274a571c92580a5002a04740bb935d075a13a40ab815b028200b2037c06701821114034405780ae0302034c0151891019e0348c7d016603040338c7100de0eac60b406f80ce31c4060806918fa1b340598035015222544478847226a02140088c8a80cf02fc0f8836f0a2e03040348c7d0d9a02cc0af80ff03ae016c1ca83bf00de223c89a8067031d02fe05980bf024e01a463e80b3181e20dc64040bf80d231f405980c10016005c89783e900c604e4193408d853202aa034c0bf0dd2023403440bf80d202cc0608d21190215b42c19475171102a606092fd0cc6005461f40a5802a2dc2046c00b0b6e1652037c0c125fa015e00a91de809f00541974045806a030200ac015008a012e8a981db014a51a2022c0150096454c250822b086e60b42a6856d0ade0a1c0c986a6802b00542459153094208ac08c8044802b128400a804f08fe02fa027d153002a076c250822b086e02942a28145009e0a0200ad153094208ac02581e7018202a463e86cd020a183c0e3808d00de15ac23e8623050205a40ba809502de518c2ed801500ae03543328137112e223c3e2927d226a09bc11d8c0f0b3e002c07040d58182015c06d8aa6811b454c250822b086e18b406a83d7028a023206ad153094208ac06a86a681532e8409780df16e602a4024960c81bf0eec0608035094204bc313860f01be2b5c56f8ac114022b3206fc04b094204bc313860f01be2e245c98b9b14022df206fc0c10cca03043688ba10c4e128430780df10a62284054804901c232049378c7881c303040708c690dc63192070d1330f9a3252054c4a10546050c054828081bf1b44a5940db81822a1c56f8ac1159a1b4417c831f254644ca02bc3a9073e0e84543404ba2a60774250822b086e19ac02594690a9a14e423f8057248a133407684948097454c0ee81150236015c02540d785fe0cc2069d0cf2185033e186822f0b5e095a019c0330ba50316522802c80ff0af4b144067af2e4ed463e405d80fe0ada029c0d70ab5006618280188073435c0ce8e1c806706bc02e80c50b9e014c0048067007200cc2e185cd0292034c1b480db019e15cca7740db804e0c5c003831521ae10442d583110736305a069c0c5035e019c02980390066170c2e785cd0292034c18a90d701b6053465f82312baa10440ac861681b7435c038847f03b2104430b40d38066052406280530ad6033e12481af029a32fc0a3888c818b019c01c83ec80cf014c01985c301a203bc02ec0f50ae6552a029c56d11de00ca01cc05d007200cc2e185cf00a608b411487b125fe1d6c361833706c9017601985cf0b8600441da8c5b06c900ce019822900a500ce2b6836506164e4c10485cd0b9e073c01983bf0072170c1a1855d02fa00141f680b318fa17ecbb18c910d861b0403391972332163c1ca805d04321354553405d80ba5dbc107405d82aa2fa402e92810b4a226c56689e50479017677f8f0b1c4e343406c8469043d014e2b5814c8067052401980ef045a0174b10403380a6005c01c85c30b9e17340628fbd1d02435c01981cf2726104406783390c2d00ce00382130066432406f86ef0e12104486c8469025a187a062c017018e4f240624053ac92005c2e185cf00a6001c86b82e70b620382029d649002e173c02980d302ce059430a40d3802e0c548c480c58ada0d92029c0530145029e12f920a8143) (q (ReplayFast.packedGroup 6 0x1c8405d856d0b9225641f68113007a03e200ec011062e081412a8003007207ac09a801d2da900e6008800304aa081418b814f04ca007601d91790fe61fa43ea8255078a000c05d826303da53441ab967d015a098420381c7049260aa008c01d002200e40eb8135085a003401a865d0b2e1cbc44b8815022222543ea83b10626017c377856d215e2f645c7923f05ee0f2ca1886d1035206ac09180b48073007401a801100860b7400480bb0072013ca178069112e212c029813500ba018e01d800c80bb00d4008831317b1014e008917d28d62f34926800c809f004409d4039803a00d400480bb0ada00441df87490796094c5ab942f112e223c41d809f026a00e40a78bd9062616940e190b680730e3c1c297e3263e00e4291401d80220402004c01d00110136025803b0165012614f82712b9e024a020d5cf057d00ee5d09153094210dc11580908073165c00640338046167c02b80c707da340c6a484af2125007e2e285bf01a5000e00181008027167c0118302800702ac00d805705da003402b808d0312006c00180130b3e169401981a7178e007a009c0570006003400b83bf011a062400d81270026211494093bd003f00141014013801a121409380130b0a14b4357800504060e5c39887d10f8e040a006c01f001a19045e040318db60d34366803505f60f043da83ab2ede1f6c3fa888306821024adc8211035627b200fc6410035003600680148033167c011400d87a60034018859f2f2e22843ba88a51096001432e8019003e00e41d8866d00aa12dc3078a0d059a5744a5881db00c100e600680390da229f403d8b46807301f4006401f803e0032018c005001a060cbcb88a5114222a4425877522be007c2b6800d003200d401885090baa069c20582cd00ce19f2018c6792dae34240508042803f01bc04440198c8202bc0bb8b47001a093c197400d8c8204ca000c30104a600c41c593f900720d9400f8001003260041b2800101760032018c30127f200e41b2801f000200641c380bb067900661c6962902f650249f982db01020064201400186020d9400f803900020e3403f9629010a0ad405d80490d924fe401d85cd0b8e00c42a28241097e0102024c2b527f205bc9f982db037a3ed47378fe5014e001a01dc01f06ca422c6a38ee7000e06dc47b8795006a06d2000c0bb00725604268836502c6007c0b28be50602055c0ad81ad010a038c8458e6f025a00ec03882090002171c28f804180ee423a000cd47211606dc840800101b241bcb0e846908b6424483b85e7134a105c062403b9a8e13440d6814d05be5de422b81b721021cac0038519255a014a01cc011060100de01a80a30746081a015c26905720acc0948132805301bc97e4023802a015c014802b22fa05640119707017600dc0eb815f009e03fc03a80cf003a010a01bc02b005202ec8be815900465c1c01c805707d900a63ec8159008203fc015803b004e45f401197070a760124014832502c60fb401b4049808203fc015917d02b2008cb8385d107da00e201dc04101fe00ac8be815900465c1c1f6803a808301940154039807206840cf8df48067002c3c3402b805645f40ac80230186039c016c5d90baa15b405d402b821e19d40af806d008100a60148032804316c4159401b80560054008800b0036002415f83970099006e015804900ba0054008800b057e0ae41598155003616942dc802102ce3c32015c049002a002c32e80b900ba00ac366802d1136004c8af8063034e00842eb80af06ca007c0dc81732f49018e00a800b017200d400b83bf0812348c05283b50085017600a801300c5012600a8005002a002c008893500ba005c1f480b9021a0096009800b0dd24b3402481c504620092031c00b012e16dc0b385d680bb206400a8011057e0ae449a8271090e0acc136884525025b54026c005040d006e0098011009a055400285a9001601742e98f0d0bf6175c0e08c6302ce006c0048397040501760268155000a0174009800b02e6018c1b297a51bc6171c0b183f9050901760058063030901360b882a080570134015812717b90136026801109b200aa026c02b002e0efc00580bf011e00d400481d3076a223c0268b5280b7002c0f6400382aa000c17e4041808201e201ec05b011600f410580c900ba273201bc1f7006d01f601a862480f301e44c2405f84d600541d8801100fa079402f808f84ce049c015405f80be075c03e86cf003e0284047899507c60ae202fc01103ae07bc03e821704c6017c1238269134214bc12b405f802201f41318011085a089449783b1049a1c8c13480a12e9a222442586bd045e19b4090805e8143183c02a407d815210b40838b5303ae01f405040a9876202ec05c40a18022081416181ff040e16ac33c91851146211c452884b0daa0f8c242865f013214bc1a880550c1e023c209834f015101561d8945b00a901f603e865f00221abc35586cd0d9e07fc1028485040e026633c866d076209342d583e3230a22849088585029e518c02a860f04ee0b3414780a1296101f6216807d0d9a1b3c083407d80fa10b406a809906ae5e3c08340d5802210b41d880d516da079409e40d580fa023c04cc60f125e0264a6f945b0392124a04cc07d085a0ec41828099027a041c0998347027e023a04cc30500fa0ec43a38054811f19e42d5895680fb) (ReplayFast.packedGroup 5 0x17c1d880030e7a19b409084b700c20a52005c6e10131002639e8012800f0f4caf480212f2d000600080a30022049c0654001800619e41e9873d0022004c3a288a510965b5c28488a922be1f14060860f000e000416e800b00120e541d68a2708aa102c1a181a728e6175400e917d26fe006c024401d800606ac0d4867907a6030410e8745114a212cb6b84690e7a01cc2de84d12c3a06040164009800a000c39e801100260b7433c83d3003a0d0c51383a300110076001873d001603fc000867907a600440098745114a212cb6b8509003a17542de84d105ba001c060860f08d222a48af87c52d4a0e340a78ce5004a289c22a840b043a06ac00280732c3a00b639e849f025200acae78202804b00141d180110011007600580ff000619e41e9873d0022004c3a288a922be0304307800700020b740d3840b081a0e8c1a196a5071a056c0b1836d0013034401b400780020b74008800b00060f4c33c80bb000e002489483952c4207ec45288a91096457cb6b801d0a12176a000c2dd0022002c00183d30cf21cf42b680bb0646001c0049129072a004c3a296211152457c00e800500020b94bd2401d834e5de4206822701ae0b92004c0830011004600e84d10006010c008803505ba19741e98679000a45f402286250182289c35586d1043a037401f893f170a06a40d584690f06587200ec0030e7a00742de804305ba1974001801d008a0f4c01a86250d5600fc28480dd034e00b200ec0030086004400583d3003200d433c87450c4a2294368884b04f62de49a9801badda0032008c03505ba0f4c2d6865d0cf2494c2d886df114a18940608a27007e03743e286d1043a04c423481ab08aa4984093835c8017000c33c8011001622ec021400b800619e41e9800b22fa0c343a288a922be22848a688a510961f1400881a3014614fc00281fc802302740028003006a0f4c00580230b3e189436882c68017000c00281ed060202ec005801100c5005e02286248017002cae3804301d100461e9806b00221e0c5af8069175d0046020827880170f4c33c82c88007001400e801b0796004401d80030cba002c368943103024d12005c65d0036002c00b8057017204341f4804b001a021c4a2803116a624d40124003803a0044001800b0096043201dc01d00220334006804b00b500760088317003a00ec5b386d1285e225c44a884b0faa013c604804d2dda1af4021860f089a5162026c04d0019013e8be8135009e4c74006404f8626305201dc13b078a007432e8011062e1b4417c9301029e055409a80230a6a00e405c803b007b170cbf1403b87da216201cd5510936193c325802322fa))) (q (ReplayFast.packedGroup 4 0x151c2e285c9005e00ca004c5350006001caf488a10eea00d432e80290e7a0fb4011856d007a151c0b5803910b1001e00080030e7a001400388a1229a002c390800f07da009c004800d0ce64e04aed84750026006ca33801105524bac13c401b80060014005800f0e7a0fb40138009001a000433993812bb611d400983d30046004499f85bf0b8a034c1014013891e001c454915f1142453445291cf07a6081c15f89d3037e240c139814f046a59fc2c88ce1003e0aca004c00b000a003c0138003000e22a48af88a1229a2294425881f07a6197c004917d0026081c16082b304e20afc0e6924d094e5bcc0df82e1088209140a880b680270344008c1270a7e0a22007c00b03ae0002005c003000e22848a68005034a002c0078011040e0de413c4011824e5b5415f400f84065b54144400b80061cf40058005000e228c3ee80bd114a212c40f80010cf210b4006801104060acc15282a12456092c489924d0d7a129c170845f001e047c3b84011800e2294425812704e2011c02a400b8006001c450914d000a000439e81a50016081cb6a82bf076224bc216802b029e518c1f880590d2a479a005c005034a034400180071142453445187d50002049cb6a834505ee0a2402f842d001a197c242856d001614b43578547020a0c740e38001049a) (q (ReplayFast.packedGroup 3 0x26000804b001e0064007917d000619e41e98745114a212c40f8815000e00d431286d1000a003400480010e7a0fb45a484830496002c577400f800a00040258003000e00d41e980170006001c006878300121b445a64009800e00d432e800100060f4c33c873d0b0657a437083ed114a228440a881f109645343ba8009000a00a4025800d0f0615b45af82d5227e52b457a814f046a190c0078b7b0b66002a007c695013601440ed945b2fae183c5c8827724ea4882005c66d0a1a493412e84a5059a02c404a885680130014000804b000e000c32e95e911421dd401a802922fa1cf41f6800d0a6a002405c856d0046) (ReplayFast.packedGroup 1 0x15000a000c0038009000200d4216800d0f06075c1e9800b0c4a1b44084400b8006002400081d70089)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37169 : (runProg 6 (evenMask 217) (s37169,get4 s37169 0) p37169).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3918 := (m.poolC true [28] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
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
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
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
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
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
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h11 h15 h32 h64 h78 h91 h96 h106 h107 h112 h114 h120
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u75 := (R u11 Z493 11)
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u112 (R u106 (R u78 Z2387 78) 106) 112)
  have u48 := (R u112 Z2454 112)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have u3 := (R u11 (R u4 (R u1 Z90 1) 4) 11)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s37169 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3632,(R Z7627 u110 110),(R u1 Z4 1)⟩,⟨Z966,(R (R Z4606 u107 107) u120 120),Z966,Z966⟩,⟨(R u32 Z1618 32),Z5534,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2649,(R Z7018 u110 110),Z2649,Z2649⟩⟩,⟨⟨(R u65 Z202 65),Z3858,(R Z7722 u64 64),(R u65 Z202 65)⟩,⟨Z1117,(R Z5079 u107 107),Z1117,Z1117⟩,⟨Z1871,(R (R Z5813 u107 107) u120 120),Z1871,Z1871⟩,⟨(R u53 Z2818 53),(R Z7144 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z431 65),Z4208,(R Z7827 u110 110),(R u65 Z431 65)⟩,⟨(R u121 Z1270 121),(R (R Z5213 u91 91) u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2026,Z6742,Z2026,Z2026⟩,⟨Z3088,Z7386,Z3088,Z3088⟩⟩,⟨⟨(R u15 (R u11 Z706 11) 15),(R (R Z4354 u91 91) u120 120),(R u15 (R u11 Z706 11) 15),(R u15 (R u11 Z706 11) 15)⟩,⟨Z1479,Z5371,Z1479,Z1479⟩,⟨Z2319,Z6918,Z2319,Z2319⟩,⟨Z3352,Z7468,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3686,Z7654,(R u65 Z28 65)⟩,⟨(R u68 Z1002 68),Z4638,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1712,(R Z5583 u120 120),Z1712,Z1712⟩,⟨(R u114 Z2694 114),Z7053,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u78 Z262 78),Z3882,Z7751,(R u78 Z262 78)⟩,⟨Z1135,Z5104,Z1135,Z1135⟩,⟨Z1926,Z5989,Z1926,Z1926⟩,⟨(R Z2881 u64 64),Z7170,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u15 (R u11 Z500 11) 15),Z4246,(R (R Z7850 u64 64) u110 110),(R u15 (R u11 Z500 11) 15)⟩,⟨Z1314,Z5263,Z1314,Z1314⟩,⟨Z2060,Z6796,Z2060,Z2060⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7406,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u15 (R u11 Z724 11) 15),(R Z4406 u120 120),(R u15 (R u11 Z724 11) 15),(R u15 (R u11 Z724 11) 15)⟩,⟨Z1509,(R Z5414 u120 120),Z1509,Z1509⟩,⟨Z2412,Z6939,Z2412,Z2412⟩,⟨Z3418,Z7486,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3738,(R Z7681 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1038 53),Z4708,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1776,Z5684,Z1776,Z1776⟩,⟨(R u53 Z2732 53),Z7079,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z328 u79 79),Z4122,Z7779,(R Z328 u79 79)⟩,⟨Z1176,(R Z5144 u120 120),Z1176,Z1176⟩,⟨Z1963,(R Z6489 u64 64),Z1963,Z1963⟩,⟨(R u121 Z2937 121),Z7318,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4278 u107 107),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1363,Z5310,Z1363,Z1363⟩,⟨(R u106 Z2166 106),(R Z6835 u110 110),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R Z3233 u64 64),Z7431,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z851 65),Z4493,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u32 Z1554 32),(R Z5453 u91 91),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u112 Z2486 112),Z6968,(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨Z3527,Z7549,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3803,Z7702,(R u68 Z165 68)⟩,⟨Z1088,Z5057,Z1088,Z1088⟩,⟨(R u4 Z1831 4),Z5730,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2757 53),(R Z7114 u110 110),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4176 u120 120),Z7805,(R u68 Z361 68)⟩,⟨(R u32 Z1200 32),Z5184,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2001,(R Z6672 u64 64),Z2001,Z2001⟩,⟨(R u57 Z3012 57),(R Z7349 u110 110),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z651 u79 79),Z4309,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1436,(R Z5336 u120 120),Z1436,Z1436⟩,⟨Z2252,(R Z6873 u64 64),Z2252,Z2252⟩,⟨Z3261,Z7447,Z3261,Z3261⟩⟩,⟨⟨(R u114 Z903 114),Z4533,(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u15 Z1570 15),(R Z5487 u91 91),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6990,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3585,Z7582,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3639,(R Z7632 u64 64),(R u1 Z13 1)⟩,⟨Z970,(R Z4612 u107 107),Z970,Z970⟩,⟨(R (R u32 Z1629 32) u64 64),Z5541,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R Z2662 u113 113),(R Z7023 u110 110),(R Z2662 u113 113),(R Z2662 u113 113)⟩⟩,⟨⟨(R u65 Z212 65),Z3862,(R Z7728 u110 110),(R u65 Z212 65)⟩,⟨Z1121,Z5085,Z1121,Z1121⟩,⟨(R u53 Z1891 53),(R Z5833 u120 120),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2822 53),Z7155,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4218 u107 107),Z7834,(R (R Z462 u14 14) u42 42)⟩,⟨(R Z1282 u91 91),(R Z5219 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2030,(R Z6747 u64 64),Z2030,Z2030⟩,⟨Z3098,(R Z7392 u110 110),Z3098,Z3098⟩⟩,⟨⟨(R u15 (R u11 Z710 11) 15),(R Z4361 u91 91),(R u15 (R u11 Z710 11) 15),(R u15 (R u11 Z710 11) 15)⟩,⟨Z1487,(R (R Z5386 u107 107) u120 120),Z1487,Z1487⟩,⟨Z2334,Z6924,Z2334,Z2334⟩,⟨Z3359,(R Z7473 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3696,(R Z7659 u64 64),(R u65 Z32 65)⟩,⟨(R u68 Z1010 68),Z4644,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u106 Z1740 106),(R Z5654 u107 107),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u114 Z2706 114),Z7066,(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨(R u78 Z269 78),Z3886,Z7756,(R u78 Z269 78)⟩,⟨Z1154,Z5112,Z1154,Z1154⟩,⟨Z1933,(R Z6100 u64 64),Z1933,Z1933⟩,⟨(R Z2885 u64 64),Z7297,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u11 (R Z517 u3 3) 11),(R Z4253 u91 91),(R u11 (R Z517 u3 3) 11),(R u11 (R Z517 u3 3) 11)⟩,⟨Z1325,Z5267,Z1325,Z1325⟩,⟨(R u112 Z2071 112),(R Z6805 u64 64),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3179 u64 64),Z7412,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4413,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1518,(R Z5419 u91 91),Z1518,Z1518⟩,⟨(R u15 Z2416 15),Z6943,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3427,Z7501,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3745,(R Z7686 u64 64),(R u4 Z151 4)⟩,⟨(R u117 Z1053 117),(R Z4717 u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1791 u3 3),(R Z5704 u120 120),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u117 Z2739 117),Z7089,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4132 u91 91),(R Z7786 u64 64),(R Z333 u79 79)⟩,⟨Z1180,(R Z5157 u107 107),Z1180,Z1180⟩,⟨(R Z1972 u110 110),Z6495,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2944 121),(R Z7331 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4284,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1399 32),(R Z5316 u91 91),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R (R u106 Z2186 106) u122 122),Z6839,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3242,Z7435,Z3242,Z3242⟩⟩,⟨⟨Z885,(R Z4500 u120 120),Z885,Z885⟩,⟨(R u32 Z1558 32),(R Z5461 u91 91),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u112 Z2490 112),Z6975,(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨Z3538,Z7555,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3826,(R Z7708 u110 110),(R u68 Z169 68)⟩,⟨Z1098,Z5062,Z1098,Z1098⟩,⟨(R u4 Z1837 4),(R Z5749 u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 (R u114 Z2784 114) 117),Z7119,(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4182,(R Z7811 u64 64),(R u68 Z371 68)⟩,⟨(R Z1229 u96 96),Z5190,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2007,Z6716,Z2007,Z2007⟩,⟨(R u121 Z3026 121),(R Z7361 u64 64),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4321 u91 91),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1444 u91 91),Z5352,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R (R Z2268 u42 42) u48 48),Z6881,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R u112 Z3302 112),(R Z7452 u64 64),(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩,⟨⟨Z917,Z4541,Z917,Z917⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R Z5503 u91 91) u120 120),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨(R u114 Z2605 114),Z6999,(R u114 Z2605 114),(R u114 Z2605 114)⟩,⟨Z3593,(R Z7596 u64 64),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3671,Z7637,(R (R u1 Z18 1) u3 3)⟩,⟨(R u4 Z980 4),(R Z4617 u107 107),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1659,(R Z5556 u107 107),Z1659,Z1659⟩,⟨Z2671,Z7028,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z219 65),Z3874,(R Z7732 u64 64),(R u65 Z219 65)⟩,⟨Z1125,(R Z5090 u91 91),Z1125,Z1125⟩,⟨(R u117 Z1907 117),(R Z5863 u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2846 117),Z7160,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u78 Z472 78),Z4233,(R Z7838 u110 110),(R u78 Z472 78)⟩,⟨Z1302,(R Z5226 u107 107),Z1302,Z1302⟩,⟨Z2040,Z6779,Z2040,Z2040⟩,⟨(R Z3102 u122 122),Z7398,(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨(R u15 Z714 15),(R Z4366 u91 91),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1498,Z5392,Z1498,Z1498⟩,⟨(R Z2345 u110 110),Z6930,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3376,Z7477,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3726,(R Z7666 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4694 u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u106 Z1749 106),Z5661,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2722 53),Z7070,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z281,Z3926,Z7760,Z281⟩,⟨Z1160,(R Z5129 u107 107),Z1160,Z1160⟩,⟨Z1942,Z6361,Z1942,Z1942⟩,⟨(R u57 Z2918 57),Z7301,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u11 (R u4 Z554 4) 11),Z4260,(R u11 (R u4 Z554 4) 11),(R u11 (R u4 Z554 4) 11)⟩,⟨(R Z1336 u122 122),(R Z5283 u107 107),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u57 Z2100 57),Z6823,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3183,(R Z7422 u64 64),Z3183,Z3183⟩⟩,⟨⟨Z811,Z4420,Z811,Z811⟩,⟨(R u78 Z1534 78),(R Z5426 u91 91),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u15 Z2420 15),Z6948,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3491,Z7516,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3784,(R Z7693 u110 110),(R u4 Z156 4)⟩,⟨(R u117 Z1062 117),Z4722,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1815 u107 107),(R Z5717 u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u117 Z2745 117),(R Z7106 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4148,(R Z7791 u110 110),(R u4 Z340 4)⟩,⟨Z1186,(R Z5163 u107 107),Z1186,Z1186⟩,⟨Z1977,Z6541,Z1977,Z1977⟩,⟨(R u57 Z2953 57),Z7338,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u15 Z611 15),(R Z4297 u120 120),(R u15 Z611 15),(R u15 Z611 15)⟩,⟨Z1404,(R (R Z5323 u91 91) u120 120),Z1404,Z1404⟩,⟨(R u11 Z2193 11),(R Z6855 u64 64),(R u11 Z2193 11),(R u11 Z2193 11)⟩,⟨Z3246,Z7439,Z3246,Z3246⟩⟩,⟨⟨(R Z890 u50 50),Z4505,(R Z890 u50 50),(R Z890 u50 50)⟩,⟨(R u32 Z1562 32),(R (R Z5476 u91 91) u107 107),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u112 Z2500 112),Z6979,(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3563,(R Z7566 u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3830,Z7712,(R u68 Z173 68)⟩,⟨Z1102,(R Z5069 u120 120),Z1102,Z1102⟩,⟨(R u68 Z1853 68),(R (R Z5792 u107 107) u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2788 117),Z7129,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4188,Z7818,(R u68 Z378 68)⟩,⟨(R (R Z1233 u96 96) u120 120),Z5194,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2012,Z6728,Z2012,Z2012⟩,⟨Z3072,Z7367,Z3072,Z3072⟩⟩,⟨⟨(R u78 Z690 78),(R (R Z4334 u91 91) u107 107),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1469,(R Z5359 u120 120),Z1469,Z1469⟩,⟨(R u106 Z2284 106),Z6889,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3323,(R Z7457 u110 110),Z3323,Z3323⟩⟩,⟨⟨Z932,Z4548,Z932,Z932⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R Z5507 u91 91),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨(R (R u114 (R Z2611 u113 113) 114) u122 122),Z7004,(R (R u114 (R Z2611 u113 113) 114) u122 122),(R (R u114 (R Z2611 u113 113) 114) u122 122)⟩,⟨Z3613,(R Z7604 u64 64),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3679,(R Z7642 u64 64),(R u65 Z24 65)⟩,⟨(R u4 Z987 4),(R Z4633 u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u65 Z1692 65),Z5563,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2683,(R (R Z7033 u64 64) u110 110),Z2683,Z2683⟩⟩,⟨⟨(R Z250 u14 14),Z3878,(R Z7740 u64 64),(R Z250 u14 14)⟩,⟨Z1129,(R Z5099 u91 91),Z1129,Z1129⟩,⟨(R u117 Z1914 117),Z5868,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2869,Z7165,Z2869,Z2869⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R Z4240 u120 120),(R Z7842 u64 64),(R u106 (R u78 Z479 78) 106)⟩,⟨Z1310,(R Z5249 u107 107),Z1310,Z1310⟩,⟨(R Z2052 u48 48),Z6788,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7402,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u15 (R u11 Z718 11) 15),(R Z4385 u107 107),(R u15 (R u11 Z718 11) 15),(R u15 (R u11 Z718 11) 15)⟩,⟨(R u32 Z1502 32),Z5396,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),Z6935,(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨Z3412,(R Z7482 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3732,Z7675,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1030 53),Z4701,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1765,(R Z5677 u107 107),Z1765,Z1765⟩,⟨(R u53 Z2726 53),Z7074,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u15 Z301 15),(R Z3958 u120 120),(R (R Z7765 u64 64) u110 110),(R u15 Z301 15)⟩,⟨Z1165,Z5135,Z1165,Z1165⟩,⟨Z1949,Z6449,Z1949,Z1949⟩,⟨(R u57 Z2927 57),Z7305,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4269,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1340 u122 122),Z5304,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6828 u64 64),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R (R Z3207 u110 110) u122 122),Z7427,(R (R Z3207 u110 110) u122 122),(R (R Z3207 u110 110) u122 122)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4478 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u78 Z1545 78),(R Z5430 u91 91),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u112 Z2435 112),(R Z6958 u64 64),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3500,Z7533,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3791,Z7698,(R u68 Z161 68)⟩,⟨(R u117 Z1069 117),Z4728,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1822 4),(R Z5723 u107 107),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 (R Z2752 u113 113) 117),Z7110,(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4169,(R Z7796 u64 64),(R u4 Z347 4)⟩,⟨(R u32 Z1193 32),Z5169,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z1986,Z6557,Z1986,Z1986⟩,⟨(R u57 Z3002 57),(R Z7342 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4302,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u32 Z1412 32),Z5328,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u11 Z2207 11),(R Z6868 u64 64),(R u11 Z2207 11),(R u11 Z2207 11)⟩,⟨Z3257,(R Z7443 u64 64),Z3257,Z3257⟩⟩,⟨⟨Z895,Z4510,Z895,Z895⟩,⟨Z1566,(R (R Z5480 u91 91) u107 107),Z1566,Z1566⟩,⟨(R u112 (R Z2504 u110 110) 112),Z6985,(R u112 (R Z2504 u110 110) 112),(R u112 (R Z2504 u110 110) 112)⟩,⟨Z3570,(R Z7577 u64 64),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3835,Z7718,(R u1 Z180 1)⟩,⟨Z1110,(R Z5073 u91 91),Z1110,Z1110⟩,⟨(R u68 Z1860 68),(R (R Z5807 u107 107) u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2808 53),Z7135,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4196 u91 91),(R Z7822 u64 64),(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),Z5205,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2021,Z6736,Z2021,Z2021⟩,⟨(R Z3078 u64 64),Z7380,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z4340 u91 91),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1473,(R Z5364 u107 107),Z1473,Z1473⟩,⟨Z2296,Z6898,Z2296,Z2296⟩,⟨Z3337,Z7461,Z3337,Z3337⟩⟩,⟨⟨(R Z941 u3 3),(R Z4590 u107 107),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R u32 Z1611 32),Z5529,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2635,Z7010,Z2635,Z2635⟩,⟨Z3617,Z7621,Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3633,(R Z7628 u110 110),(R u1 Z6 1)⟩,⟨(R Z967 u91 91),(R (R Z4608 u107 107) u120 120),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u32 Z1620 32),(R Z5538 u120 120),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2659,Z7019,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z206 65),Z3859,Z7724,(R u65 Z206 65)⟩,⟨Z1118,Z5080,Z1118,Z1118⟩,⟨(R u53 Z1874 53),(R Z5814 u107 107),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2819 53),Z7146,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z436 u75 75),Z4209,Z7830,(R Z436 u75 75)⟩,⟨(R u121 Z1271 121),(R Z5214 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2027,Z6743,Z2027,Z2027⟩,⟨Z3095,(R Z7387 u64 64),Z3095,Z3095⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z4356 u91 91) u120 120),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1481,Z5372,Z1481,Z1481⟩,⟨Z2320,Z6920,Z2320,Z2320⟩,⟨Z3353,Z7469,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3690,Z7655,(R u65 Z29 65)⟩,⟨(R u68 Z1004 68),Z4640,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1734 u42 42),Z5584,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u114 Z2695 114),Z7056,(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨(R u78 Z263 78),Z3883,Z7752,(R u78 Z263 78)⟩,⟨Z1146,(R Z5106 u107 107),Z1146,Z1146⟩,⟨Z1928,Z6053,Z1928,Z1928⟩,⟨Z2882,(R Z7172 u64 64),Z2882,Z2882⟩⟩,⟨⟨(R u15 (R u11 Z505 11) 15),Z4248,(R (R Z7851 u64 64) u110 110),(R u15 (R u11 Z505 11) 15)⟩,⟨Z1315,(R Z5264 u120 120),Z1315,Z1315⟩,⟨(R u112 Z2061 112),Z6798,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7409,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u15 Z725 15),(R Z4408 u120 120),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u32 Z1511 32),Z5415,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2413,Z6940,Z2413,Z2413⟩,⟨Z3420,(R Z7487 u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3739,(R Z7682 u110 110),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1039 53),(R Z4713 u120 120),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1782,Z5685,Z1782,Z1782⟩,⟨(R u53 Z2735 53),Z7080,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z329 u79 79),Z4124,(R Z7781 u64 64),(R Z329 u79 79)⟩,⟨Z1177,Z5145,Z1177,Z1177⟩,⟨Z1966,(R Z6491 u64 64),Z1966,Z1966⟩,⟨(R u121 Z2938 121),(R Z7319 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4280 u107 107),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1394,Z5312,Z1394,Z1394⟩,⟨(R u106 Z2177 106),Z6836,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z3234 u64 64),Z7432,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z854 65),Z4496,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u32 Z1555 32),(R (R Z5455 u91 91) u107 107),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u112 Z2487 112),(R Z6970 u64 64),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3528,(R Z7551 u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3806,Z7703,(R u68 Z166 68)⟩,⟨Z1090,(R Z5058 u91 91),Z1090,Z1090⟩,⟨(R u4 Z1833 4),Z5731,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2761 53),Z7115,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4177,Z7806,(R u68 Z365 68)⟩,⟨(R u32 Z1202 32),Z5186,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2002,(R Z6709 u64 64),Z2002,Z2002⟩,⟨(R u57 Z3013 57),Z7350,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z679 78),Z4310,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5337,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R (R Z2264 u42 42) u48 48),Z6876,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z3263,Z7448,Z3263,Z3263⟩⟩,⟨⟨(R u114 Z905 114),Z4536,(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R u15 Z1572 15),(R (R Z5499 u91 91) u120 120),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u114 Z2598 114),(R Z6991 u64 64),(R u114 Z2598 114),(R u114 Z2598 114)⟩,⟨Z3586,Z7586,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3641,Z7633,(R u1 Z14 1)⟩,⟨(R u4 Z973 4),(R Z4613 u107 107),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5551 u107 107),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R Z2663 u113 113),Z7024,(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨(R u65 Z213 65),Z3866,(R (R Z7729 u64 64) u110 110),(R u65 Z213 65)⟩,⟨Z1122,Z5086,Z1122,Z1122⟩,⟨(R u117 Z1900 117),(R Z5834 u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2843 117),Z7156,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4220 u107 107),Z7835,(R Z464 u42 42)⟩,⟨Z1288,(R Z5220 u91 91),Z1288,Z1288⟩,⟨Z2031,Z6767,Z2031,Z2031⟩,⟨(R Z3099 u122 122),Z7395,(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨(R u15 (R u11 Z711 11) 15),(R Z4362 u91 91),(R u15 (R u11 Z711 11) 15),(R u15 (R u11 Z711 11) 15)⟩,⟨Z1495,(R Z5387 u107 107),Z1495,Z1495⟩,⟨Z2336,Z6925,Z2336,Z2336⟩,⟨Z3372,Z7474,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3719,Z7661,(R u65 Z33 65)⟩,⟨(R u68 Z1012 68),Z4646,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u106 Z1743 106),Z5655,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u114 Z2707 114),(R Z7067 u64 64),(R u114 Z2707 114),(R u114 Z2707 114)⟩⟩,⟨⟨Z270,Z3910,Z7757,Z270⟩,⟨Z1155,Z5113,Z1155,Z1155⟩,⟨Z1935,Z6129,Z1935,Z1935⟩,⟨(R u57 Z2914 57),Z7298,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z546,(R Z4254 u91 91),Z546,Z546⟩,⟨Z1326,(R Z5280 u107 107),Z1326,Z1326⟩,⟨(R Z2079 u120 120),Z6812,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R Z3180 u64 64),Z7415,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4414,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1531,(R Z5420 u91 91),Z1531,Z1531⟩,⟨(R u15 Z2417 15),Z6944,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3467,Z7506,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3749,(R Z7687 u64 64),(R u4 Z152 4)⟩,⟨(R u117 Z1056 117),(R Z4718 u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1803,Z5705,Z1803,Z1803⟩,⟨(R u117 Z2740 117),Z7093,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z334,Z4134,Z7788,Z334⟩,⟨Z1181,(R Z5160 u107 107),Z1181,Z1181⟩,⟨(R Z1974 u110 110),Z6512,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R u121 (R Z2945 u113 113) 121) u122 122),Z7332,(R (R u121 (R Z2945 u113 113) 121) u122 122),(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩⟩,⟨⟨(R u68 Z592 68),Z4293,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1400 32),(R (R Z5318 u91 91) u107 107),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6846,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3243,Z7436,Z3243,Z3243⟩⟩,⟨⟨(R Z887 u50 50),Z4501,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u32 (R u15 Z1559 15) 32),(R Z5462 u91 91),(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨(R u112 Z2497 112),Z6976,(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3539,(R Z7556 u64 64),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3827,Z7709,(R u68 Z170 68)⟩,⟨Z1099,(R Z5064 u107 107),Z1099,Z1099⟩,⟨(R u4 Z1838 4),Z5750,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 (R u114 Z2785 114) 117),Z7122,(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4184,(R (R Z7814 u64 64) u110 110),(R u68 Z372 68)⟩,⟨(R (R Z1230 u96 96) u120 120),Z5191,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2008,Z6717,Z2008,Z2008⟩,⟨(R u121 Z3027 121),Z7364,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4324 u91 91),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R (R Z1445 u91 91) u96 96),(R Z5354 u107 107),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R u112 (R u106 Z2279 106) 112),(R Z6883 u64 64),(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨(R (R Z3312 u96 96) u120 120),Z7454,(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨Z924,Z4544,Z924,Z924⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5504 u91 91) u120 120),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R (R u114 (R Z2607 u113 113) 114) u122 122),(R Z7000 u64 64),(R (R u114 (R Z2607 u113 113) 114) u122 122),(R (R u114 (R Z2607 u113 113) 114) u122 122)⟩,⟨Z3594,Z7598,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3672,Z7638,(R u65 Z20 65)⟩,⟨(R u4 Z982 4),(R Z4620 u107 107),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u1 Z1663 1),(R Z5557 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2672,Z7029,Z2672,Z2672⟩⟩,⟨⟨Z225,Z3875,Z7735,Z225⟩,⟨Z1126,(R (R Z5093 u91 91) u107 107),Z1126,Z1126⟩,⟨(R u117 Z1909 117),(R Z5864 u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2847 117),Z7161,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4234,(R (R Z7839 u64 64) u110 110),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1305,Z5232,Z1305,Z1305⟩,⟨Z2042,Z6781,Z2042,Z2042⟩,⟨(R Z3104 u122 122),Z7399,(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨(R u15 Z715 15),(R Z4368 u91 91),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1499,(R Z5393 u120 120),Z1499,Z1499⟩,⟨(R Z2346 u110 110),(R Z6931 u64 64),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3378,(R Z7478 u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3727,Z7667,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1018,(R Z4696 u120 120),Z1018,Z1018⟩,⟨(R u114 Z1750 114),(R Z5672 u107 107),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u53 Z2723 53),Z7071,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u15 Z289 15),(R Z3938 u107 107),Z7761,(R u15 Z289 15)⟩,⟨Z1161,Z5130,Z1161,Z1161⟩,⟨Z1943,Z6409,Z1943,Z1943⟩,⟨(R u57 Z2920 57),Z7302,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u11 (R u4 Z555 4) 11),Z4265,(R u11 (R u4 Z555 4) 11),(R u11 (R u4 Z555 4) 11)⟩,⟨(R Z1337 u122 122),(R Z5288 u120 120),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u57 Z2102 57),Z6824,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3199,Z7423,Z3199,Z3199⟩⟩,⟨⟨(R u1 Z814 1),Z4469,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u78 Z1536 78),(R (R Z5427 u91 91) u120 120),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u15 Z2421 15),Z6950,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3493,Z7520,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3786,Z7694,(R u4 Z157 4)⟩,⟨(R u117 Z1064 117),Z4724,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1816 u107 107),(R Z5720 u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u117 Z2749 117),Z7107,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4156 u107 107),(R (R Z7793 u64 64) u110 110),(R u4 Z341 4)⟩,⟨(R u32 Z1187 32),(R Z5164 u107 107),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z1981,Z6545,Z1981,Z1981⟩,⟨Z2999,(R Z7339 u110 110),Z2999,Z2999⟩⟩,⟨⟨(R u15 Z614 15),(R Z4298 u120 120),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R u32 Z1405 32),(R Z5324 u91 91),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2194,(R Z6862 u64 64),Z2194,Z2194⟩,⟨Z3247,(R Z7440 u110 110),Z3247,Z3247⟩⟩,⟨⟨Z891,Z4506,Z891,Z891⟩,⟨(R u32 (R u15 Z1563 15) 32),(R (R (R Z5477 u91 91) u107 107) u120 120),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨(R u112 (R Z2501 u110 110) 112),Z6980,(R u112 (R Z2501 u110 110) 112),(R u112 (R Z2501 u110 110) 112)⟩,⟨Z3564,Z7567,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3831,Z7713,(R u68 Z174 68)⟩,⟨Z1105,Z5070,Z1105,Z1105⟩,⟨(R u68 Z1854 68),(R Z5793 u107 107),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2789 117),Z7130,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4190,(R Z7819 u110 110),(R u68 Z379 68)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5199 u107 107),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2013,(R Z6730 u64 64),Z2013,Z2013⟩,⟨(R Z3073 u64 64),Z7368,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4336 u91 91) u107 107),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1470,Z5360,Z1470,Z1470⟩,⟨(R u112 Z2285 112),Z6892,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3325,Z7458,Z3325,Z3325⟩⟩,⟨⟨Z935,Z4549,Z935,Z935⟩,⟨(R u32 Z1607 32),(R Z5508 u91 91),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2613,Z7006,Z2613,Z2613⟩,⟨Z3614,Z7615,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3682,Z7643,(R u65 Z25 65)⟩,⟨(R u4 Z989 4),(R Z4634 u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u65 Z1698 65),Z5564,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2684,Z7034,Z2684,Z2684⟩⟩,⟨⟨(R Z253 u14 14),Z3879,Z7745,(R Z253 u14 14)⟩,⟨Z1130,(R Z5100 u91 91),Z1130,Z1130⟩,⟨(R u117 Z1917 117),(R Z5869 u120 120),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2875,(R Z7166 u64 64),Z2875,Z2875⟩⟩,⟨⟨(R u106 Z482 106),Z4242,(R Z7843 u110 110),(R u106 Z482 106)⟩,⟨Z1311,(R Z5254 u120 120),Z1311,Z1311⟩,⟨(R Z2055 u48 48),Z6790,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7403,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u15 Z720 15),(R Z4388 u107 107),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u32 Z1504 32),(R Z5408 u120 120),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R (R (R Z2371 u14 14) u42 42) u48 48),Z6936,(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R (R Z2371 u14 14) u42 42) u48 48)⟩,⟨Z3413,(R Z7483 u110 110),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3733,Z7676,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1032 53),Z4702,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1770,(R Z5678 u107 107),Z1770,Z1770⟩,⟨(R u53 Z2728 53),Z7075,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z304 u3 3),Z3962,Z7766,(R Z304 u3 3)⟩,⟨Z1169,Z5136,Z1169,Z1169⟩,⟨Z1954,Z6453,Z1954,Z1954⟩,⟨(R u57 Z2928 57),(R Z7306 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4270,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u11 Z1347 11),Z5305,(R u11 Z1347 11),(R u11 Z1347 11)⟩,⟨(R u121 Z2126 121),Z6830,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3209 u110 110) u122 122),Z7428,(R (R Z3209 u110 110) u122 122),(R (R Z3209 u110 110) u122 122)⟩⟩,⟨⟨(R u65 Z843 65),Z4481,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u78 Z1546 78),(R (R Z5445 u91 91) u107 107),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2441,Z6960,Z2441,Z2441⟩,⟨Z3501,Z7537,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3792,Z7699,(R u68 Z162 68)⟩,⟨Z1076,Z4729,Z1076,Z1076⟩,⟨(R u4 Z1825 4),(R Z5724 u107 107),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2753,Z7111,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z351 4),Z4172,Z7797,(R u4 Z351 4)⟩,⟨Z1195,Z5170,Z1195,Z1195⟩,⟨Z1995,Z6561,Z1995,Z1995⟩,⟨(R u57 Z3003 57),Z7343,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4305,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 Z1413 32),Z5329,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2210,Z6869,Z2210,Z2210⟩,⟨Z3258,Z7444,Z3258,Z3258⟩⟩,⟨⟨(R u114 Z897 114),Z4512,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u15 Z1567 15),(R (R Z5484 u91 91) u120 120),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u112 (R Z2506 u110 110) 112),Z6986,(R u112 (R Z2506 u110 110) 112),(R u112 (R Z2506 u110 110) 112)⟩,⟨Z3574,Z7578,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3837,(R Z7719 u110 110),(R u1 Z181 1)⟩,⟨Z1113,Z5074,Z1113,Z1113⟩,⟨(R u68 Z1862 68),(R Z5809 u107 107),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2809 53),(R Z7136 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u11 (R u1 Z398 1) 11),Z4198,Z7824,(R u11 (R u1 Z398 1) 11)⟩,⟨(R u57 Z1248 57),Z5206,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2023,Z6737,Z2023,Z2023⟩,⟨Z3084,(R Z7382 u64 64),Z3084,Z3084⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4349 u91 91),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1474,Z5365,Z1474,Z1474⟩,⟨Z2299,Z6899,Z2299,Z2299⟩,⟨Z3339,Z7462,Z3339,Z3339⟩⟩,⟨⟨(R Z942 u3 3),(R Z4592 u107 107),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u32 Z1612 32),Z5530,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2639,Z7013,Z2639,Z2639⟩,⟨Z3619,(R Z7622 u64 64),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3635,(R (R Z7629 u64 64) u110 110),(R u1 Z7 1)⟩,⟨(R Z968 u91 91),(R Z4609 u107 107),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u32 Z1623 32),Z5539,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R Z2660 u113 113),Z7020,(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨(R u65 Z207 65),Z3860,(R Z7726 u64 64),(R u65 Z207 65)⟩,⟨Z1119,Z5083,Z1119,Z1119⟩,⟨(R u53 Z1879 53),(R Z5815 u107 107),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2820 53),Z7152,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z440,Z4210,(R Z7831 u64 64),Z440⟩,⟨(R u121 Z1279 121),(R Z5217 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2028,Z6745,Z2028,Z2028⟩,⟨Z3096,Z7390,Z3096,Z3096⟩⟩,⟨⟨(R u15 Z708 15),(R Z4358 u91 91),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1484,(R Z5382 u107 107),Z1484,Z1484⟩,⟨Z2321,Z6921,Z2321,Z2321⟩,⟨Z3355,Z7471,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3691,Z7657,(R u65 Z30 65)⟩,⟨(R u68 Z1006 68),Z4641,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R Z1736 u42 42) u50 50),Z5585,(R (R Z1736 u42 42) u50 50),(R (R Z1736 u42 42) u50 50)⟩,⟨(R u114 Z2696 114),Z7062,(R u114 Z2696 114),(R u114 Z2696 114)⟩⟩,⟨⟨Z264,Z3884,(R Z7753 u64 64),Z264⟩,⟨Z1151,Z5107,Z1151,Z1151⟩,⟨Z1929,Z6061,Z1929,Z1929⟩,⟨(R Z2883 u64 64),Z7295,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u15 (R u11 Z506 11) 15),Z4250,(R Z7852 u64 64),(R u15 (R u11 Z506 11) 15)⟩,⟨Z1316,Z5265,Z1316,Z1316⟩,⟨(R u112 Z2065 112),Z6800,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3158,(R Z7410 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u15 Z729 15),Z4409,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u32 Z1513 32),Z5416,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u15 Z2414 15),Z6941,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3422,(R Z7488 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3741,(R (R Z7684 u64 64) u110 110),(R u4 Z149 4)⟩,⟨(R u53 Z1041 53),(R Z4714 u120 120),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1787 u3 3),Z5686,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u53 Z2736 53),(R Z7081 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z330,Z4125,Z7782,Z330⟩,⟨Z1178,Z5146,Z1178,Z1178⟩,⟨Z1969,(R Z6492 u64 64),Z1969,Z1969⟩,⟨(R u121 Z2940 121),Z7325,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4281,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1395 32),(R Z5313 u91 91),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z6837,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨(R Z3235 u64 64),(R Z7433 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z859 u113 113),(R Z4497 u120 120),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u32 (R u15 Z1556 15) 32),(R Z5456 u91 91),(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R u112 Z2488 112),Z6971,(R u112 Z2488 112),(R u112 Z2488 112)⟩,⟨Z3531,Z7552,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3809,(R Z7704 u64 64),(R u68 Z167 68)⟩,⟨Z1093,Z5059,Z1093,Z1093⟩,⟨(R u4 Z1834 4),(R Z5743 u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2762 53),Z7116,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4180,(R Z7807 u64 64),(R u68 Z366 68)⟩,⟨Z1209,(R Z5188 u120 120),Z1209,Z1209⟩,⟨Z2003,(R Z6712 u64 64),Z2003,Z2003⟩,⟨(R u57 Z3014 57),Z7351,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z680 78),Z4312,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R Z1442 u91 91) u96 96),Z5338,(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R Z2266 u42 42),(R Z6877 u64 64),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u112 Z3293 112),Z7450,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R u114 Z908 114),(R Z4538 u120 120),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u15 Z1573 15),(R Z5500 u91 91),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u114 Z2599 114),Z6992,(R u114 Z2599 114),(R u114 Z2599 114)⟩,⟨Z3589,(R Z7587 u64 64),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3642,Z7634,(R u1 Z15 1)⟩,⟨(R u4 Z976 4),(R Z4614 u107 107),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5554 u107 107),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R Z2665 u113 113),Z7025,(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨(R u65 Z214 65),Z3868,Z7730,(R u65 Z214 65)⟩,⟨Z1123,Z5087,Z1123,Z1123⟩,⟨(R u117 Z1903 117),Z5836,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2844 117),(R Z7157 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4222,(R Z7836 u64 64),(R (R Z465 u14 14) u42 42)⟩,⟨Z1299,(R Z5221 u91 91),Z1299,Z1299⟩,⟨Z2033,Z6776,Z2033,Z2033⟩,⟨(R Z3100 u122 122),(R Z7396 u64 64),(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨(R u15 (R u11 Z712 11) 15),(R Z4364 u91 91),(R u15 (R u11 Z712 11) 15),(R u15 (R u11 Z712 11) 15)⟩,⟨Z1496,(R Z5388 u107 107),Z1496,Z1496⟩,⟨(R Z2342 u110 110),Z6926,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3373,(R Z7475 u110 110),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3722,Z7664,(R u65 Z34 65)⟩,⟨(R u68 Z1013 68),Z4648,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u114 Z1744 114),(R Z5659 u120 120),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R Z2717 u120 120),Z7068,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R u78 Z274 78),(R Z3914 u91 91),(R Z7758 u64 64),(R u78 Z274 78)⟩,⟨Z1157,Z5114,Z1157,Z1157⟩,⟨Z1937,Z6253,Z1937,Z1937⟩,⟨(R u57 Z2916 57),Z7299,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u11 (R u4 Z548 4) 11),(R Z4256 u91 91),(R u11 (R u4 Z548 4) 11),(R u11 (R u4 Z548 4) 11)⟩,⟨Z1328,(R (R Z5281 u107 107) u120 120),Z1328,Z1328⟩,⟨Z2083,Z6816,Z2083,Z2083⟩,⟨(R Z3181 u64 64),Z7417,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u112 (R u78 Z797 78) 112),Z4416,(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨(R u78 Z1532 78),(R (R Z5422 u91 91) u107 107),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2418,(R Z6945 u64 64),Z2418,Z2418⟩,⟨Z3488,(R Z7511 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3756,Z7688,(R u4 Z153 4)⟩,⟨(R u117 Z1058 117),(R Z4720 u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1813 u107 107),Z5706,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u117 Z2741 117),(R Z7094 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4136,Z7789,(R u4 Z335 4)⟩,⟨Z1182,(R (R Z5161 u107 107) u120 120),Z1182,Z1182⟩,⟨(R Z1975 u110 110),Z6533,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2947 57),Z7334,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z595 u75 75),Z4294,(R Z595 u75 75),(R Z595 u75 75)⟩,⟨(R u32 Z1401 32),(R Z5319 u91 91),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R Z6847 u64 64),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3244,Z7437,Z3244,Z3244⟩⟩,⟨⟨(R Z888 u50 50),Z4502,(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u32 Z1560 32),(R Z5463 u91 91),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u112 Z2498 112),Z6977,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3540,(R (R Z7563 u64 64) u110 110),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3828,Z7710,(R u68 Z171 68)⟩,⟨Z1100,Z5065,Z1100,Z1100⟩,⟨(R u68 Z1848 68),Z5751,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 (R u114 Z2786 114) 117),Z7126,(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4185,(R Z7816 u64 64),(R u68 Z373 68)⟩,⟨(R Z1231 u120 120),Z5192,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2009,Z6719,Z2009,Z2009⟩,⟨(R u121 Z3036 121),Z7365,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4325 u91 91),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R Z1446 u96 96),Z5355,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u112 (R u106 Z2280 106) 112),Z6885,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨Z3317,Z7455,Z3317,Z3317⟩⟩,⟨⟨Z926,Z4545,Z926,Z926⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R Z5505 u91 91) u120 120),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨(R (R u114 (R Z2608 u113 113) 114) u122 122),Z7002,(R (R u114 (R Z2608 u113 113) 114) u122 122),(R (R u114 (R Z2608 u113 113) 114) u122 122)⟩,⟨Z3595,Z7599,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3675,Z7640,(R u65 Z21 65)⟩,⟨(R u4 Z984 4),Z4629,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1680,(R Z5558 u107 107),Z1680,Z1680⟩,⟨Z2674,(R Z7030 u64 64),Z2674,Z2674⟩⟩,⟨⟨Z228,Z3876,Z7738,Z228⟩,⟨Z1127,(R Z5094 u91 91),Z1127,Z1127⟩,⟨(R u117 Z1911 117),(R Z5865 u120 120),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2848 117),(R Z7162 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u106 Z476 106),Z4236,Z7840,(R u106 Z476 106)⟩,⟨Z1308,Z5233,Z1308,Z1308⟩,⟨Z2046,Z6782,Z2046,Z2046⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7400,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u15 (R u11 Z716 11) 15),Z4374,(R u15 (R u11 Z716 11) 15),(R u15 (R u11 Z716 11) 15)⟩,⟨Z1500,Z5394,Z1500,Z1500⟩,⟨Z2347,Z6932,Z2347,Z2347⟩,⟨Z3380,Z7480,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3729,Z7670,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1023,Z4697,Z1023,Z1023⟩,⟨(R u114 (R u106 Z1752 106) 114),(R Z5675 u107 107),(R u114 (R u106 Z1752 106) 114),(R u114 (R u106 Z1752 106) 114)⟩,⟨(R u53 Z2724 53),Z7072,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u15 Z290 15),Z3942,(R Z7762 u64 64),(R u15 Z290 15)⟩,⟨Z1163,Z5133,Z1163,Z1163⟩,⟨Z1945,Z6425,Z1945,Z1945⟩,⟨(R u57 Z2921 57),(R Z7303 u110 110),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4266,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1338 u122 122),Z5289,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6826,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R (R Z3205 u110 110) u122 122),Z7424,(R (R Z3205 u110 110) u122 122),(R (R Z3205 u110 110) u122 122)⟩⟩,⟨⟨(R u1 Z823 1),Z4472,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u78 Z1543 78),(R Z5428 u91 91),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u112 Z2429 112),Z6953,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3495,(R Z7521 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R Z158 u3 3) 4),Z3787,Z7695,(R u4 (R Z158 u3 3) 4)⟩,⟨(R u117 Z1065 117),Z4725,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1817 u107 107),(R (R Z5721 u107 107) u120 120),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u117 Z2750 117),Z7108,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4157,Z7794,(R u4 Z345 4)⟩,⟨(R u32 Z1190 32),Z5167,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z1982,Z6549,Z1982,Z1982⟩,⟨(R u57 Z3000 57),Z7340,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4300 u120 120),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u32 Z1406 32),(R Z5325 u91 91),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u11 Z2196 11),Z6866,(R u11 Z2196 11),(R u11 Z2196 11)⟩,⟨Z3255,Z7441,Z3255,Z3255⟩⟩,⟨⟨Z892,Z4508,Z892,Z892⟩,⟨Z1564,(R (R Z5478 u91 91) u107 107),Z1564,Z1564⟩,⟨(R u112 (R Z2502 u110 110) 112),(R Z6981 u64 64),(R u112 (R Z2502 u110 110) 112),(R u112 (R Z2502 u110 110) 112)⟩,⟨Z3566,Z7568,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z175,Z3832,Z7715,Z175⟩,⟨Z1107,Z5071,Z1107,Z1107⟩,⟨(R u68 Z1857 68),(R Z5794 u107 107),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2806,Z7131,Z2806,Z2806⟩⟩,⟨⟨Z384,Z4192,Z7820,Z384⟩,⟨Z1235,Z5200,Z1235,Z1235⟩,⟨Z2014,Z6733,Z2014,Z2014⟩,⟨(R Z3074 u64 64),(R Z7369 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4337 u91 91),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1471,Z5361,Z1471,Z1471⟩,⟨(R u112 Z2287 112),Z6895,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3331,Z7459,Z3331,Z3331⟩⟩,⟨⟨(R Z938 u3 3),Z4552,(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u32 Z1608 32),(R Z5523 u107 107),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2623,(R Z7008 u64 64),Z2623,Z2623⟩,⟨Z3615,(R Z7617 u64 64),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3683,Z7649,(R u65 Z26 65)⟩,⟨(R u4 Z990 4),(R Z4636 u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u65 Z1700 65),Z5565,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2690 u50 50),(R Z7035 u64 64),(R Z2690 u50 50),(R Z2690 u50 50)⟩⟩,⟨⟨(R Z254 u14 14),Z3880,(R Z7747 u64 64),(R Z254 u14 14)⟩,⟨Z1132,(R Z5101 u91 91),Z1132,Z1132⟩,⟨Z1919,(R Z5871 u120 120),Z1919,Z1919⟩,⟨Z2878,(R Z7168 u110 110),Z2878,Z2878⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z4244,(R Z7847 u64 64),(R u106 (R u78 Z485 78) 106)⟩,⟨Z1312,Z5256,Z1312,Z1312⟩,⟨(R Z2056 u48 48),Z6791,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7404,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u15 (R u11 Z722 11) 15),Z4389,(R u15 (R u11 Z722 11) 15),(R u15 (R u11 Z722 11) 15)⟩,⟨Z1505,Z5410,Z1505,Z1505⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),Z6937,(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨Z3415,(R Z7484 u110 110),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3735,(R Z7677 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1033 53),Z4704,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1771,(R Z5679 u107 107),Z1771,Z1771⟩,⟨(R u53 Z2729 53),Z7076,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z317,Z3966,(R Z7767 u64 64),Z317⟩,⟨Z1172,Z5137,Z1172,Z1172⟩,⟨Z1957,Z6469,Z1957,Z1957⟩,⟨(R u57 Z2929 57),Z7308,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4272,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u11 Z1349 11),(R Z5308 u120 120),(R u11 Z1349 11),(R u11 Z1349 11)⟩,⟨(R u121 Z2128 121),Z6831,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3211,Z7429,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z845 65),Z4482,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1548 u96 96),(R (R Z5450 u91 91) u120 120),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R (R Z2453 u79 79) u107 107),Z6962,(R (R Z2453 u79 79) u107 107),(R (R Z2453 u79 79) u107 107)⟩,⟨Z3505,(R Z7538 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3799,Z7700,(R u68 Z163 68)⟩,⟨Z1084,Z4730,Z1084,Z1084⟩,⟨(R u4 Z1827 4),(R Z5728 u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2755 53),Z7112,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4173 u120 120),Z7800,(R u4 Z352 4)⟩,⟨(R u32 Z1197 32),Z5171,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1998,(R Z6568 u64 64),Z1998,Z1998⟩,⟨(R u57 Z3010 57),Z7344,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z634 78),Z4306,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1418,(R Z5331 u107 107),Z1418,Z1418⟩,⟨Z2242,Z6871,Z2242,Z2242⟩,⟨Z3259,Z7445,Z3259,Z3259⟩⟩,⟨⟨(R u114 Z899 114),(R Z4520 u107 107),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1568,(R Z5485 u91 91),Z1568,Z1568⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6988 u110 110),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3575,Z7579,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z182 1),Z3841,Z7720,(R u1 Z182 1)⟩,⟨Z1114,Z5076,Z1114,Z1114⟩,⟨(R u68 Z1863 68),(R (R Z5811 u107 107) u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2810 53),Z7142,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z418 65),Z4200,Z7825,(R u65 Z418 65)⟩,⟨(R u57 Z1253 57),(R Z5208 u91 91),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2024,Z6740,Z2024,Z2024⟩,⟨Z3085,Z7383,Z3085,Z3085⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4352 u91 91),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1475,(R Z5369 u120 120),Z1475,Z1475⟩,⟨Z2316,(R Z6900 u64 64),Z2316,Z2316⟩,⟨Z3341,Z7466,Z3341,Z3341⟩⟩,⟨⟨Z956,(R Z4604 u107 107),Z956,Z956⟩,⟨(R u32 Z1614 32),Z5531,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2645,(R Z7015 u64 64),Z2645,Z2645⟩,⟨Z3620,Z7625,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3637,(R Z7631 u64 64),(R u1 Z12 1)⟩,⟨(R Z969 u91 91),(R Z4610 u107 107),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R u32 Z1628 32) u64 64),Z5540,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R Z2661 u113 113),(R Z7021 u64 64),(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨(R u65 Z208 65),Z3861,(R Z7727 u110 110),(R u65 Z208 65)⟩,⟨Z1120,(R Z5084 u120 120),Z1120,Z1120⟩,⟨(R u53 Z1885 53),(R Z5816 u107 107),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2821 53),Z7153,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z461 u14 14),Z4212,(R Z7832 u64 64),(R Z461 u14 14)⟩,⟨(R u121 Z1280 121),(R (R Z5218 u91 91) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2029,Z6746,Z2029,Z2029⟩,⟨Z3097,(R Z7391 u64 64),Z3097,Z3097⟩⟩,⟨⟨(R u15 Z709 15),(R Z4360 u91 91),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1485,(R Z5385 u107 107),Z1485,Z1485⟩,⟨Z2332,Z6923,Z2332,Z2332⟩,⟨Z3357,Z7472,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3692,Z7658,(R u65 Z31 65)⟩,⟨(R u68 Z1008 68),Z4642,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R Z1738 u42 42) u50 50),Z5586,(R (R Z1738 u42 42) u50 50),(R (R Z1738 u42 42) u50 50)⟩,⟨Z2700,Z7065,Z2700,Z2700⟩⟩,⟨⟨(R u78 Z268 78),Z3885,Z7754,(R u78 Z268 78)⟩,⟨Z1153,(R Z5111 u120 120),Z1153,Z1153⟩,⟨Z1931,Z6077,Z1931,Z1931⟩,⟨(R Z2884 u64 64),Z7296,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u15 (R u11 Z512 11) 15),Z4252,(R u15 (R u11 Z512 11) 15),(R u15 (R u11 Z512 11) 15)⟩,⟨Z1319,Z5266,Z1319,Z1319⟩,⟨(R u112 Z2067 112),Z6804,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3175,Z7411,Z3175,Z3175⟩⟩,⟨⟨Z758,Z4412,Z758,Z758⟩,⟨(R u32 Z1515 32),Z5417,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2415,(R Z6942 u110 110),Z2415,Z2415⟩,⟨Z3424,Z7499,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3743,Z7685,(R u4 Z150 4)⟩,⟨(R u53 Z1043 53),(R Z4716 u120 120),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z1789 u3 3),(R Z5703 u120 120),(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨(R u117 Z2737 117),Z7083,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z332 u79 79),Z4128,Z7784,(R Z332 u79 79)⟩,⟨Z1179,Z5147,Z1179,Z1179⟩,⟨(R Z1971 u110 110),Z6493,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2941 121),Z7330,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4282,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1398,(R Z5315 u91 91),Z1398,Z1398⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z6838 u64 64),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3237,Z7434,Z3237,Z3237⟩⟩,⟨⟨Z864,(R Z4498 u120 120),Z864,Z864⟩,⟨(R u32 Z1557 32),(R (R Z5460 u91 91) u120 120),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u112 Z2489 112),Z6973,(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3534,Z7554,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3823,Z7706,(R u68 Z168 68)⟩,⟨Z1097,Z5061,Z1097,Z1097⟩,⟨(R u4 Z1836 4),(R Z5748 u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2763 53),(R Z7117 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4181,Z7810,(R u68 Z367 68)⟩,⟨Z1211,(R Z5189 u120 120),Z1211,Z1211⟩,⟨Z2004,Z6713,Z2004,Z2004⟩,⟨(R u57 Z3015 57),(R Z7352 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4316 u91 91),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R Z1443 u91 91) u96 96),Z5339,(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨(R Z2267 u48 48),(R (R Z6880 u64 64) u110 110),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u112 Z3296 112),Z7451,(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩,⟨⟨Z911,(R Z4540 u120 120),Z911,Z911⟩,⟨Z1594,(R Z5501 u91 91),Z1594,Z1594⟩,⟨(R u114 Z2602 114),Z6998,(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3591,Z7595,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3651,Z7635,(R u1 Z17 1)⟩,⟨(R u4 Z978 4),(R Z4616 u107 107),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R (R u32 Z1632 32) u64 64),(R (R Z5555 u107 107) u120 120),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2666,(R Z7026 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z218 65),Z3873,(R Z7731 u64 64),(R u65 Z218 65)⟩,⟨Z1124,(R Z5088 u91 91),Z1124,Z1124⟩,⟨(R u117 Z1905 117),Z5837,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2845 117),Z7158,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4224,(R Z7837 u110 110),(R (R Z466 u14 14) u42 42)⟩,⟨Z1300,Z5224,Z1300,Z1300⟩,⟨Z2034,(R Z6778 u64 64),Z2034,Z2034⟩,⟨(R Z3101 u122 122),(R Z7397 u64 64),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4365 u91 91),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1497,(R Z5389 u107 107),Z1497,Z1497⟩,⟨(R Z2344 u110 110),Z6929,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3375,Z7476,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3725,Z7665,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1015 68),(R Z4693 u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u114 (R u106 Z1746 106) 114),Z5660,(R u114 (R u106 Z1746 106) 114),(R u114 (R u106 Z1746 106) 114)⟩,⟨(R u53 Z2721 53),Z7069,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z277,Z3918,(R Z7759 u110 110),Z277⟩,⟨Z1158,Z5127,Z1158,Z1158⟩,⟨Z1939,Z6309,Z1939,Z1939⟩,⟨(R u57 Z2917 57),Z7300,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u11 (R u4 Z551 4) 11),Z4257,(R u11 (R u4 Z551 4) 11),(R u11 (R u4 Z551 4) 11)⟩,⟨Z1331,(R Z5282 u107 107),Z1331,Z1331⟩,⟨(R u57 Z2095 57),Z6818,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3182 u64 64),Z7421,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),Z4417,(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨Z1533,(R Z5423 u91 91),Z1533,Z1533⟩,⟨(R u15 Z2419 15),Z6947,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3489,Z7513,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3763,Z7691,(R u4 Z154 4)⟩,⟨(R u117 Z1059 117),Z4721,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1814,Z5707,Z1814,Z1814⟩,⟨(R u117 Z2744 117),Z7105,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4141,(R Z7790 u64 64),(R u4 Z339 4)⟩,⟨(R u32 Z1184 32),(R Z5162 u107 107),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z1976 u110 110),Z6537,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z2950 57),Z7337,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z599,Z4296,Z599,Z599⟩,⟨Z1403,(R Z5322 u91 91),Z1403,Z1403⟩,⟨Z2191,Z6854,Z2191,Z2191⟩,⟨Z3245,Z7438,Z3245,Z3245⟩⟩,⟨⟨(R Z889 u50 50),Z4504,(R Z889 u50 50),(R Z889 u50 50)⟩,⟨(R u32 (R u15 Z1561 15) 32),(R (R Z5473 u91 91) u107 107),(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨(R u112 Z2499 112),(R Z6978 u110 110),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3543,(R Z7565 u64 64),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3829,(R Z7711 u64 64),(R u68 Z172 68)⟩,⟨Z1101,Z5068,Z1101,Z1101⟩,⟨(R u68 Z1851 68),Z5752,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2787 117),(R Z7127 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4186,(R Z7817 u64 64),(R u68 Z377 68)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5193 u91 91),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2010,Z6725,Z2010,Z2010⟩,⟨Z3052,(R Z7366 u110 110),Z3052,Z3052⟩⟩,⟨⟨(R u78 Z689 78),(R Z4328 u91 91),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1447,Z5358,Z1447,Z1447⟩,⟨(R u112 (R u106 Z2281 106) 112),Z6886,(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨Z3319,Z7456,Z3319,Z3319⟩⟩,⟨⟨Z930,Z4546,Z930,Z930⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5506 u91 91),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),Z7003,(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,⟨Z3596,Z7603,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3677,Z7641,(R u65 Z22 65)⟩,⟨(R u4 Z986 4),Z4632,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u65 Z1689 65),(R Z5562 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2675,(R Z7031 u110 110),Z2675,Z2675⟩⟩,⟨⟨(R Z249 u14 14),Z3877,Z7739,(R Z249 u14 14)⟩,⟨Z1128,(R (R Z5098 u91 91) u120 120),Z1128,Z1128⟩,⟨(R u117 Z1913 117),Z5866,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R Z2857 u120 120),Z7164,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4238 u120 120),(R Z7841 u64 64),(R u78 Z478 78)⟩,⟨Z1309,Z5234,Z1309,Z1309⟩,⟨(R Z2051 u48 48),Z6787,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7401,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u15 (R u11 Z717 11) 15),Z4380,(R u15 (R u11 Z717 11) 15),(R u15 (R u11 Z717 11) 15)⟩,⟨(R u32 Z1501 32),Z5395,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2356,Z6934,Z2356,Z2356⟩,⟨Z3382,Z7481,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3730,(R Z7672 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1027 53),Z4700,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u114 (R u106 Z1755 106) 114),(R (R Z5676 u107 107) u120 120),(R u114 (R u106 Z1755 106) 114),(R u114 (R u106 Z1755 106) 114)⟩,⟨(R u53 Z2725 53),Z7073,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u15 Z296 15),Z3954,(R Z7763 u110 110),(R u15 Z296 15)⟩,⟨Z1164,(R Z5134 u120 120),Z1164,Z1164⟩,⟨Z1947,(R Z6448 u64 64),Z1947,Z1947⟩,⟨(R u57 Z2922 57),Z7304,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4268,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1339 u122 122),Z5290,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6827,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z3206 u122 122),Z7425,(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R u1 Z825 1),(R Z4477 u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1544,(R Z5429 u91 91),Z1544,Z1544⟩,⟨(R u112 Z2430 112),Z6957,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3498,(R Z7530 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3789,(R Z7696 u64 64),(R u68 Z160 68)⟩,⟨(R u117 Z1067 117),Z4726,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1818,(R Z5722 u107 107),Z1818,Z1818⟩,⟨(R u117 Z2751 117),Z7109,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4160,(R Z7795 u64 64),(R u4 Z346 4)⟩,⟨(R u32 Z1191 32),(R Z5168 u120 120),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z1984,(R Z6553 u110 110),Z1984,Z1984⟩,⟨(R u57 Z3001 57),Z7341,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4301,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 Z1407 32),(R Z5326 u91 91),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u11 Z2198 11),Z6867,(R u11 Z2198 11),(R u11 Z2198 11)⟩,⟨Z3256,Z7442,Z3256,Z3256⟩⟩,⟨⟨(R u114 Z894 114),Z4509,(R u114 Z894 114),(R u114 Z894 114)⟩,⟨(R u15 Z1565 15),(R (R Z5479 u91 91) u107 107),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u112 (R Z2503 u110 110) 112),Z6983,(R u112 (R Z2503 u110 110) 112),(R u112 (R Z2503 u110 110) 112)⟩,⟨Z3568,Z7576,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3833,(R Z7717 u64 64),(R u1 Z176 1)⟩,⟨Z1108,Z5072,Z1108,Z1108⟩,⟨(R u68 Z1859 68),(R Z5795 u107 107),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2807 53),Z7132,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u11 (R u1 Z389 1) 11),(R Z4194 u91 91),Z7821,(R u11 (R u1 Z389 1) 11)⟩,⟨(R u57 Z1239 57),(R Z5204 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2018,Z6734,Z2018,Z2018⟩,⟨(R Z3075 u64 64),Z7374,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z4338 u91 91),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1472,Z5362,Z1472,Z1472⟩,⟨Z2295,Z6896,Z2295,Z2295⟩,⟨Z3333,(R Z7460 u64 64),Z3333,Z3333⟩⟩,⟨⟨(R Z940 u3 3),(R Z4589 u107 107),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u32 Z1609 32),(R Z5528 u120 120),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2634,Z7009,Z2634,Z2634⟩,⟨Z3616,Z7620,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3684,(R Z7651 u64 64),(R u65 Z27 65)⟩,⟨(R u68 Z999 68),Z4637,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1706 u113 113),(R Z5582 u120 120),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R Z2692 u50 50),(R Z7036 u64 64),(R Z2692 u50 50),(R Z2692 u50 50)⟩⟩,⟨⟨(R u78 Z256 78),Z3881,Z7749,(R u78 Z256 78)⟩,⟨Z1134,Z5103,Z1134,Z1134⟩,⟨Z1924,Z5872,Z1924,Z1924⟩,⟨(R Z2880 u64 64),(R (R Z7169 u64 64) u110 110),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u15 (R u11 Z499 11) 15),Z4245,(R Z7848 u64 64),(R u15 (R u11 Z499 11) 15)⟩,⟨Z1313,(R Z5259 u107 107),Z1313,Z1313⟩,⟨(R u112 Z2058 112),(R Z6792 u64 64),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7405,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u15 (R u11 Z723 11) 15),(R Z4405 u120 120),(R u15 (R u11 Z723 11) 15),(R u15 (R u11 Z723 11) 15)⟩,⟨Z1507,(R Z5413 u120 120),Z1507,Z1507⟩,⟨Z2401,Z6938,Z2401,Z2401⟩,⟨Z3417,(R (R Z7485 u64 64) u110 110),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3737,Z7679,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1036 53),Z4705,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1773,(R Z5683 u120 120),Z1773,Z1773⟩,⟨(R u53 Z2731 53),Z7077,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z323,Z3970,(R Z7768 u64 64),Z323⟩,⟨Z1175,(R Z5139 u107 107),Z1175,Z1175⟩,⟨Z1962,Z6471,Z1962,Z1962⟩,⟨(R u121 Z2935 121),Z7313,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4277 u107 107),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u11 Z1358 11),(R Z5309 u120 120),(R u11 Z1358 11),(R u11 Z1358 11)⟩,⟨(R u106 Z2164 106),Z6833,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z3232 u64 64),(R Z7430 u110 110),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z849 65),Z4484,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1553,(R Z5452 u91 91),Z1553,Z1553⟩,⟨(R u112 Z2485 112),Z6965,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3506,Z7540,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3801,(R Z7701 u110 110),(R u68 Z164 68)⟩,⟨Z1087,Z4732,Z1087,Z1087⟩,⟨(R u4 Z1828 4),Z5729,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2756 53),Z7113,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4174 u120 120),Z7803,(R u4 Z353 4)⟩,⟨Z1198,(R Z5183 u120 120),Z1198,Z1198⟩,⟨Z2000,Z6661,Z2000,Z2000⟩,⟨(R u57 Z3011 57),Z7347,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4308,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1435,Z5332,Z1435,Z1435⟩,⟨Z2250,Z6872,Z2250,Z2250⟩,⟨Z3260,Z7446,Z3260,Z3260⟩⟩,⟨⟨Z901,Z4524,Z901,Z901⟩,⟨(R u15 Z1569 15),(R Z5486 u91 91),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6989,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3577,Z7581,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3854,Z7721,(R u1 Z186 1)⟩,⟨Z1116,Z5077,Z1116,Z1116⟩,⟨(R u68 Z1864 68),(R (R Z5812 u107 107) u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2817 53),Z7143,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z430 65),Z4206,(R Z7826 u64 64),(R u65 Z430 65)⟩,⟨(R u121 Z1268 121),(R Z5211 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2025,Z6741,Z2025,Z2025⟩,⟨Z3087,Z7385,Z3087,Z3087⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R Z4353 u91 91) u120 120),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1476,Z5370,Z1476,Z1476⟩,⟨Z2318,Z6917,Z2318,Z2318⟩,⟨Z3351,(R Z7467 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R Z964 u91 91),(R (R Z4605 u107 107) u120 120),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u32 Z1617 32),(R Z5533 u107 107),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2646,Z7016,Z2646,Z2646⟩,⟨Z3629,(R Z7626 u64 64),Z3629,Z3629⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37169 ok37169)
