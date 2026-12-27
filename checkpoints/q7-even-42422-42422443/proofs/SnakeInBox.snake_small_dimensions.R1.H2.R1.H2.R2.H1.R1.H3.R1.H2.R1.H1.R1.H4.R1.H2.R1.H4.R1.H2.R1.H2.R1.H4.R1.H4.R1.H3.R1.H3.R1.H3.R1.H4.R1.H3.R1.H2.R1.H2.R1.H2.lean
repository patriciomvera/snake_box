import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s39366 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244321) (lf 846767996055027750) (lf 90117)) (node (lf 29140078338083) (lf 139646903238700) (lf 7305757411287486660628) (lf 29140078338083)) (node (lf 98531217785703672605851654) (lf 1117012562409111580) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859779) (lf 7600977392753112088630) (lf 1859779) (lf 1859779))) (node (node (lf 1384581) (lf 3375437) (lf 5682236762817187397644) (lf 1384581)) (node (lf 1433647) (lf 1035927978913873974) (lf 6936696432321592819738) (lf 1433647)) (node (lf 14832738445) (lf 1117004865827602462) (lf 14832738445) (lf 14832738445)) (node (lf 2056429) (lf 7896134317226884448332) (lf 2056429) (lf 2056429))) (node (node (lf 1319057) (lf 3416479) (lf 7969741114352389636108) (lf 1319057)) (node (lf 846777897163571364) (lf 1117010364392734806) (lf 8117540257918819696672) (lf 846777897163571364)) (node (lf 52232775721031) (lf 1144016568389681196) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023635) (lf 9298276032309361573990) (lf 2023635) (lf 2023635))) (node (node (lf 85232590957989897410068490) (lf 139646432673799) (lf 6493992582353198022670) (lf 85232590957989897410068490)) (node (lf 12550758555) (lf 126450682658844) (lf 12550758555) (lf 12550758555)) (node (lf 1810525) (lf 9150566940944269787182) (lf 1810525) (lf 1810525)) (node (lf 114852565098911132447113276) (lf 1130494776001740822) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1204359) (lf 3440941) (lf 1022438073504071728) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 1026916381612605486) (lf 7305604289999667413014) (lf 88859811084653856798556166)) (node (lf 7047028807) (lf 112155286667294) (lf 7047028807) (lf 7047028807)) (node (lf 57731273252903) (lf 8412697182392592056374) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 13624254603) (lf 3227993) (lf 6789068428839538032652) (lf 13624254603)) (node (lf 11745452175) (lf 981886982274367546) (lf 8117396139432208695322) (lf 11745452175)) (node (lf 13893197967) (lf 1135026961187029022) (lf 13893197967) (lf 13893197967)) (node (lf 7315693613) (lf 9371972922318135263308) (lf 7315693613) (lf 7315693613))) (node (node (lf 1220629) (lf 9060057093) (lf 8117459182130410602508) (lf 1220629)) (node (lf 16577405111) (lf 1035953267547095140) (lf 8117414159328276348964) (lf 16577405111)) (node (lf 119311441649815) (lf 1135024762163740716) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523817079) (lf 1022413881831981068) (lf 8523817079) (lf 8523817079))) (node (node (lf 33537051025421) (lf 119855827861534) (lf 8560181040999756775438) (lf 33537051025421)) (node (lf 139100906021045) (lf 819754091852234780) (lf 139100906021045) (lf 139100906021045)) (node (lf 1826911) (lf 9150404814656219037748) (lf 1826911) (lf 1826911)) (node (lf 3162371) (lf 1022408385213284378) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1220741) (lf 3424565) (lf 1022425979681292348) (lf 1220741)) (node (lf 7046766629) (lf 837768495797583924) (lf 6936714444521079078934) (lf 7046766629)) (node (lf 6107537483) (lf 1135002771930857502) (lf 6107537483) (lf 6107537483)) (node (lf 66527500755045) (lf 8412634134196832010298) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 79174300680324) (lf 3424613) (lf 7969669056758351577100) (lf 79174300680324)) (node (lf 3691421747) (lf 963882479503720524) (lf 6936714450018637217824) (lf 3691421747)) (node (lf 1695945) (lf 981880382318559276) (lf 1695945) (lf 1695945)) (node (lf 7449731119) (lf 9150611994532729618510) (lf 7449731119) (lf 7449731119))) (node (node (lf 819738705199775878) (lf 98959536390151) (lf 5903633721598635327502) (lf 819738705199775878)) (node (lf 11511025036863824265240) (lf 1144040758115811430) (lf 7969840213335401267248) (lf 11511025036863824265240)) (node (lf 5973401673) (lf 9150395804158429397038) (lf 5973401673) (lf 5973401673)) (node (lf 17114783927) (lf 1130488178395004942) (lf 17114783927) (lf 17114783927))) (node (node (lf 85837127663781805736230924) (lf 98964972404780) (lf 6493947549655459119124) (lf 85837127663781805736230924)) (node (lf 1515697) (lf 1026920777309929500) (lf 1515697) (lf 1515697)) (node (lf 69825364451359) (lf 9150503893848021368884) (lf 69825364451359) (lf 69825364451359)) (node (lf 3195149) (lf 1130494776672829472) (lf 3195149) (lf 3195149)))) (node (node (node (lf 335877) (lf 3473723) (lf 1044959921273897028) (lf 335877)) (node (lf 3959791659) (lf 1135006070465789957) (lf 7231970436092025864214) (lf 3959791659)) (node (lf 51132458639373) (lf 1116992771199516702) (lf 51132458639373) (lf 51132458639373)) (node (lf 136904835899593) (lf 9371909862027747311674) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 927837190347636870) (lf 3391851) (lf 6125039685380314759180) (lf 927837190347636870)) (node (lf 31339638464533) (lf 1144026464598868044) (lf 8117396142730743578656) (lf 31339638464533)) (node (lf 14832836819) (lf 837769590141796396) (lf 14832836819) (lf 14832836819)) (node (lf 1908913) (lf 9372062999808240975958) (lf 1908913) (lf 1908913))) (node (node (lf 10268893333) (lf 119855693643804) (lf 6936669404126758780942) (lf 10268893333)) (node (lf 136901614280857) (lf 117653515780124) (lf 8560289150480558047288) (lf 136901614280857)) (node (lf 104576584825608357357895706) (lf 9150422825756193669166) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905708339384) (lf 1130525561790906382) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 18144022470681) (lf 119855693643820) (lf 8191075026037589147668) (lf 18144022470681)) (node (lf 1613893) (lf 1035940071326973980) (lf 1613893) (lf 1613893)) (node (lf 778333) (lf 9371972909123995729972) (lf 778333) (lf 778333)) (node (lf 3211543) (lf 1022413883442593828) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 155659) (lf 3195173) (lf 1022425978204897318) (lf 155659)) (node (lf 88255274378863047984037892) (lf 819750798618968110) (lf 7305793440084505690132) (lf 88255274378863047984037892)) (node (lf 127007486189767) (lf 1117018059967332380) (lf 127007486189767) (lf 127007486189767)) (node (lf 107598678076773038304280644) (lf 9298077847537477845046) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1646737) (lf 3490125) (lf 6493893502061884063756) (lf 1646737)) (node (lf 11142049619144025096206) (lf 1135007170581987382) (lf 8117288053041151606810) (lf 11142049619144025096206)) (node (lf 130305886822541) (lf 981897974504865822) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056431) (lf 8412679180088710447180) (lf 2056431) (lf 2056431))) (node (node (lf 1812111379) (lf 3539325) (lf 7969786150348663422988) (lf 1812111379)) (node (lf 846777897163456660) (lf 1144031962157006934) (lf 8560289137286418513952) (lf 846777897163456660)) (node (lf 52232641372183) (lf 1026932871938015276) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056371) (lf 138001326563388) (lf 2056371) (lf 2056371))) (node (node (lf 119857170497674) (lf 9060057118) (lf 8191102044336818536462) (lf 119857170497674)) (node (lf 33539064504349) (lf 810743593928343580) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725718605901) (lf 9150620984139798331438) (lf 68725718605901) (lf 68725718605901)) (node (lf 139104999932092) (lf 1022420479572934678) (lf 139104999932092) (lf 139104999932092)))) (node (node (node (lf 1335435) (lf 3408175) (lf 1044959919931719728) (lf 1335435)) (node (lf 6715398561535624495238) (lf 1116988374025961518) (lf 6051252714582900473878) (lf 6715398561535624495238)) (node (lf 13490512069) (lf 136347495268382) (lf 13490512069) (lf 13490512069)) (node (lf 108203214782563297027211302) (lf 9150611981338590085174) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 11476885643) (lf 3359067) (lf 7969660049559096819724) (lf 11476885643)) (node (lf 8781442908838841073806) (lf 1026922978682372154) (lf 8191201130125690634266) (lf 8781442908838841073806)) (node (lf 16040845519) (lf 1135032458745249822) (lf 16040845519) (lf 16040845519)) (node (lf 1941733) (lf 9372062994310682837068) (lf 1941733) (lf 1941733))) (node (node (lf 10182836931263069331460) (lf 126452897726469) (lf 8560262104693537964044) (lf 10182836931263069331460)) (node (lf 12282388647) (lf 1135032458745249797) (lf 6789194543922755797030) (lf 12282388647)) (node (lf 118211661586583) (lf 1135026961187029036) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523800679) (lf 1022420478901846028) (lf 8523800679) (lf 8523800679))) (node (node (lf 33537319477269) (lf 126452897726494) (lf 8560289127390813863950) (lf 33537319477269)) (node (lf 1532079) (lf 963869282075574300) (lf 1532079) (lf 1532079)) (node (lf 6376087583) (lf 7600896326860307644468) (lf 6376087583) (lf 6376087583)) (node (lf 3416479) (lf 1022420479841370138) (lf 3416479) (lf 3416479)))) (node (node (node (lf 122887) (lf 3473719) (lf 1130522266342981692) (lf 122887)) (node (lf 11342766245) (lf 927840488210939956) (lf 7305658333195195957270) (lf 11342766245)) (node (lf 14698520779) (lf 963869282075574302) (lf 14698520779) (lf 14698520779)) (node (lf 108807751456828358694338600) (lf 9371864826031473524794) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1171471) (lf 3359079) (lf 5903651734897633214476) (lf 1171471)) (node (lf 12550840499) (lf 1026932874152804428) (lf 6494001599448057430048) (lf 12550840499)) (node (lf 113263389507728) (lf 1135002771930857516) (lf 113263389507728) (lf 113263389507728)) (node (lf 1958063) (lf 9298194954321929224270) (lf 1958063) (lf 1958063))) (node (node (lf 963870385950048390) (lf 100064618266652) (lf 6936651389728249266190) (lf 963870385950048390)) (node (lf 12416639157) (lf 1144050653720461432) (lf 8560172052492199690288) (lf 12416639157)) (node (lf 14564384969) (lf 7527091332868290822190) (lf 14564384969) (lf 14564384969)) (node (lf 9372063017957162926262) (lf 1022408384407977998) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 18144022421519) (lf 100064618266668) (lf 7969687075554907602964) (lf 18144022421519)) (node (lf 12685090977) (lf 1144014369366392860) (lf 12685090977) (lf 12685090977)) (node (lf 69825364353055) (lf 9150512901047276126260) (lf 69825364353055) (lf 69825364353055)) (node (lf 3162383) (lf 1022420480244023328) (lf 3162383) (lf 3162383)))) (node (node (node (lf 598033) (lf 3350935) (lf 1130525565549002822) (lf 598033)) (node (lf 11745452171) (lf 1144013270325116980) (lf 8191201127926667378710) (lf 11745452171)) (node (lf 100344827939107644646129676) (lf 927843783054671902) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9150634525732254580904) (lf 9298140900131284402234) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 3288473615) (lf 3285391) (lf 7305631306099873546252) (lf 3288473615)) (node (lf 93091568025198314593337364) (lf 1035941170838618117) (lf 7305757417884556427296) (lf 93091568025198314593337364)) (node (lf 14832787605) (lf 1026920777309929516) (lf 14832787605) (lf 14832787605)) (node (lf 958547) (lf 9298185953719744233562) (lf 958547) (lf 958547))) (node (node (lf 10805780629) (lf 125351036682247) (lf 8191048001141289992206) (lf 10805780629)) (node (lf 1531963) (lf 136347495153692) (lf 8191327249606954909756) (lf 1531963)) (node (lf 122610379350219) (lf 7896125293534955274286) (lf 122610379350219) (lf 122610379350219)) (node (lf 2056315) (lf 1022407285298987028) (lf 2056315) (lf 2056315))) (node (node (lf 10625473221738958618640) (lf 125353251864620) (lf 6936714443421567451156) (lf 10625473221738958618640)) (node (lf 11953940559313576148996) (lf 963883575726948380) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 778273) (lf 9298276004821570879540) (lf 778273) (lf 778273)) (node (lf 3326231) (lf 1130506871569350692) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 548883) (lf 3326245) (lf 1130525563401519142) (lf 548883)) (node (lf 1026913085091496068) (lf 837765197262700590) (lf 8191345242015231868948) (lf 1026913085091496068)) (node (lf 7896134315035445444742) (lf 1135033558256893980) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 130307766132933) (lf 9298086854736732602422) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 7379454317793767374980) (lf 3457359) (lf 8117206980551277395980) (lf 7379454317793767374980)) (node (lf 11142328842320922066958) (lf 918836583665713157) (lf 8117306067439661121562) (lf 11142328842320922066958)) (node (lf 43435743043599) (lf 1144027563506122782) (lf 43435743043599) (lf 43435743043599)) (node (lf 1859755) (lf 9371909871923351961676) (lf 1859755) (lf 1859755))) (node (node (lf 12013707411) (lf 3441023) (lf 7969822179145682452492) (lf 12013707411)) (node (lf 11437512781245968695334) (lf 1035947770123173978) (lf 8560036937906308562980) (lf 11437512781245968695334)) (node (lf 103367511432038389123694614) (lf 1144026463994478636) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1126035161941164210) (lf 1022399588180606988) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 981886983751221386) (lf 100064618266654) (lf 6936804512115580141582) (lf 981886983751221386)) (node (lf 68723570860061) (lf 927837185984806940) (lf 68723570860061) (lf 68723570860061)) (node (lf 6241755165) (lf 9372062977818008420398) (lf 6241755165) (lf 6241755165)) (node (lf 17114783967) (lf 1022435872735952918) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 1597603) (lf 3522863) (lf 1022435875017654328) (lf 1597603)) (node (lf 8486322024707295297670) (lf 1135002771930857479) (lf 6936696430122569564182) (lf 8486322024707295297670)) (node (lf 1646789) (lf 837765192095219742) (lf 1646789) (lf 1646789)) (node (lf 128108608413863) (lf 9298194941127789690934) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 42334217674763) (lf 3490139) (lf 5682272791614206427148) (lf 42334217674763)) (node (lf 1369121227842879528) (lf 1116994971229945914) (lf 8191327230915257237530) (lf 1369121227842879528)) (node (lf 113813078204559) (lf 1135043453861691422) (lf 113813078204559) (lf 113813078204559)) (node (lf 15906676941) (lf 9150548944137946316878) (lf 15906676941) (lf 15906676941))) (node (node (lf 1237015) (lf 9059942428) (lf 5682263785514463297550) (lf 1237015)) (node (lf 16577388711) (lf 1144039658604183652) (lf 7231970444888118886438) (lf 16577388711)) (node (lf 135804116066455) (lf 1117019159478976556) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986798647) (lf 1022435872064864268) (lf 7986798647) (lf 7986798647))) (node (node (lf 51131384602653) (lf 138546786844679) (lf 6936651393026784149524) (lf 51131384602653)) (node (lf 2089135) (lf 1116991671687872540) (lf 2089135) (lf 2089135)) (node (lf 8523604047) (lf 9150422829054728552500) (lf 8523604047) (lf 8523604047)) (node (lf 3383707) (lf 1022435873004388378) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1171591) (lf 3211577) (lf 999902478013808700) (lf 1171591)) (node (lf 11879653541) (lf 981883680853491717) (lf 6936768487716607623190) (lf 11879653541)) (node (lf 13893197963) (lf 1135006070465789982) (lf 13893197963) (lf 13893197963)) (node (lf 136904835916005) (lf 9150512904345811009594) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 81604190059559036492267526) (lf 3506535) (lf 6789095450437302304780) (lf 81604190059559036492267526)) (node (lf 12282388643) (lf 1035940073541779532) (lf 6789194540624220913696) (lf 12282388643)) (node (lf 1794259) (lf 918833285130780716) (lf 1794259) (lf 1794259)) (node (lf 17114718415) (lf 8412697199984778100822) (lf 17114718415) (lf 17114718415))) (node (node (lf 3825410071) (lf 112155286536197) (lf 8117243010447808053262) (lf 3825410071)) (node (lf 12416639129) (lf 1144052852877934716) (lf 7305757431078695960632) (lf 12416639129)) (node (lf 16711885001) (lf 9150404811357684154414) (lf 16711885001) (lf 16711885001)) (node (lf 8121032793) (lf 846754801915494414) (lf 8121032793) (lf 8121032793))) (node (node (lf 52228882915351) (lf 112155286667269) (lf 6051252713483388846100) (lf 52228882915351)) (node (lf 1597507) (lf 981886979388424220) (lf 1597507) (lf 1597507)) (node (lf 140202699579599) (lf 9371909858729212428340) (lf 140202699579599) (lf 140202699579599)) (node (lf 3293455) (lf 1022435873407041568) (lf 3293455) (lf 3293455)))) (node (node (node (lf 79791760605869320014184452) (lf 3293509) (lf 1022439175700070488) (lf 79791760605869320014184452)) (node (lf 33538393350181) (lf 837769595309211702) (lf 8117540252421261557782) (lf 33538393350181)) (node (lf 13758980237) (lf 1035930175722176542) (lf 13758980237) (lf 13758980237)) (node (lf 909387) (lf 9298185936127558189114) (lf 909387) (lf 909387))) (node (node (lf 9731956877) (lf 3424627) (lf 8560009903114404757516) (lf 9731956877)) (node (lf 101716973740197) (lf 1135020364721520718) (lf 8560136014899087638560) (lf 101716973740197)) (node (lf 14564237461) (lf 918836583665713196) (lf 14564237461) (lf 14564237461)) (node (lf 974899) (lf 9298276025712291807322) (lf 974899) (lf 974899))) (node (node (lf 14563942553) (lf 126452897726492) (lf 6936696425724523053070) (lf 14563942553)) (node (lf 94905178115550791936065562) (lf 98959536521244) (lf 8191327255104513048646) (lf 94905178115550791936065562)) (node (lf 121510733373595) (lf 9298077843139431333934) (lf 121510733373595) (lf 121510733373595)) (node (lf 1007675) (lf 1022420479438716948) (lf 1007675) (lf 1007675))) (node (node (lf 11208532131) (lf 126450682658823) (lf 6789194534027151147028) (lf 11208532131)) (node (lf 13758963909) (lf 981902372551442460) (lf 13758963909) (lf 13758963909)) (node (lf 729121) (lf 7600896327959819272246) (lf 729121) (lf 729121)) (node (lf 3473693) (lf 1130522264732368932) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204357) (lf 3260711) (lf 1022420481317765168) (lf 1204357)) (node (lf 1368103) (lf 963865986829303854) (lf 6493947550754970746902) (lf 1368103)) (node (lf 8486466157489704943750) (lf 1144052852273938460) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1062977070778040484) (lf 8486466144289054965814) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 1812062219) (lf 3424599) (lf 5903624713299868942348) (lf 1812062219)) (node (lf 97318524477583) (lf 963872580610506757) (lf 8117360110635189665818) (lf 97318524477583)) (node (lf 12322920488879339913230) (lf 1144031961552699422) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 9224444023323630321834) (lf 9298140910026889052236) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14161207443) (lf 3244417) (lf 7969840193544191967244) (lf 14161207443)) (node (lf 12416639155) (lf 1135026961925505114) (lf 8191147092427720228900) (lf 12416639155)) (node (lf 122610110881991) (lf 1035941170838618156) (lf 122610110881991) (lf 122610110881991)) (node (lf 8389566565) (lf 1022405085738827788) (lf 8389566565) (lf 8389566565))) (node (node (lf 51129505521691) (lf 113258623778846) (lf 8560136005003482988558) (lf 51129505521691)) (node (lf 68723570745373) (lf 1035923578652311580) (lf 68723570745373) (lf 68723570745373)) (node (lf 16980353243) (lf 7896026217641687826484) (lf 16980353243) (lf 16980353243)) (node (lf 1040509) (lf 1044959918186889238) (lf 1040509) (lf 1040509)))) (node (node (node (lf 172037) (lf 3260721) (lf 1044959920468590648) (lf 172037)) (node (lf 3825541159) (lf 819754097153851444) (lf 8117288050842128351254) (lf 3825541159)) (node (lf 1908937) (lf 981880382318559262) (lf 1908937) (lf 1908937)) (node (lf 8781695141208057757862) (lf 9372080996614564446262) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 81000833945388945089052676) (lf 3490145) (lf 6493929530858903093260) (lf 81000833945388945089052676)) (node (lf 1450159) (lf 1144016568389681157) (lf 8560289133987883630618) (lf 1450159)) (node (lf 131405532684431) (lf 819750793317302316) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449927759) (lf 9150566958536455831630) (lf 7449927759) (lf 7449927759))) (node (node (lf 84023517438318590189256710) (lf 9060057116) (lf 6936642382528994508814) (lf 84023517438318590189256710)) (node (lf 1515577) (lf 1135033558256893957) (lf 8191345251910836518950) (lf 1515577)) (node (lf 9076770979996205891734) (lf 1144050653250650156) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712130775) (lf 1130525561656688652) (lf 16712130775) (lf 16712130775))) (node (node (lf 51131384569869) (lf 95660598984709) (lf 8191029990041315360788) (lf 51131384569869)) (node (lf 139650460467374) (lf 918834384642424860) (lf 139650460467374) (lf 139650460467374)) (node (lf 69825364451415) (lf 7896125296833490157620) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260681) (lf 1130525562596212762) (lf 3260681) (lf 3260681)))) (node (node (node (lf 139271) (lf 3326265) (lf 1022435875822960708) (lf 139271)) (node (lf 15637815465) (lf 1026919680013271092) (lf 7305739397988488773654) (lf 15637815465)) (node (lf 1679437) (lf 927841584031383582) (lf 1679437) (lf 1679437)) (node (lf 136904835915945) (lf 8412679170193105797178) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 783705509597364358) (lf 3260777) (lf 8117261023746805940236) (lf 783705509597364358)) (node (lf 6863008549520194945170) (lf 1135019265209892940) (lf 8191147090228696973344) (lf 6863008549520194945170)) (node (lf 14430134467) (lf 1035926877187244076) (lf 14430134467) (lf 14430134467)) (node (lf 1958065) (lf 8486529212276024311894) (lf 1958065) (lf 1958065))) (node (node (lf 5972893717) (lf 113258757996572) (lf 6051225688587089690638) (lf 5972893717)) (node (lf 12416622761) (lf 100059182252060) (lf 8560136028093227171896) (lf 12416622761)) (node (lf 52233044189211) (lf 7896044228741662457902) (lf 52233044189211) (lf 52233044189211)) (node (lf 136905775456473) (lf 1022425976594284558) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10551960966121102983182) (lf 113254932512775) (lf 6936696429023057936404) (lf 10551960966121102983182)) (node (lf 13624713411) (lf 1144016568389681180) (lf 13624713411) (lf 13624713411)) (node (lf 139652943790286) (lf 9298140896832749518900) (lf 139652943790286) (lf 139652943790286)) (node (lf 3277077) (lf 1022439171941974048) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1384583) (lf 3227975) (lf 1044959922884509788) (lf 1384583)) (node (lf 33538124849165) (lf 1026920779524898870) (lf 6051252716781923729434) (lf 33538124849165)) (node (lf 14832738501) (lf 927853678659469342) (lf 14832738501) (lf 14832738501)) (node (lf 614443) (lf 9371981919621785370682) (lf 614443) (lf 614443))) (node (node (lf 10805715085) (lf 3187075) (lf 7231862344203410636812) (lf 10805715085)) (node (lf 99517816152213) (lf 981902375437156438) (lf 8560172043696106668064) (lf 99517816152213)) (node (lf 118761350267028) (lf 1026922976333217836) (lf 118761350267028) (lf 118761350267028)) (node (lf 679987) (lf 9298194966416557129828) (lf 679987) (lf 679987))) (node (node (lf 32437673631771) (lf 138547391594524) (lf 8117288046444081840142) (lf 32437673631771)) (node (lf 12685107355) (lf 113254932512796) (lf 8560289170271767347292) (lf 12685107355)) (node (lf 9224371956933029675162) (lf 8043744282121173909550) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056379) (lf 1044959918052671508) (lf 2056379) (lf 2056379))) (node (node (lf 12013854883) (lf 138546786959365) (lf 6936804515414115024916) (lf 12013854883)) (node (lf 1630279) (lf 1135024762163740700) (lf 1630279) (lf 1630279)) (node (lf 811075) (lf 8486340043499488362550) (lf 811075) (lf 811075)) (node (lf 3473695) (lf 1022413883576811558) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 155653) (lf 3277089) (lf 1022420480646676518) (lf 155653)) (node (lf 55528894308389) (lf 139646432804871) (lf 7969840197942238478356) (lf 55528894308389)) (node (lf 98531217821732469624815622) (lf 1135026961187029020) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859747) (lf 7896125297933001785398) (lf 1859747) (lf 1859747))) (node (node (lf 1646725) (lf 3391821) (lf 5903597691702104670220) (lf 1646725)) (node (lf 26941189349391) (lf 1116992772072472630) (lf 7231844337501482516506) (lf 26941189349391)) (node (lf 15906480269) (lf 1135019264605519902) (lf 15906480269) (lf 15906480269)) (node (lf 1941707) (lf 8486430127586663841868) (lf 1941707) (lf 1941707))) (node (node (lf 1450129) (lf 3441021) (lf 8117315066942334484492) (lf 1450129)) (node (lf 846777897163571348) (lf 1135024762163740677) (lf 8191327234213792120864) (lf 846777897163571348)) (node (lf 52232775720983) (lf 927853678659469356) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023603) (lf 9372063008604333998182) (lf 2023603) (lf 2023603))) (node (node (lf 120409073868947) (lf 139647037456412) (lf 6936714440123032567822) (lf 120409073868947)) (node (lf 9224218816401005428890) (lf 136347495268380) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6241869901) (lf 9298140893534214635566) (lf 6241869901) (lf 6241869901)) (node (lf 139104127525053) (lf 828744801452490774) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1335431) (lf 3457325) (lf 1130524464560963632) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 1035923578652311557) (lf 8117261029244364079126) (lf 88859811120682653817520134)) (node (lf 5973286981) (lf 117653515894814) (lf 5973286981) (lf 5973286981)) (node (lf 108203214782563847118798918) (lf 9150566945342316298294) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10403045515) (lf 3277145) (lf 6936642381429482881036) (lf 10403045515)) (node (lf 11745419407) (lf 981886982408585274) (lf 7305757414586021543962) (lf 11745419407)) (node (lf 14966972615) (lf 1144034160575987742) (lf 14966972615) (lf 14966972615)) (node (lf 8389501005) (lf 9150621000632472748108) (lf 8389501005) (lf 8389501005))) (node (node (lf 83417800140907063963435012) (lf 98965106622469) (lf 8191246158425383026700) (lf 83417800140907063963435012)) (node (lf 101717107859607) (lf 1035953267681312868) (lf 8191201135623248773156) (lf 101717107859607)) (node (lf 135804250415255) (lf 1026940568519524396) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121147495) (lf 1022418279878557708) (lf 8121147495) (lf 8121147495))) (node (node (lf 51129237069837) (lf 125353251864606) (lf 8117540248023215046670) (lf 51129237069837)) (node (lf 16980091061) (lf 837768490630152220) (lf 16980091061) (lf 16980091061)) (node (lf 6376087639) (lf 9297978767246163886132) (lf 6376087639) (lf 6376087639)) (node (lf 3195139) (lf 1022413882771505178) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1351813) (lf 3473717) (lf 1130512370738184252) (lf 1351813)) (node (lf 3825606697) (lf 918833285130780677) (lf 8117306065240637866006) (lf 3825606697)) (node (lf 6107553867) (lf 1144009971319816222) (lf 6107553867) (lf 6107553867)) (node (lf 57731273498697) (lf 8486421110491804434490) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 918813498284261508) (lf 3457381) (lf 8117243009348296425484) (lf 918813498284261508)) (node (lf 3959857203) (lf 981896874993221637) (lf 7305649331493499338784) (lf 3959857203)) (node (lf 1695889) (lf 1026916379263352876) (lf 1695889) (lf 1695889)) (node (lf 1958119) (lf 9298185947122674466894) (lf 1958119) (lf 1958119))) (node (node (lf 963853893275631750) (lf 98965106622492) (lf 6124994650483552600078) (lf 963853893275631750)) (node (lf 11511308765289750364184) (lf 1144040758250029158) (lf 8117414165925346115632) (lf 11511308765289750364184)) (node (lf 8120901719) (lf 9297969756748374245422) (lf 8120901719) (lf 8120901719)) (node (lf 16577781975) (lf 1022405085873045518) (lf 16577781975) (lf 16577781975))) (node (node (lf 18144022454295) (lf 98959536521223) (lf 6789095454835348815892) (lf 18144022454295)) (node (lf 1515681) (lf 1035927976698888220) (lf 1515681) (lf 1515681)) (node (lf 69825364418639) (lf 9371864822732938641460) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244301) (lf 1022413883174158368) (lf 3244301) (lf 3244301)))) (node (node (node (lf 598021) (lf 3506491) (lf 1022435875957178438) (lf 598021)) (node (lf 3959808043) (lf 1135006071070359604) (lf 7305757412386998288406) (lf 3959808043)) (node (lf 12249124504285601153092) (lf 1135007169977434142) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 136904835899561) (lf 8412697184591615311930) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1187857) (lf 3457387) (lf 6493974566855176880140) (lf 1187857)) (node (lf 33538661720085) (lf 963883579015348302) (lf 8191183119025716002848) (lf 33538661720085)) (node (lf 14564352197) (lf 927841584031383596) (lf 14564352197) (lf 14564352197)) (node (lf 130857723297968) (lf 9372081014206750490710) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 10805780631) (lf 119855827861532) (lf 7231817309306648477710) (lf 10805780631)) (node (lf 16711622825) (lf 119852807471132) (lf 8560172059089269456956) (lf 16711622825)) (node (lf 104576584816600607743361050) (lf 9297996778346138517550) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 136905708208312) (lf 1044959917650018318) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 18144022470673) (lf 119852807585799) (lf 8560009907512451268628) (lf 18144022470673)) (node (lf 55530505183301) (lf 1117004865827602460) (lf 55530505183301) (lf 55530505183301)) (node (lf 6376103969) (lf 9150620987438333214772) (lf 6376103969) (lf 6376103969)) (node (lf 3227927) (lf 1022418281489170468) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 286731) (lf 3227941) (lf 1022435873809694758) (lf 286731)) (node (lf 88255274414891845003001860) (lf 819750798753185838) (lf 8117450179329202356244) (lf 88255274414891845003001860)) (node (lf 127008023060679) (lf 1135032458745249820) (lf 127008023060679) (lf 127008023060679)) (node (lf 107598678076773038304280612) (lf 9371864823832450269238) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1384601) (lf 3539277) (lf 6789041407241773760524) (lf 1384601)) (node (lf 11142328842871013457958) (lf 1135007170716205110) (lf 8191075029336124031002) (lf 11142328842871013457958)) (node (lf 130306960629901) (lf 1026933971449659422) (lf 130306960629901) (lf 130306960629901)) (node (lf 1958091) (lf 8486466156383682871372) (lf 1958091) (lf 1958091))) (node (node (lf 1812127763) (lf 3359103) (lf 8117360102938608271372) (lf 1812127763)) (node (lf 1499191) (lf 1026940570734198874) (lf 6789149506826970382372) (lf 1499191)) (node (lf 103367511432038939215151174) (lf 1035940071326973996) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1859795) (lf 1022395190134030348) (lf 1859795) (lf 1859795))) (node (node (lf 119859250946194) (lf 95666571690014) (lf 6936768483318561112078) (lf 119859250946194)) (node (lf 68723570860085) (lf 819750793317302300) (lf 68723570860085) (lf 68723570860085)) (node (lf 51133398229021) (lf 9298194936729743179822) (lf 51133398229021) (lf 51133398229021)) (node (lf 2089087) (lf 1130506870629826582) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597579) (lf 3440943) (lf 846777891659677752) (lf 1597579)) (node (lf 8486285992611741450374) (lf 1116988374160179246) (lf 6125039690877872898070) (lf 8486285992611741450374)) (node (lf 1646791) (lf 138546786959390) (lf 1646791) (lf 1646791)) (node (lf 131407277777095) (lf 9298185933928534933558) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 13624369291) (lf 3391835) (lf 8117234002149041668108) (lf 13624369291)) (node (lf 1450033) (lf 1035930177802911802) (lf 8117450182627737239578) (lf 1450033)) (node (lf 14966972559) (lf 1144039658134208542) (lf 14966972559) (lf 14966972559)) (node (lf 2072813) (lf 9372081008709192351820) (lf 2072813) (lf 2072813))) (node (node (lf 12147925139) (lf 138547525812229) (lf 8191345237617185357836) (lf 12147925139)) (node (lf 12282388631) (lf 1135032459349426276) (lf 8560081975002093977638) (lf 12282388631)) (node (lf 135804653068487) (lf 1035953265466703916) (lf 135804653068487) (lf 135804653068487)) (node (lf 8523800663) (lf 1130506869958737932) (lf 8523800663) (lf 8523800663))) (node (node (lf 51129505521685) (lf 136348502523934) (lf 5682272796012252938260) (lf 51129505521685)) (node (lf 2089147) (lf 981883680853491740) (lf 2089147) (lf 2089147)) (node (lf 6376054863) (lf 7896044232040197341236) (lf 6376054863) (lf 6376054863)) (node (lf 3482023) (lf 1130506870898262042) (lf 3482023) (lf 3482023)))) (node (node (node (lf 188423) (lf 3506487) (lf 990895278759051324) (lf 188423)) (node (lf 11879653543) (lf 927840488345157684) (lf 8117315072439892623382) (lf 11879653543)) (node (lf 13758980235) (lf 981883680853491742) (lf 13758980235) (lf 13758980235)) (node (lf 13282196222757367775272) (lf 7896134307331279798330) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 25840603766799) (lf 3408231) (lf 6051225687487578062860) (lf 25840603766799)) (node (lf 12148170915) (lf 1026932874287022156) (lf 6936723457217891975200) (lf 12148170915)) (node (lf 1728595) (lf 1144009971319816236) (lf 1728595) (lf 1728595)) (node (lf 17114718439) (lf 9298276019115222040654) (lf 17114718439) (lf 17114718439))) (node (node (lf 1253401) (lf 102258473926661) (lf 7231799294908138962958) (lf 1253401)) (node (lf 101717107974313) (lf 1144050653854679160) (lf 8560181059691454447664) (lf 101717107974313)) (node (lf 16711885015) (lf 7600878309163263246382) (lf 16711885015) (lf 16711885015)) (node (lf 2039929) (lf 1130494775464869902) (lf 2039929) (lf 2039929))) (node (node (lf 52229017165847) (lf 102258474057733) (lf 8117261028144852451348) (lf 52229017165847)) (node (lf 12685025441) (lf 918836583665713180) (lf 12685025441) (lf 12685025441)) (node (lf 122610245099727) (lf 9298086853637220974644) (lf 122610245099727) (lf 122610245099727)) (node (lf 3211535) (lf 1130506871300915232) (lf 3211535) (lf 3211535)))) (node (node (node (lf 335897) (lf 3547567) (lf 1044959921408114758) (lf 335897)) (node (lf 12550758563) (lf 1144013269854748679) (lf 8560136009401529499670) (lf 12550758563)) (node (lf 12249124504285601103884) (lf 963872580610506782) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 893027) (lf 9371927876426256826426) (lf 893027) (lf 893027))) (node (node (lf 2214731789) (lf 3482023) (lf 7969714092754625363980) (lf 2214731789)) (node (lf 93091568025196665124454420) (lf 1035941173053407310) (lf 7969840204539308245024) (lf 93091568025196665124454420)) (node (lf 14161584277) (lf 1116992771199516716) (lf 14161584277) (lf 14161584277)) (node (lf 958515) (lf 9371972930014716657754) (lf 958515) (lf 958515))) (node (node (lf 12416393365) (lf 125353386082332) (lf 6125039686479826386958) (lf 12416393365)) (node (lf 11585104750433446281258) (lf 138546786844700) (lf 8560262131081817030716) (lf 11585104750433446281258)) (node (lf 122610379350171) (lf 8043699246124900122670) (lf 122610379350171) (lf 122610379350171)) (node (lf 1024123) (lf 1022408384810631188) (lf 1024123) (lf 1024123))) (node (node (lf 10805772432) (lf 125351036813319) (lf 8117306064141126238228) (lf 10805772432)) (node (lf 11953940561512800755716) (lf 1035941170838618140) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 761945) (lf 9372062981116543303732) (lf 761945) (lf 761945)) (node (lf 3162395) (lf 1022424878559035428) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 548899) (lf 3162407) (lf 1044959919260631078) (lf 548899)) (node (lf 8412526037914533249156) (lf 918829990421299246) (lf 5903651740395191353366) (lf 8412526037914533249156)) (node (lf 8486430125394151096454) (lf 1144040757645852700) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108474179749) (lf 9371873831031705026614) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1138699) (lf 3490127) (lf 8190993956846249820172) (lf 1138699)) (node (lf 97318524510375) (lf 918836587491065914) (lf 6936723453919357091866) (lf 97318524510375)) (node (lf 52232104501263) (lf 981902372551442462) (lf 52232104501263) (lf 52232104501263)) (node (lf 2056395) (lf 8412697194487219961932) (lf 2056395) (lf 2056395))) (node (node (lf 14161191059) (lf 3473791) (lf 8117396131735627300876) (lf 14161191059)) (node (lf 11437512781245968695318) (lf 1117012563281772634) (lf 6789194542823244169252) (lf 11437512781245968695318)) (node (lf 122610110882003) (lf 963883575726948396) (lf 122610110882003) (lf 122610110882003)) (node (lf 8389599349) (lf 1130485979237498892) (lf 8389599349) (lf 8389599349))) (node (node (lf 18143888236565) (lf 102263507337246) (lf 8191183109130111352846) (lf 18143888236565)) (node (lf 33538661785629) (lf 963865983540641820) (lf 33538661785629) (lf 33538661785629)) (node (lf 8389369885) (lf 9372080992216517935150) (lf 8389369885) (lf 8389369885)) (node (lf 17114718431) (lf 1022438071759241238) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 7158066364012550996100) (lf 3178801) (lf 1022438074040942648) (lf 7158066364012550996100)) (node (lf 1384489) (lf 1135002772669693998) (lf 7231844335302459260950) (lf 1384489)) (node (lf 14564270277) (lf 918829986595848222) (lf 14564270277) (lf 14564270277)) (node (lf 135805189808295) (lf 9371981917422762115126) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 24740957921293) (lf 3539291) (lf 5903633720499123699724) (lf 24740957921293)) (node (lf 1369121227842879504) (lf 1135009369000722437) (lf 8560262112390119358490) (lf 1369121227842879504)) (node (lf 122609439694991) (lf 1144050653250650142) (lf 122609439694991) (lf 122609439694991)) (node (lf 16980484301) (lf 9298122896727891165262) (lf 16980484301) (lf 16980484301))) (node (node (lf 30238650343447) (lf 2953019397) (lf 5903624714399380570126) (lf 30238650343447)) (node (lf 16577388695) (lf 1144039658738401380) (lf 8117414160427787976742) (lf 16577388695)) (node (lf 9076798002144061571270) (lf 1135033558256893996) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986667575) (lf 1022438071088152588) (lf 7986667575) (lf 7986667575))) (node (node (lf 33537050976269) (lf 138547525812254) (lf 7231799298206673846292) (lf 33537050976269)) (node (lf 17114292407) (lf 1135006070465789980) (lf 17114292407) (lf 17114292407)) (node (lf 6375989279) (lf 9297996781644673400884) (lf 6375989279) (lf 6375989279)) (node (lf 3178761) (lf 1022438072027676698) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1237127) (lf 3227961) (lf 1044938474623098940) (lf 1237127)) (node (lf 12416524453) (lf 981883683739484212) (lf 8117360108436166410262) (lf 12416524453)) (node (lf 14698504387) (lf 1144013269854748702) (lf 14698504387) (lf 14698504387)) (node (lf 16712016103) (lf 9298086856935755857978) (lf 16712016103) (lf 16712016103))) (node (node (lf 81605370651179753903570950) (lf 3539303) (lf 6936669403027247153164) (lf 81605370651179753903570950)) (node (lf 12282388627) (lf 1117004866700378188) (lf 6936768493214165762080) (lf 12282388627)) (node (lf 1728707) (lf 927840484519739436) (lf 1728707) (lf 1728707)) (node (lf 16040714415) (lf 9150566962934502342742) (lf 16040714415) (lf 16040714415))) (node (node (lf 5972893719) (lf 112159112134684) (lf 8191029986742780477454) (lf 5972893719)) (node (lf 16711622839) (lf 2953035804) (lf 7969840217733447778360) (lf 16711622839)) (node (lf 16711884953) (lf 9297978763947629002798) (lf 16711884953) (lf 16711884953)) (node (lf 8121032761) (lf 1022420479036063758) (lf 8121032761) (lf 8121032761))) (node (node (lf 52228882915343) (lf 112159112134700) (lf 6125039689778361270292) (lf 52228882915343)) (node (lf 4765294659) (lf 1035930175722176540) (lf 4765294659) (lf 4765294659)) (node (lf 1144036915530088654) (lf 8412697181293080428596) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3178773) (lf 1130522264463933472) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1106053) (lf 3342661) (lf 1130525566756962392) (lf 1106053)) (node (lf 26941055082509) (lf 918834388467810358) (lf 8191327228716233981974) (lf 26941055082509)) (node (lf 121509793849541) (lf 1116994970222805022) (lf 121509793849541) (lf 121509793849541)) (node (lf 909355) (lf 9371972912422530613306) (lf 909355) (lf 909355))) (node (node (lf 10805715087) (lf 3506547) (lf 6125057699778824273932) (lf 10805715087)) (node (lf 101716973740181) (lf 1135020364855738446) (lf 7305793446681575456800) (lf 101716973740181)) (node (lf 14832672917) (lf 927843783054671916) (lf 14832672917) (lf 14832672917)) (node (lf 1007667) (lf 9372063002007264231514) (lf 1007667) (lf 1007667))) (node (node (lf 14564139161) (lf 136348368306204) (lf 7231844330904412749838) (lf 14564139161)) (node (lf 11585104749883086422042) (lf 100059182366748) (lf 8191345279398627213400) (lf 11585104749883086422042)) (node (lf 122610245066907) (lf 7896134300734210031662) (lf 122610245066907) (lf 122610245066907)) (node (lf 2072827) (lf 1022424877485293588) (lf 2072827) (lf 2072827))) (node (node (lf 11476967587) (lf 126452897726508) (lf 6936768486617095995412) (lf 11476967587)) (node (lf 15369576645) (lf 1026938369496236060) (lf 15369576645) (lf 15369576645)) (node (lf 1585318752055656480) (lf 7896044233139708969014) (lf 1585318752055656480) (lf 1585318752055656480)) (node (lf 3490077) (lf 1022438072698765348) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 1130506872374657072) (lf 1335429)) (node (lf 30239724216359) (lf 981880385204600878) (lf 6789095455934860443670) (lf 30239724216359)) (node (lf 1646665) (lf 95660598984734) (lf 1646665) (lf 1646665)) (node (lf 8707908163813707907236) (lf 9150548930943806783542) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 9597722763) (lf 3473751) (lf 6051198665889813790732) (lf 9597722763)) (node (lf 11879702671) (lf 963872583764852794) (lf 8191147086930162090010) (lf 11879702671)) (node (lf 100949364644899552838074382) (lf 1026940568519524382) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1941613) (lf 9371927886321861476428) (lf 1941613) (lf 1941613))) (node (node (lf 12013756563) (lf 3277185) (lf 8117414146134136815628) (lf 12013756563)) (node (lf 101717107957911) (lf 1144034161046044762) (lf 6936804524210208047140) (lf 101717107957911)) (node (lf 135804653084887) (lf 1135020364117164076) (lf 135804653084887) (lf 135804653084887)) (node (lf 8389566517) (lf 1022407284762116108) (lf 8389566517) (lf 8389566517))) (node (node (lf 15944730714125) (lf 113258757996574) (lf 7305793436785970806798) (lf 15944730714125)) (node (lf 11658617006051033448476) (lf 1116988373152940060) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 139103053766861) (lf 8043600170231632674868) (lf 139103053766861) (lf 139103053766861)) (node (lf 1040505) (lf 1022405086678351898) (lf 1040505) (lf 1040505)))) (node (node (node (lf 303109) (lf 3309873) (lf 882808887701962812) (lf 303109)) (node (lf 7046766631) (lf 819754097288069172) (lf 8191075027137100775446) (lf 7046766631)) (node (lf 15638143177) (lf 1026916379263352862) (lf 15638143177) (lf 15638143177)) (node (lf 9076843046387410583718) (lf 7600977394952135344186) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 81000834017446539126980612) (lf 3514795) (lf 6789077436038792790028) (lf 81000834017446539126980612)) (node (lf 1450153) (lf 1144016568860000314) (lf 6125057710773940551712) (lf 1450153)) (node (lf 131406606491791) (lf 837765192095219756) (lf 131406606491791) (lf 131406606491791)) (node (lf 7449927727) (lf 9298140911126400680014) (lf 7449927727) (lf 7449927727))) (node (node (lf 84023517546404981246148614) (lf 95666437472284) (lf 8117234003248553295886) (lf 84023517546404981246148614)) (node (lf 31339772813353) (lf 1135033558861054054) (lf 6936804530807277813808) (lf 31339772813353)) (node (lf 9076798002144061472918) (lf 1144052852273938476) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130743) (lf 1044959917515800588) (lf 16712130743) (lf 16712130743))) (node (node (lf 85837127663781805736280084) (lf 95666437472300) (lf 8559964871516177481748) (lf 85837127663781805736280084)) (node (lf 1548473) (lf 927841584031383580) (lf 1548473) (lf 1548473)) (node (lf 52232909938719) (lf 8043699249423435006004) (lf 52232909938719) (lf 52232909938719)) (node (lf 3293449) (lf 1022407286104293408) (lf 3293449) (lf 3293449)))) (node (node (node (lf 204807) (lf 3359035) (lf 1022438074846249028) (lf 204807)) (node (lf 15637881001) (lf 1035926877187244037) (lf 7969822184643240591382) (lf 15637881001)) (node (lf 51132458688581) (lf 963870381587218462) (lf 51132458688581) (lf 51132458688581)) (node (lf 16712016101) (lf 8486466146488078221370) (lf 16712016101) (lf 16712016101))) (node (node (lf 927820697673220230) (lf 3309929) (lf 8191048000041778364428) (lf 927820697673220230)) (node (lf 1482805) (lf 1135019265344110668) (lf 8560081971703559094304) (lf 1482805)) (node (lf 14430134419) (lf 1116991671687872556) (lf 14430134419) (lf 14430134419)) (node (lf 1941737) (lf 9371972927815693402198) (lf 1941737) (lf 1941737))) (node (node (lf 3825475609) (lf 117656670355484) (lf 6125012664882062114830) (lf 3825475609)) (node (lf 12416622745) (lf 102258473943068) (lf 7969885253729721565240) (lf 12416622745)) (node (lf 52232909905995) (lf 8043618181331607306286) (lf 52232909905995) (lf 52232909905995)) (node (lf 136905775456441) (lf 1022435872199081998) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10551960966121102950414) (lf 117656670355500) (lf 7305631310497920057364) (lf 10551960966121102950414)) (node (lf 13624729795) (lf 963882476215304220) (lf 13624729795) (lf 13624729795)) (node (lf 139652943757518) (lf 9371927873127721943092) (lf 139652943757518) (lf 139652943757518)) (node (lf 3293461) (lf 1130525562998865952) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1646727) (lf 3260743) (lf 1044959923018727518) (lf 1646727)) (node (lf 90673421238059478307651620) (lf 1026920779659116598) (lf 6125039693076896153626) (lf 90673421238059478307651620)) (node (lf 15906480325) (lf 963882476215304222) (lf 15906480325) (lf 15906480325)) (node (lf 109412288176133264657432618) (lf 9298276008120105762874) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11879456909) (lf 3219847) (lf 8191093036038052151308) (lf 11879456909)) (node (lf 103916265447573) (lf 1026938371710943318) (lf 7969885240535582031904) (lf 103916265447573)) (node (lf 120960373522580) (lf 1035930175722176556) (lf 120960373522580) (lf 120960373522580)) (node (lf 111830139851395718072385586) (lf 9371981942711529554020) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 50029859676187) (lf 138546786828295) (lf 8191075022739054264334) (lf 50029859676187)) (node (lf 103916399648923) (lf 117653515894812) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956933029609626) (lf 9150548926545760272430) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2072701) (lf 1022401787874983958) (lf 2072701) (lf 2072701))) (node (node (lf 12013887651) (lf 138547391594540) (lf 7969822183543728963604) (lf 12013887651)) (node (lf 47834058006599) (lf 1144031961552699420) (lf 47834058006599) (lf 47834058006599)) (node (lf 811043) (lf 9150422830154240180278) (lf 811043) (lf 811043)) (node (lf 3490079) (lf 1130500274633703462) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 548869) (lf 3293473) (lf 1130506871703568422) (lf 548869)) (node (lf 55528894341157) (lf 139647037456428) (lf 8117414150532183326740) (lf 55528894341157)) (node (lf 98531217821735768226848774) (lf 1144034160575987740) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1876069) (lf 8043699250522946633782) (lf 1876069) (lf 1876069))) (node (node (lf 1253521) (lf 3440973) (lf 6051171644292049518604) (lf 1253521)) (node (lf 26941189316623) (lf 1116992772206690358) (lf 7305631313796454940698) (lf 26941189316623)) (node (lf 130306960629957) (lf 1144026463994478622) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941675) (lf 9150512914241415659596) (lf 1941675) (lf 1941675))) (node (node (lf 1204243) (lf 3473789) (lf 6789194529629104635916) (lf 1204243)) (node (lf 828761849185206420) (lf 1135024762768031830) (lf 8560262115688654241824) (lf 828761849185206420)) (node (lf 48934106488855) (lf 963882476215304236) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056419) (lf 9372081023002843512934) (lf 2056419) (lf 2056419))) (node (node (lf 120409073868939) (lf 2953035781) (lf 6789149494732342476814) (lf 120409073868939)) (node (lf 1548349) (lf 138546786959388) (lf 1548349) (lf 1548349)) (node (lf 8389369947) (lf 9298185929530488422446) (lf 8389369947) (lf 8389369947)) (node (lf 139105000063196) (lf 1022418280549646358) (lf 139105000063196) (lf 139105000063196)))) (node (node (node (lf 1597575) (lf 3506477) (lf 1022439173015715888) (lf 1597575)) (node (lf 127005338443943) (lf 1035923580733145134) (lf 8191048005539336503318) (lf 127005338443943)) (node (lf 7047028805) (lf 119852807585822) (lf 7047028805) (lf 7047028805)) (node (lf 108203214782563847118798886) (lf 9298140897932261146678) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11476787339) (lf 3293529) (lf 7231790286609372577804) (lf 11476787339)) (node (lf 131403384938639) (lf 1026922976333217797) (lf 7969840201240773361690) (lf 131403384938639)) (node (lf 16040714439) (lf 1035953265466703902) (lf 16040714439) (lf 16040714439)) (node (lf 8389500973) (lf 9298194953222417596492) (lf 8389500973) (lf 8389500973))) (node (node (lf 10182728842672787832836) (lf 100064484048903) (lf 8117540246923703418892) (lf 10182728842672787832836)) (node (lf 135802102669479) (lf 1117018060839911524) (lf 8117450188125295378468) (lf 135802102669479)) (node (lf 122609976631495) (lf 1035947767908483116) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121147479) (lf 1130504670935449612) (lf 8121147479) (lf 8121147479))) (node (node (lf 51131384569883) (lf 125353386082334) (lf 8191327224318187470862) (lf 51131384569883)) (node (lf 138551150198964) (lf 918833285130780700) (lf 138551150198964) (lf 138551150198964)) (node (lf 6376087631) (lf 9371765743541136310324) (lf 6376087631) (lf 6376087631)) (node (lf 3260675) (lf 1022418280818081818) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1613957) (lf 3408183) (lf 972880880249536572) (lf 1613957)) (node (lf 7046832169) (lf 918833288956182580) (lf 8191093041535610290198) (lf 7046832169)) (node (lf 13893214411) (lf 837768490630152222) (lf 13893214411) (lf 13893214411)) (node (lf 66527500754985) (lf 9150503897146556252218) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 112159649513604) (lf 3506533) (lf 8191029985643268849676) (lf 112159649513604)) (node (lf 3959873587) (lf 981896877879017548) (lf 7969732118148251156512) (lf 3959873587)) (node (lf 1679561) (lf 1035923578652311596) (lf 1679561) (lf 1679561)) (node (lf 2089199) (lf 9371972923417646891086) (lf 2089199) (lf 2089199))) (node (node (lf 7896026202252887867526) (lf 100059182235653) (lf 6493929531958414721038) (lf 7896026202252887867526)) (node (lf 11511308765289750265880) (lf 1135043454465704056) (lf 8191201142220318539824) (lf 11511308765289750265880)) (node (lf 8120901705) (lf 9371756733043346669614) (lf 8120901705) (lf 8120901705)) (node (lf 16577781943) (lf 1130491476929937422) (lf 16577781943) (lf 16577781943))) (node (node (lf 18144022454287) (lf 98965106622508) (lf 6936669407425293664276) (lf 18144022454287)) (node (lf 1450145) (lf 1116992771199516700) (lf 1450145) (lf 1450145)) (node (lf 52232641437727) (lf 7896134304032744914996) (lf 52232641437727) (lf 52232641437727)) (node (lf 3260685) (lf 1022418281220735008) (lf 3260685) (lf 3260685)))) (node (node (node (lf 204817) (lf 3522875) (lf 1022438074980466758) (lf 204817)) (node (lf 11745452195) (lf 1135006071204577332) (lf 7969840199041750106134) (lf 11745452195)) (node (lf 12249052438445024641036) (lf 1144014369366392862) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16712016073) (lf 8486484160886587736122) (lf 16712016073) (lf 16712016073))) (node (node (lf 1140973581) (lf 3506539) (lf 6789122472035066576908) (lf 1140973581)) (node (lf 93089501971846011145191444) (lf 981897977524863054) (lf 8560118000500578123808) (lf 93089501971846011145191444)) (node (lf 14564352149) (lf 963870381587218476) (lf 14564352149) (lf 14564352149)) (node (lf 974965) (lf 8486529214475047567450) (lf 974965) (lf 974965))) (node (node (lf 12416393367) (lf 125351036682245) (lf 7305604285601620901902) (lf 12416393367)) (node (lf 16711622809) (lf 125351036698652) (lf 7969885255928744820796) (lf 16711622809)) (node (lf 104576584825607806998102042) (lf 9371783754641110941742) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1121531562716496056) (lf 1022401787740766228) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 2214846493) (lf 119855827861548) (lf 6125057704176870785044) (lf 2214846493)) (node (lf 11953832472922519257092) (lf 1135019264605519900) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 778329) (lf 9298194940028278063156) (lf 778329) (lf 778329)) (node (lf 3277079) (lf 846766896543399972) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 548875) (lf 3260709) (lf 1022438072832983078) (lf 548875)) (node (lf 125906229436579) (lf 837765192095219717) (lf 8560172037099036901396) (lf 125906229436579)) (node (lf 127007486173379) (lf 1144039658134208540) (lf 127007486173379) (lf 127007486173379)) (node (lf 107598382910851810972958756) (lf 8486430115492035936310) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 1646745) (lf 3408207) (lf 6936615359831718608908) (lf 1646745)) (node (lf 11142328842871013457934) (lf 1144014369836744758) (lf 8560009910810986151962) (lf 11142328842871013457934)) (node (lf 8707854107422429315212) (lf 1117005965339246622) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958059) (lf 9150548943038434689100) (lf 1958059) (lf 1958059))) (node (node (lf 10134659219) (lf 3383707) (lf 8191147079233580695564) (lf 10134659219)) (node (lf 31339772796951) (lf 1026940570868416602) (lf 6936723459416915230756) (lf 31339772796951)) (node (lf 103367511432038939215151126) (lf 1117004865827602476) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1859763) (lf 1022398488668962828) (lf 1859763) (lf 1859763))) (node (node (lf 119859250946186) (lf 98964972404766) (lf 8117360104038119899150) (lf 119859250946186)) (node (lf 33539064438813) (lf 837765192095219740) (lf 33539064438813) (lf 33539064438813)) (node (lf 68725718605853) (lf 9371981913024715604014) (lf 68725718605853) (lf 68725718605853)) (node (lf 8523800687) (lf 1022424877619511318) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 1335443) (lf 3457327) (lf 1022420481854636088) (lf 1335443)) (node (lf 8486322021408760414342) (lf 1135002771930857477) (lf 6493974572352735019030) (lf 8486322021408760414342)) (node (lf 14564270279) (lf 139646432804894) (lf 14564270279) (lf 14564270279)) (node (lf 135805324288199) (lf 9371972910223507357750) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 7453250302387237781643) (lf 3440987) (lf 8191020978444014092300) (lf 7453250302387237781643)) (node (lf 26941189365777) (lf 1035930177937129530) (lf 8117459189826991996954) (lf 26941189365777)) (node (lf 16040714383) (lf 1117019159478976542) (lf 16040714383) (lf 16040714383)) (node (lf 1941709) (lf 8043744299713359953998) (lf 1941709) (lf 1941709))) (node (node (lf 12147957909) (lf 138547391594503) (lf 8560280119092047478796) (lf 12147957909)) (node (lf 100617327796375) (lf 1135032459483644004) (lf 6936804525309719674918) (lf 100617327796375)) (node (lf 122609976533143) (lf 1135032458745249836) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523800631) (lf 1022424876948422668) (lf 8523800631) (lf 8523800631))) (node (node (lf 33537319477261) (lf 138546786844677) (lf 5903633724897170210836) (lf 33537319477261)) (node (lf 1499311) (lf 1026919677798285340) (lf 1499311) (lf 1499311)) (node (lf 8523604055) (lf 8043618184630142189620) (lf 8523604055) (lf 8523604055)) (node (lf 3514795) (lf 1022424877887946778) (lf 3514795) (lf 3514795)))) (node (node (node (lf 319495) (lf 3522871) (lf 1022438074309378108) (lf 319495)) (node (lf 12416524455) (lf 963869285229969460) (lf 8191102048734865047574) (lf 12416524455)) (node (lf 13893198019) (lf 1026919677798285342) (lf 13893198019) (lf 13893198019)) (node (lf 13282196222757233557544) (lf 8412643141396086767674) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 43433863553039) (lf 3424615) (lf 6125012663782550487052) (lf 43433863553039)) (node (lf 12148170899) (lf 1035940071326973957) (lf 8117315077937450762272) (lf 12148170899)) (node (lf 6107619411) (lf 819754091852234796) (lf 6107619411) (lf 6107619411)) (node (lf 16040911055) (lf 9372062995410194464846) (lf 16040911055) (lf 16040911055))) (node (node (lf 1677910037) (lf 102263507337244) (lf 7305586271203111387150) (lf 1677910037)) (node (lf 136901614297269) (lf 1144052852273938437) (lf 8191345257408394657840) (lf 136901614297269)) (node (lf 14564384921) (lf 8043600166933097791534) (lf 14564384921) (lf 14564384921)) (node (lf 8121131113) (lf 1022413881966198798) (lf 8121131113) (lf 8121131113))) (node (node (lf 52229017165839) (lf 102263507337260) (lf 8191048004439824875540) (lf 52229017165839)) (node (lf 12416589985) (lf 927843783054671900) (lf 12416589985) (lf 12416589985)) (node (lf 140202699612375) (lf 9150548929844295155764) (lf 140202699612375) (lf 140202699612375)) (node (lf 3244303) (lf 1022424878290599968) (lf 3244303) (lf 3244303)))) (node (node (node (lf 598041) (lf 3178821) (lf 1022438076188426328) (lf 598041)) (node (lf 12550758539) (lf 1144013270459334708) (lf 8117459187627968741398) (lf 12550758539)) (node (lf 13758980293) (lf 981886979388424222) (lf 13758980293) (lf 13758980293)) (node (lf 893003) (lf 8486529196882861523002) (lf 893003) (lf 893003))) (node (node (lf 3288473613) (lf 3359091) (lf 8117288045344570212364) (lf 3288473613)) (node (lf 93091568025198314593222676) (lf 1117005966346223694) (lf 8117414157129253093408) (lf 93091568025198314593222676)) (node (lf 14832836805) (lf 1135007169977434156) (lf 14832836805) (lf 14832836805)) (node (lf 974947) (lf 9150621008329054142554) (lf 974947) (lf 974947))) (node (node (lf 14563877013) (lf 126450682527749) (lf 6493974567954688507918) (lf 14563877013)) (node (lf 11585104750433446281242) (lf 139646432690204) (lf 8191345264005464424508) (lf 11585104750433446281242)) (node (lf 121510733439179) (lf 8412634127599762243630) (lf 121510733439179) (lf 121510733439179)) (node (lf 1040507) (lf 1022418280415428628) (lf 1040507) (lf 1040507))) (node (node (lf 1335331) (lf 126450682658821) (lf 6936723450620822208532) (lf 1335331)) (node (lf 13758931139) (lf 1135020364117164060) (lf 13758931139) (lf 13758931139)) (node (lf 6241853473) (lf 9372080995515052818484) (lf 6241853473) (lf 6241853473)) (node (lf 3375389) (lf 1022425978070679588) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211559) (lf 1022418282294476848) (lf 77978150488493595035746308)) (node (lf 1026919682161262724) (lf 927837189810274350) (lf 6051225692985136201750) (lf 1026919682161262724)) (node (lf 8486466154191170060422) (lf 1135043453861691420) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 130307497435301) (lf 8043744286519220420662) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1006739467) (lf 3539279) (lf 5534689831825006821388) (lf 1006739467)) (node (lf 97318524510351) (lf 918836587625283642) (lf 8117315074638915878938) (lf 97318524510351)) (node (lf 12322920488879339946054) (lf 1026938369496236062) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 2056363) (lf 8486484170782192386124) (lf 2056363) (lf 2056363))) (node (node (lf 10403111059) (lf 3506559) (lf 8191183108030599725068) (lf 10403111059)) (node (lf 11437512781245968597014) (lf 1117012563415990362) (lf 6936768495413189017636) (lf 11437512781245968597014)) (node (lf 119311441748167) (lf 981897974504865836) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121131109) (lf 693631315072991244) (lf 8121131109) (lf 8121131109))) (node (node (lf 18143888236557) (lf 102263641554974) (lf 8117414147233648443406) (lf 18143888236557)) (node (lf 68723570810925) (lf 981880382318559260) (lf 68723570810925) (lf 68723570810925)) (node (lf 68725718491165) (lf 6863008549512073887796) (lf 68725718491165) (lf 68725718491165)) (node (lf 1148555360443678942) (lf 1022439171270885398) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1089541) (lf 3211569) (lf 1022439173552586808) (lf 1089541)) (node (lf 2751782949) (lf 1144009971790233646) (lf 7305631311597431685142) (lf 2751782949)) (node (lf 15638012101) (lf 927837185984806942) (lf 15638012101) (lf 15638012101)) (node (lf 9076870068535266394310) (lf 9298276005921082507318) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 42334217805837) (lf 3318163) (lf 6051207673089068548108) (lf 42334217805837)) (node (lf 1369121227842846736) (lf 1135009369605242938) (lf 8191345245313766752282) (lf 1369121227842846736)) (node (lf 131406606491847) (lf 1144052852273938462) (lf 131406606491847) (lf 131406606491847)) (node (lf 1957999) (lf 9371909873022863589454) (lf 1957999) (lf 1957999))) (node (node (lf 47832447049751) (lf 8925839388) (lf 6124985643284297842702) (lf 47832447049751)) (node (lf 135801968320663) (lf 1117019159478976517) (lf 8191201136722760400934) (lf 135801968320663)) (node (lf 8191327264458147414166) (lf 1144040757645852716) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17114800375) (lf 1130524462145044492) (lf 17114800375) (lf 17114800375))) (node (node (lf 51129237020685) (lf 139646903238686) (lf 7305586274501646270484) (lf 51129237020685)) (node (lf 17114292399) (lf 1144013269854748700) (lf 17114292399) (lf 17114292399)) (node (lf 8523603999) (lf 9371783757939645825076) (lf 8523603999) (lf 8523603999)) (node (lf 3211529) (lf 1130524463084568602) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1368199) (lf 3277113) (lf 1044959920737026108) (lf 1368199)) (node (lf 15637749925) (lf 981883683873701940) (lf 8191147084731138834454) (lf 15637749925)) (node (lf 14698504331) (lf 837769590141796382) (lf 14698504331) (lf 14698504331)) (node (lf 15638257865) (lf 9371873833230728282170) (lf 15638257865) (lf 15638257865))) (node (node (lf 81605370723237347941498886) (lf 3178857) (lf 7305604284502109274124) (lf 81605370723237347941498886)) (node (lf 12550824099) (lf 1117004866834595916) (lf 7305703374689027883040) (lf 12550824099)) (node (lf 1728659) (lf 963869282075574316) (lf 1728659) (lf 1728659)) (node (lf 1958121) (lf 9298140915524447191126) (lf 1958121) (lf 1958121))) (node (node (lf 2214797333) (lf 112159246352412) (lf 8559964868217642598414) (lf 2214797333)) (node (lf 136901614297257) (lf 95660598870044) (lf 8117414170323392626744) (lf 136901614297257)) (node (lf 1117012018962432152) (lf 7527109347266800336942) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8120901689) (lf 1130506870092955662) (lf 8120901689) (lf 8120901689))) (node (node (lf 52228882882575) (lf 112159246352428) (lf 6493974571253223391252) (lf 52228882882575)) (node (lf 5570601027) (lf 1116994970222805020) (lf 5570601027) (lf 5570601027)) (node (lf 122610177982670) (lf 8486484157588052852788) (lf 122610177982670) (lf 122610177982670)) (node (lf 3195157) (lf 1022438072430329888) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1187975) (lf 3162439) (lf 1044959922616074328) (lf 1187975)) (node (lf 33538393350157) (lf 963870384741597238) (lf 8191345243114743496726) (lf 33538393350157)) (node (lf 112713566560397) (lf 1135009369000722462) (lf 112713566560397) (lf 112713566560397)) (node (lf 811083) (lf 9150620990736868098106) (lf 811083) (lf 811083))) (node (node (lf 11879456911) (lf 3252619) (lf 6789140486433576091660) (lf 11879456911)) (node (lf 103915996995749) (lf 1144027563976278094) (lf 7969876233336327274528) (lf 103915996995749)) (node (lf 120960776290500) (lf 963872580610506796) (lf 120960776290500) (lf 120960776290500)) (node (lf 811091) (lf 9372081016405773746266) (lf 811091) (lf 811091))) (node (node (lf 7969822190145161576596) (lf 136348502523932) (lf 7305631307199385174030) (lf 7969822190145161576596)) (node (lf 12685107379) (lf 102258474057756) (lf 8560280160873489334360) (lf 12685107379)) (node (lf 122610245001371) (lf 8412643134799017001006) (lf 122610245001371) (lf 122610245001371)) (node (lf 2089211) (lf 1022438071625023508) (lf 2089211) (lf 2089211))) (node (node (lf 12013838499) (lf 136348368306220) (lf 8117360107336654782484) (lf 12013838499)) (node (lf 15369609413) (lf 1035945568885194780) (lf 15369609413) (lf 15369609413)) (node (lf 827491) (lf 8043618185729653817398) (lf 827491) (lf 827491)) (node (lf 3522845) (lf 1022439172210409508) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597573) (lf 3326247) (lf 1022424879364341808) (lf 1597573)) (node (lf 56628540203047) (lf 981880385338818606) (lf 6936669408524805292054) (lf 56628540203047)) (node (lf 4899528773) (lf 98959536521246) (lf 4899528773) (lf 4899528773)) (node (lf 1062975421309026468) (lf 9298122883533751631926) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 10403029131) (lf 3490135) (lf 6124985642184786214924) (lf 10403029131)) (node (lf 131403519221903) (lf 963872583899070522) (lf 6936804518712649908250) (lf 131403519221903)) (node (lf 13893198023) (lf 1035947767908483102) (lf 13893198023) (lf 13893198023)) (node (lf 8389501029) (lf 8486529206778466173004) (lf 8389501029) (lf 8389501029))) (node (node (lf 14161240211) (lf 3309953) (lf 8191201122429109239820) (lf 14161240211)) (node (lf 12416639143) (lf 1144034161180262490) (lf 8117396144929766834212) (lf 12416639143)) (node (lf 122610110881943) (lf 981902372551442476) (lf 122610110881943) (lf 122610110881943)) (node (lf 7852564533) (lf 1022408384273760268) (lf 7852564533) (lf 7852564533))) (node (node (lf 33537051025429) (lf 117656804573214) (lf 8560172033800502018062) (lf 33537051025429)) (node (lf 12685107381) (lf 1135002771930857500) (lf 12685107381) (lf 12685107381)) (node (lf 16980353229) (lf 8412535051706494795828) (lf 16980353229) (lf 16980353229)) (node (lf 1024121) (lf 1130491477735243802) (lf 1024121) (lf 1024121)))) (node (node (node (lf 565253) (lf 3326257) (lf 1022424880169648188) (lf 565253)) (node (lf 3288670245) (lf 837768490630152197) (lf 8560009908611962896406) (lf 3288670245)) (node (lf 1663051) (lf 1035923578652311582) (lf 1663051) (lf 1663051)) (node (lf 9076870067985174806694) (lf 7896125300132025040954) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81000834017453136196747268) (lf 3375461) (lf 6936651388628737638412) (lf 81000834017453136196747268)) (node (lf 1450129) (lf 1144016568994218042) (lf 6493992592248802672672) (lf 1450129)) (node (lf 8781650092016033906830) (lf 927837185984806956) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8523735119) (lf 9371927887421373104206) (lf 8523735119) (lf 8523735119))) (node (node (lf 84023517546408279848181766) (lf 95666571690012) (lf 8191020979543525720078) (lf 84023517546408279848181766)) (node (lf 31339772813337) (lf 1135033558995271782) (lf 8117396151526836600880) (lf 31339772813337)) (node (lf 9076798001593970114710) (lf 6862999539014284247086) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783975) (lf 1022399588314824718) (lf 17114783975) (lf 17114783975))) (node (node (lf 85837127663781805736280076) (lf 95666571690028) (lf 5903651739295679725588) (lf 85837127663781805736280076)) (node (lf 1548465) (lf 963870381587218460) (lf 1548465) (lf 1548465)) (node (lf 69825364451407) (lf 8412634130898297126964) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326217) (lf 1130493677161185312) (lf 3326217) (lf 3326217)))) (node (node (node (lf 598023) (lf 3391803) (lf 1022439174357893188) (lf 598023)) (node (lf 1400875) (lf 1035926879268028468) (lf 8117396137233185439766) (lf 1400875)) (node (lf 42336231399437) (lf 981884780365135902) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638241481) (lf 9150548933142830039098) (lf 15638241481) (lf 15638241481))) (node (node (lf 7600842263877932630150) (lf 3342697) (lf 8559982881516640485388) (lf 7600842263877932630150)) (node (lf 33538930286629) (lf 1144026463994478597) (lf 6936804522011184791584) (lf 33538930286629)) (node (lf 14698569923) (lf 1135006070465789996) (lf 14698569923) (lf 14698569923)) (node (lf 15906709681) (lf 9298194958719975735382) (lf 15906709681) (lf 15906709681))) (node (node (lf 5972959257) (lf 117656804573212) (lf 6493947546356924235790) (lf 5972959257)) (node (lf 16711622837) (lf 112155286552604) (lf 8117540271112959230008) (lf 16711622837)) (node (lf 104576584825608357357961290) (lf 8412553062806469427246) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 136904835801273) (lf 1022438071222370318) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10551960965571011592206) (lf 117656804573228) (lf 7969714097152671875092) (lf 10551960965571011592206)) (node (lf 14161600707) (lf 981896874993221660) (lf 14161600707) (lf 14161600707)) (node (lf 1144036915530088654) (lf 9150611980239078457396) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3326229) (lf 1044959918857977888) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1187973) (lf 3293511) (lf 5460875833932270125068) (lf 1187973)) (node (lf 90673421238059478307651596) (lf 1035927976698888197) (lf 6493974574551758274586) (lf 90673421238059478307651596)) (node (lf 13758931085) (lf 1026932871938015262) (lf 13758931085) (lf 13758931085)) (node (lf 1958125) (lf 9372062984415078187066) (lf 1958125) (lf 1958125))) (node (node (lf 1187981) (lf 3375485) (lf 6494001588452941152268) (lf 1187981)) (node (lf 101716973625493) (lf 1026938371845161046) (lf 8117459193125526880288) (lf 101716973625493)) (node (lf 120960776175764) (lf 1116994970222805036) (lf 120960776175764) (lf 120960776175764)) (node (lf 2056439) (lf 9372063007504822370404) (lf 2056439) (lf 2056439))) (node (node (lf 50031738724379) (lf 138547525812252) (lf 8560009904213916385294) (lf 50031738724379)) (node (lf 12550824107) (lf 119852807585820) (lf 12550824107) (lf 12550824107)) (node (lf 9224362949183415074970) (lf 9298122879135705120814) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 8389566525) (lf 1022405086409916438) (lf 8389566525) (lf 8389566525))) (node (node (lf 8338730055520019054755) (lf 138547525812268) (lf 8117396136133673811988) (lf 8338730055520019054755)) (node (lf 56630687948871) (lf 1026940568519524380) (lf 56630687948871) (lf 56630687948871)) (node (lf 1876195) (lf 9297996782744185028662) (lf 1876195) (lf 1876195)) (node (lf 3522847) (lf 1022418281623388198) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 155655) (lf 3178789) (lf 1022424878693253158) (lf 155655)) (node (lf 88253503491431971867082756) (lf 810743599364210734) (lf 8191201126827155750932) (lf 88253503491431971867082756)) (node (lf 98531217821735768159698950) (lf 1035953265466703900) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731139018789) (lf 8412634131997808754742) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1384593) (lf 3457357) (lf 6124958620587021942796) (lf 1384593)) (node (lf 61026184060943) (lf 1135007169977434117) (lf 7969714100451206758426) (lf 61026184060943)) (node (lf 121509793800333) (lf 963883575726948382) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958115) (lf 8043744298613848326220) (lf 1958115) (lf 1958115))) (node (node (lf 1543675923) (lf 3506557) (lf 6936768482219049484300) (lf 1543675923)) (node (lf 846776247694688404) (lf 1144031962022789206) (lf 8191345248612301635616) (lf 846776247694688404)) (node (lf 47834326425623) (lf 981896874993221676) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056403) (lf 9372081032898448162936) (lf 2056403) (lf 2056403))) (node (node (lf 102264984453258) (lf 8925839390) (lf 6936723447322287325198) (lf 102264984453258)) (node (lf 33539064504365) (lf 139646432804892) (lf 33539064504365) (lf 33539064504365)) (node (lf 6241869853) (lf 9371972905825460846638) (lf 6241869853) (lf 6241869853)) (node (lf 139105000063164) (lf 846759199962005526) (lf 139105000063164) (lf 139105000063164)))) (node (node (node (lf 1204363) (lf 3522861) (lf 1130525564072607792) (lf 1204363)) (node (lf 127005875364007) (lf 1035923580867362862) (lf 8559982887014198624278) (lf 127005875364007)) (node (lf 7047159881) (lf 125351036813342) (lf 7047159881) (lf 7047159881)) (node (lf 108202919607636519910162470) (lf 8486529194683838267446) (lf 108202919607636519910162470) (lf 108202919607636519910162470))) (node (node (lf 13624270987) (lf 3342681) (lf 7305577262904345001996) (lf 13624270987)) (node (lf 16040452239) (lf 1026922978548154426) (lf 8117414153830718210074) (lf 16040452239)) (node (lf 13893165199) (lf 1117018059967332382) (lf 13893165199) (lf 13893165199)) (node (lf 7315497005) (lf 9298276018015710412876) (lf 7315497005) (lf 7315497005))) (node (node (lf 10182836929063844724740) (lf 112159246352389) (lf 8191327223218675843084) (lf 10182836929063844724740)) (node (lf 135802102669463) (lf 1117018060974129252) (lf 8191345250811324891172) (lf 135802102669463)) (node (lf 122609976631447) (lf 1117012562409111596) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121147447) (lf 846753702403866636) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143888187405) (lf 126450682544133) (lf 8191345238716696985614) (lf 18143888187405)) (node (lf 1532087) (lf 927840484519739420) (lf 1532087) (lf 1532087)) (node (lf 8523604059) (lf 7527109350565335220276) (lf 8523604059) (lf 8523604059)) (node (lf 3326211) (lf 846761398985261082) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1105927) (lf 3424567) (lf 1022435875286089788) (lf 1105927)) (node (lf 7046897705) (lf 918833289090400308) (lf 6936723451720333836310) (lf 7046897705)) (node (lf 13758980291) (lf 918833285130780702) (lf 13758980291) (lf 13758980291)) (node (lf 13282128667113555558440) (lf 9298077849736501100602) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 112159850864772) (lf 3539301) (lf 8559964867118130970636) (lf 112159850864772)) (node (lf 12282405043) (lf 981896874993221639) (lf 8191093047033168429088) (lf 12282405043)) (node (lf 1679505) (lf 1116988373152940076) (lf 1679505) (lf 1679505)) (node (lf 1958095) (lf 9150621001731984375886) (lf 1958095) (lf 1958095))) (node (node (lf 963870386017198214) (lf 100064484048924) (lf 6789077437138304417806) (lf 963870386017198214)) (node (lf 11511308765289616048152) (lf 1135043454599921784) (lf 7305793455477668479024) (lf 11511308765289616048152)) (node (lf 12691900403601495359512) (lf 6863008546213539004462) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16577650871) (lf 1022407284896333838) (lf 16577650871) (lf 16577650871))) (node (node (lf 52229017165851) (lf 100064484048940) (lf 7305604288900155785236) (lf 52229017165851)) (node (lf 12685090993) (lf 1135007169977434140) (lf 12685090993) (lf 12685090993)) (node (lf 69825364418591) (lf 8043708256622689763380) (lf 69825364418591) (lf 69825364418591)) (node (lf 3293453) (lf 846764697520144416) (lf 3293453) (lf 3293453)))) (node (node (node (lf 335889) (lf 3309885) (lf 1022439174492110918) (lf 335889)) (node (lf 12550791339) (lf 1144013269854748677) (lf 8117414151631694954518) (lf 12550791339)) (node (lf 12249124504285601153036) (lf 918836583665713182) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16712016041) (lf 9150566947541339553850) (lf 16712016041) (lf 16712016041))) (node (node (lf 2214731791) (lf 3539307) (lf 6936696424625011425292) (lf 2214731791)) (node (lf 93091568025198314593337380) (lf 1026933973664432206) (lf 7231970441589584003104) (lf 93091568025198314593337380)) (node (lf 14832787653) (lf 981884780365135916) (lf 14832787653) (lf 14832787653)) (node (lf 958563) (lf 9150612001129799385178) (lf 958563) (lf 958563))) (node (node (lf 14563877015) (lf 125353251864604) (lf 8117261024846317568014) (lf 14563877015)) (node (lf 9150418326558640242840) (lf 126450682544156) (lf 8191246184813662093372) (lf 9150418326558640242840)) (node (lf 122610379350227) (lf 7600977388355065577518) (lf 122610379350227) (lf 122610379350227)) (node (lf 136904768684216) (lf 1022405086275698708) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 2214830105) (lf 125351036813317) (lf 6493992585651732906004) (lf 2214830105)) (node (lf 97926681079912863791333380) (lf 1144026463994478620) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6376071201) (lf 9371981916323250487348) (lf 6376071201) (lf 6376071201)) (node (lf 3293463) (lf 1022420480512458788) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 286739) (lf 3309861) (lf 1022439172344627238) (lf 286739)) (node (lf 810740302977712260) (lf 837765197128482862) (lf 8191327227616722354196) (lf 810740302977712260)) (node (lf 127008023109831) (lf 1117019159478976540) (lf 127008023109831) (lf 127008023109831)) (node (lf 107598678076771388835266596) (lf 9150512902146787754038) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1646761) (lf 3440975) (lf 7969633027961332547596) (lf 1646761)) (node (lf 11142328842871013425166) (lf 1144014369970962486) (lf 6936714446720102334490) (lf 11142328842871013425166)) (node (lf 1695823) (lf 1135020364117164062) (lf 1695823) (lf 1695823)) (node (lf 1859787) (lf 9298122895628379537484) (lf 1859787) (lf 1859787))) (node (node (lf 10403094675) (lf 3408255) (lf 6936804511016068513804) (lf 10403094675)) (node (lf 31339772698647) (lf 1035947767908483077) (lf 7305658340891777351716) (lf 31339772698647)) (node (lf 103367511432038939215052822) (lf 1135019264605519916) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1728691) (lf 1130484879725854732) (lf 1728691) (lf 1728691))) (node (node (lf 981886983751221386) (lf 98965106622494) (lf 8191147080333092323342) (lf 981886983751221386)) (node (lf 68723570860077) (lf 918829986595848220) (lf 68723570860077) (lf 68723570860077)) (node (lf 8389369933) (lf 9298276001523035996206) (lf 8389369933) (lf 8389369933)) (node (lf 14093884496544902529118) (lf 1022425977131155478) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1597587) (lf 3506479) (lf 1022424879901212728) (lf 1597587)) (node (lf 8486322024707362447494) (lf 1135002772535476270) (lf 6789122477532624715798) (lf 8486322024707362447494)) (node (lf 15638012103) (lf 819750793317302302) (lf 15638012103) (lf 15638012103)) (node (lf 135805324288167) (lf 9150620988537844842550) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1155085) (lf 3473755) (lf 8559955859918876213260) (lf 1155085)) (node (lf 11215841098488869093392) (lf 1116994971095728186) (lf 8117540254620284813338) (lf 11215841098488869093392)) (node (lf 122609439695047) (lf 1135033558256893982) (lf 122609439695047) (lf 122609439695047)) (node (lf 16980484325) (lf 8412679181188222074958) (lf 16980484325) (lf 16980484325))) (node (node (lf 810731505810817156) (lf 8925724700) (lf 5534689832924518449166) (lf 810731505810817156)) (node (lf 12282290327) (lf 1144039658134208517) (lf 8560118003799113007142) (lf 12282290327)) (node (lf 135804653068439) (lf 1144039658134208556) (lf 135804653068439) (lf 135804653068439)) (node (lf 7986798679) (lf 1022425976460066828) (lf 7986798679) (lf 7986798679))) (node (node (lf 51129505521677) (lf 138547391594526) (lf 6789077440436839301140) (lf 51129505521677)) (node (lf 2089143) (lf 1035926877187244060) (lf 2089143) (lf 2089143)) (node (lf 6376054815) (lf 8412553066105004310580) (lf 6376054815) (lf 6376054815)) (node (lf 3547567) (lf 972862188551864346) (lf 3547567) (lf 3547567)))) (node (node (node (lf 581639) (lf 3178809) (lf 1130524465366270012) (lf 581639)) (node (lf 15637749927) (lf 963869285364187188) (lf 8560036930209727168534) (lf 15637749927)) (node (lf 14698537163) (lf 1116991671687872542) (lf 14698537163) (lf 14698537163)) (node (lf 15638257893) (lf 8486430117691059191866) (lf 15638257893) (lf 15638257893))) (node (node (lf 43433863667727) (lf 3457383) (lf 6493947545257412608012) (lf 43433863667727)) (node (lf 12550856883) (lf 1035940073407561804) (lf 8560036935707285307424) (lf 12550856883)) (node (lf 1761491) (lf 837768490630152236) (lf 1761491) (lf 1761491)) (node (lf 16040911023) (lf 9372081009808703979598) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214797335) (lf 102263641554972) (lf 7969669057857863204878) (lf 2214797335)) (node (lf 12416639145) (lf 1144052852743716988) (lf 7231970454783723536440) (lf 12416639145)) (node (lf 136903762043033) (lf 8486322024702932336686) (lf 136903762043033) (lf 136903762043033)) (node (lf 8121131065) (lf 1022418280012775438) (lf 8121131065) (lf 8121131065))) (node (node (lf 17044242358287) (lf 102263641554988) (lf 8559982885914686996500) (lf 17044242358287)) (node (lf 103366442483872) (lf 963872580610506780) (lf 103366442483872) (lf 103366442483872)) (node (lf 140202699612367) (lf 9298122882434240004148) (lf 140202699612367) (lf 140202699612367)) (node (lf 3260687) (lf 1022425977802244128) (lf 3260687) (lf 3260687)))) (node (node (node (lf 598057) (lf 3195205) (lf 1130524467245318232) (lf 598057)) (node (lf 837765199679471754) (lf 837769595174993974) (lf 8191246163922941165590) (lf 837765199679471754)) (node (lf 14832738507) (lf 1026922976333217822) (lf 14832738507) (lf 14832738507)) (node (lf 892971) (lf 9150611983537613340730) (lf 892971) (lf 892971))) (node (node (lf 3288604689) (lf 3391859) (lf 8191075021639542636556) (lf 3288604689)) (node (lf 103916265447603) (lf 1135020364117164037) (lf 8191201133424225517600) (lf 103916265447603)) (node (lf 14832836757) (lf 1144014369366392876) (lf 14832836757) (lf 14832836757)) (node (lf 974931) (lf 9298194960918998990938) (lf 974931) (lf 974931))) (node (node (lf 12416458905) (lf 126452763508764) (lf 6789122473134578204686) (lf 12416458905)) (node (lf 11585104750433446215706) (lf 95660598984732) (lf 8191345268403510935620) (lf 11585104750433446215706)) (node (lf 121510733439131) (lf 8486421103894734667822) (lf 121510733439131) (lf 121510733439131)) (node (lf 1007707) (lf 846758100450377748) (lf 1007707) (lf 1007707))) (node (node (lf 2617548835) (lf 126452763508780) (lf 7231871355800711905300) (lf 2617548835)) (node (lf 15369543875) (lf 1144027563506122780) (lf 15369543875) (lf 15369543875)) (node (lf 761889) (lf 7527109351664846848054) (lf 761889) (lf 761889)) (node (lf 3440925) (lf 1022435873675477028) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1138821) (lf 3227943) (lf 846773493613166640) (lf 1138821)) (node (lf 1026919682362613892) (lf 963865986695086126) (lf 6125012669280108625942) (lf 1026919682362613892)) (node (lf 8486466157489772093574) (lf 1144050653250650140) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1062977070778040516) (lf 8412679167994082541622) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 1812045835) (lf 3408215) (lf 5682263784414951669772) (lf 1812045835)) (node (lf 11879702695) (lf 927843786880041018) (lf 6936768489915630878746) (lf 11879702695)) (node (lf 12322920488879339945998) (lf 1135024762163740702) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1663147) (lf 9150566957436944203852) (lf 1663147) (lf 1663147))) (node (node (lf 12013723795) (lf 3539327) (lf 7305757406889440149516) (lf 12013723795)) (node (lf 11437512780695877238806) (lf 1135026961791287386) (lf 8117360116132747804708) (lf 11437512780695877238806)) (node (lf 119311441748119) (lf 1026933971449659436) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121131061) (lf 1022401787203895308) (lf 8121131061) (lf 8121131061))) (node (node (lf 33537319477275) (lf 112155286552581) (lf 8191201123528620867598) (lf 33537319477275)) (node (lf 68723570810909) (lf 1026916379263352860) (lf 68723570810909) (lf 68723570810909)) (node (lf 14832853197) (lf 7527091336166825705524) (lf 14832853197) (lf 14832853197)) (node (lf 8523849849) (lf 1130525562327777302) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 106501) (lf 3244337) (lf 1130525564609478712) (lf 106501)) (node (lf 3288670247) (lf 1144009971924451374) (lf 7969714098252183502870) (lf 3288670247)) (node (lf 1777865) (lf 963865983540641822) (lf 1777865) (lf 1777865)) (node (lf 9076870068535266394278) (lf 9372062982216054931510) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 80999653353768227677749252) (lf 3473761) (lf 6124994649384040972300) (lf 80999653353768227677749252)) (node (lf 1369121227708629008) (lf 1135009369739460666) (lf 8560280126788628873242) (lf 1369121227708629008)) (node (lf 122609439662223) (lf 810743593928343596) (lf 122609439662223) (lf 122609439662223)) (node (lf 8523735143) (lf 8412697195586731589710) (lf 8523735143) (lf 8523735143))) (node (node (lf 84022336846697872777953286) (lf 2953019399) (lf 6789068429939049660430) (lf 84022336846697872777953286)) (node (lf 9076626847213796245654) (lf 1117019160485757030) (lf 8560136018197622521894) (lf 9076626847213796245654)) (node (lf 9076798002144061571222) (lf 1135043453861691436) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130791) (lf 1022439170599796748) (lf 16712130791) (lf 16712130791))) (node (node (lf 51131384569877) (lf 139647037456414) (lf 8117243013746342936596) (lf 51131384569877)) (node (lf 17114259631) (lf 837769590141796380) (lf 17114259631) (lf 17114259631)) (node (lf 52232909938767) (lf 7600977391653600460852) (lf 52232909938767) (lf 52232909938767)) (node (lf 3227913) (lf 1022439171539320858) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1630343) (lf 3309881) (lf 1022425980218163268) (lf 1630343)) (node (lf 12416589993) (lf 1026919677798285317) (lf 6936804516513626652694) (lf 12416589993)) (node (lf 8043708269824413548682) (lf 918834384642424862) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15638257833) (lf 8043744288718243676218) (lf 15638257833) (lf 15638257833))) (node (node (lf 113811198697611) (lf 3211625) (lf 7969687071156861091852) (lf 113811198697611)) (node (lf 12550824083) (lf 1135019264605519877) (lf 8117360113933724549152) (lf 12550824083)) (node (lf 14698602707) (lf 981883680853491756) (lf 14698602707) (lf 14698602707)) (node (lf 16040927409) (lf 9371927891819419615318) (lf 16040927409) (lf 16040927409))) (node (node (lf 3825410069) (lf 113258623778844) (lf 5903651735997144842254) (lf 3825410069)) (node (lf 136901614297241) (lf 98959536406556) (lf 8191201146618365050936) (lf 136901614297241)) (node (lf 1794139) (lf 7600896323561772761134) (lf 1794139) (lf 1794139)) (node (lf 66527500640313) (lf 1022424877082640398) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10551960966121102983190) (lf 113258623778860) (lf 6789122476433113088020) (lf 10551960966121102983190)) (node (lf 13356277955) (lf 1135009369000722460) (lf 13356277955) (lf 13356277955)) (node (lf 139652943790294) (lf 9150566944242804670516) (lf 139652943790294) (lf 139652943790294)) (node (lf 3227925) (lf 1130524463487221792) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1253511) (lf 3211591) (lf 1022439175968505948) (lf 1253511)) (node (lf 59926672416781) (lf 981884783251111990) (lf 8560289131788860375062) (lf 59926672416781)) (node (lf 121509793849485) (lf 1144016568389681182) (lf 121509793849485) (lf 121509793849485)) (node (lf 811051) (lf 9298194943326812946490) (lf 811051) (lf 811051))) (node (node (lf 1187983) (lf 3449251) (lf 6936714439023520940044) (lf 1187983)) (node (lf 103915996995733) (lf 1144027564110495822) (lf 8117450185926272122912) (lf 103915996995733)) (node (lf 120960776290452) (lf 981886979388424236) (lf 120960776290452) (lf 120960776290452)) (node (lf 811059) (lf 9150621013826612281444) (lf 811059) (lf 811059))) (node (node (lf 1269787) (lf 138546786828293) (lf 7969714093854136991758) (lf 1269787)) (node (lf 12685107371) (lf 112155286667292) (lf 8560289168072744091736) (lf 12685107371)) (node (lf 9224371956933029675210) (lf 9298086850338686091310) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056411) (lf 1022439171136667668) (lf 2056411) (lf 2056411))) (node (node (lf 11476983971) (lf 136348502523948) (lf 8191147083631627206676) (lf 11476983971)) (node (lf 8412634141899923931268) (lf 1117010363385823260) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 843875) (lf 8412553067204515938358) (lf 843875) (lf 843875)) (node (lf 3408159) (lf 1044959919126413348) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138823) (lf 3375405) (lf 1022435874480783408) (lf 1138823)) (node (lf 88858040197222780681601030) (lf 1026916381478387758) (lf 7231817313704694988822) (lf 88858040197222780681601030)) (node (lf 5973286983) (lf 102258474057758) (lf 5973286983) (lf 5973286983)) (node (lf 1892455) (lf 9371909859828724056118) (lf 1892455) (lf 1892455))) (node (node (lf 11476770955) (lf 3539287) (lf 6493920523659648335884) (lf 11476770955)) (node (lf 11745452199) (lf 981886979388424197) (lf 7969822186842263846938) (lf 11745452199)) (node (lf 14966972619) (lf 1117012562409111582) (lf 14966972619) (lf 14966972619)) (node (lf 7315693645) (lf 9298185946023162839116) (lf 7315693645) (lf 7315693645))) (node (node (lf 7748434236364146507923) (lf 3342721) (lf 8117450174931155845132) (lf 7748434236364146507923)) (node (lf 12416639127) (lf 1035953265466703877) (lf 7969840206738331500580) (lf 12416639127)) (node (lf 135804250415303) (lf 1026938369496236076) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023543) (lf 1130494775330652172) (lf 2023543) (lf 2023543))) (node (node (lf 51129237069845) (lf 119855693643806) (lf 8191246159524894654478) (lf 51129237069845)) (node (lf 16980091067) (lf 1144009971319816220) (lf 16980091067) (lf 16980091067)) (node (lf 138553297944780) (lf 8486322028001467220020) (lf 138553297944780) (lf 138553297944780)) (node (lf 211114689265784) (lf 1022407285701640218) (lf 211114689265784) (lf 211114689265784)))) (node (node (node (lf 1155205) (lf 3375413) (lf 891816086956720188) (lf 1155205)) (node (lf 3825541157) (lf 837768495663366196) (lf 6125057705276382412822) (lf 3825541157)) (node (lf 5302231115) (lf 1116988373152940062) (lf 5302231115) (lf 5302231115)) (node (lf 1908841) (lf 8043699252721969889338) (lf 1908841) (lf 1908841))) (node (node (lf 81000834017453136398098436) (lf 3391845) (lf 7231799293808627335180) (lf 81000834017453136398098436)) (node (lf 1466419) (lf 927853682350473292) (lf 6789140497428692369440) (lf 1466419)) (node (lf 1695949) (lf 963865983540641836) (lf 1695949) (lf 1695949)) (node (lf 8523735087) (lf 8486529207877977800782) (lf 8523735087) (lf 8523735087))) (node (node (lf 118209782145171) (lf 98964972404764) (lf 5682272792713718054926) (lf 118209782145171)) (node (lf 66524279136309) (lf 1144040757645852677) (lf 8560118009296671146032) (lf 66524279136309)) (node (lf 1777753) (lf 8486313017503677579310) (lf 1777753) (lf 1777753)) (node (lf 17114783959) (lf 1022401787338113038) (lf 17114783959) (lf 17114783959))) (node (node (lf 85837127663780156267462668) (lf 98959536521221) (lf 6125012668180596998164) (lf 85837127663780156267462668)) (node (lf 1548449) (lf 981884780365135900) (lf 1548449) (lf 1548449)) (node (lf 52232909873183) (lf 8486421107193269551156) (lf 52232909873183) (lf 52232909873183)) (node (lf 3178765) (lf 1022408385615937568) (lf 3178765) (lf 3178765)))) (node (node (node (lf 204805) (lf 3440955) (lf 1130525565414785092) (lf 204805)) (node (lf 3154485291) (lf 1116991672560844852) (lf 8191183113528157863958) (lf 3154485291)) (node (lf 51132458688525) (lf 1026920777309929502) (lf 51132458688525) (lf 51132458688525)) (node (lf 15638241449) (lf 9298122885732774887482) (lf 15638241449) (lf 15638241449))) (node (node (lf 927837190414786694) (lf 3359083) (lf 6051252709085342334988) (lf 927837190414786694)) (node (lf 33538930286613) (lf 1144026464464650316) (lf 7969822190140798730272) (lf 33538930286613)) (node (lf 14698569875) (lf 1144013269854748716) (lf 14698569875) (lf 14698569875)) (node (lf 1941681) (lf 9298276023513268551766) (lf 1941681) (lf 1941681))) (node (node (lf 5973155865) (lf 119852807454725) (lf 6789095451536813932558) (lf 5973155865)) (node (lf 136901614280873) (lf 113254932398108) (lf 8191327247407931654200) (lf 136901614280873)) (node (lf 104576584825608357357961242) (lf 8486340039101441851438) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905708339416) (lf 1022439170734014478) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 1318945) (lf 119852807585797) (lf 8117288049742616723476) (lf 1318945)) (node (lf 8338874188302428700867) (lf 1026932871938015260) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6376104025) (lf 9298185932829023305780) (lf 6376104025) (lf 6376104025)) (node (lf 3162391) (lf 1022408385884373028) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1253509) (lf 3342663) (lf 5534662810227242549260) (lf 1253509)) (node (lf 90673421238057828838834188) (lf 1035927978779656246) (lf 6789122479731647971354) (lf 90673421238057828838834188)) (node (lf 15906611405) (lf 1035940071326973982) (lf 15906611405) (lf 15906611405)) (node (lf 1941731) (lf 9372080998813587701818) (lf 1941731) (lf 1941731))) (node (node (lf 11879587985) (lf 3391869) (lf 6936723446222775697420) (lf 11879587985)) (node (lf 103915996881045) (lf 1035945571099918422) (lf 8560181050895361425440) (lf 103915996881045)) (node (lf 1761367) (lf 1135009369000722476) (lf 1761367) (lf 1761367)) (node (lf 2023651) (lf 9372081021903331885156) (lf 2023651) (lf 2023651))) (node (node (lf 50031738740763) (lf 139646903238684) (lf 6125057700878335901710) (lf 50031738740763)) (node (lf 12550824091) (lf 125351036813340) (lf 12550824091) (lf 12550824091)) (node (lf 9224371956382669815962) (lf 8412697177994545545262) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389369917) (lf 1022408384944848918) (lf 8389369917) (lf 8389369917))) (node (node (lf 1351717) (lf 139646432804869) (lf 8191183112428646236180) (lf 1351717)) (node (lf 98530627489893313900199942) (lf 1035947767908483100) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892579) (lf 9371783759039157452854) (lf 1892579) (lf 1892579)) (node (lf 3211553) (lf 1130504672680280102) (lf 3211553) (lf 3211553)))))))
set_option maxRecDepth 524288 in
private def p39366 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2eb2a5bd4af296d532e1ca8cf8a9871b841e754b786ca1bf43b087630dc205c41e754af8dfa0eec3b1855329860eeca5b8ec5295d532615e94c89d8b1bf43b086650cce1d8c3bb87752996040426187991dd63b142d28fdb299b152c2e954cb8eea53263cc94b8a98f012c3f08138a98b169c76854c38dfa0eec3b086650cce1d8ca5b94af070a1ddc3ba87790f323bac73985850bd2154ca5c84c3098e3b1475084430d464f5c0bf8caaa9832c345858090a97f4e6c42254bd878e1b8aa5dc7cd101723d440554b996622ccc04854b78dfa1a2432d86e3296b0f1c3b054b381ee0242a58c173012152be60594ad19521ddc77487791ce205f40f283bf1f3952b63bb8779031506362a5853683170634013818aa95716f475954a9857a0aec04854a784c20e3c1b754a586de527c2b254a385ae0b5422354a18ede0b140bf93a50abe527e432886b11651fe624c888f112223dc47588990ff2143c2f881daa8ff1ccca3f54258eee5092a4ec8f7113137766ee94631b614dfe268937ea7774eeca2a48939176224a6eecddd0d5637a2a4dc17304ae52660818090a7a31dc40be858b27a1525e43588649bbb377466d549587623502a49c849275723ac4674ddd8ee20e3c9d5890d11fa1a6c35686a91b82377438c858f0f0150ae33d942b10c14eae1c7885b292637ac62793ab1761524e130948b29230ebc6d0548f881e18d2a46d3bf11f9522e16294898ee20daaa43c4cd0b461572a42c77102fe16a42b05483a87e1a62a17c5f7285d5206347870b0af951fe09a8316a8fb0ff4311547b8b221a9c05a93b8a8f310d4048545591562384a2a5389889213442cb857ca70b1de49c2838327120b5416b94488fd723e43f5480390061ee63dc8070a70b1de434b826b04da4e12a3bc8f510a551d64708901111922964528857916a215aa39c4cd0a1951c60fb86988f631ec440f546f91c619eaa2fc6c50f2923fe227945e88971de438782d505ae112c2bf47a98f5223faa36c2670d3151ae38784f6915324344545463a8d6518c3bc853aa8d70e7ca3153b58ef2061422a93b528d31de413681850705519e044808d03d551962079380a8c737a41d587991bd51eb63d688b8a82b01c4a0a8346a8c304540a4453b8d561e1a269c4d309aa00ca29ac53b0e0214d2a2fc6c70d311136228844d006551762fb8628a8b71cfc3ca5459849e092430c543b8d5650eaa2bc5ff0c0608aaa2ac55d0dea19eaa29c4672846220437a88df8f62237c33d54518b1a2ec2a27c88911762092a26c3bd0dc522c63d688b0a8972404455544988aa112aa23c0ab0306112e2298032888f112c2238032a88b4eec4555443805e0622a20d433122150fe3008603006550f64758886a8771de41cf8786a8731ac434c48318bee19ec47087a91052232c48782910c52124c3c747ab8bee217443087a90f5620a446588e3052218a4248867a8f5f1ebc41854378c4a50d6415943391ee2332a18c26305154e3e9c7867aa85f0ff4314542d8f1e506c145542b91d6238aa14c2910cf2125aa13c263058a0dcaa12c5990f09508e2ae846711522434440542189ae14f2a0fc8a9121a23f2a0ec8eb1059506e41688eb122550661a2941780e2505642a87b991d21ee2a09c3d708255046021824903e2084aa07c05504960a5c114411381d607a2088c11302221c42a06c1410e8e050aa05c041058e0b4c09753818e8a4e02a04c7030e1e14ca289c5130a361c42a03c055049e02442a983310c5e1d22a02c04102d60242a01c631085e4faaa00c1f104214ffe12a8668a5ff015c1ed844508214be69ff92ff083a4be29ffc421084a4bca257c4af07b610429fec42b0946105a9fdc17308764fda9fcc237047a4aea9f5c05527d54fde02a824d01214fd6087812ea7e7061c0c4838127e315d434c53ef821e05ac09753ed88921a629f5c22d006210529f4c52b0a4a1c429f3c057085e02429f2c5ff0eea1cf438853e3821e0bf409740c1807e0302404c8fb10114f7e02a93dea7c3092402a81f104594f7614b93dca7bf08b400d8090a7bb0154125822e90eb23e443a53db86e607749ecc85d12021fda9ebc76b27aa15841b688a90dd61ec447e8780a7ab1dac42d88630f621eb447e88b10abe1584374866d0f014f4e06781d8a79f1dc4220817d279e1ec442d88a927a30dc437c8562a79f220423353cd8ee61abc3c353cb86c60d9404853c98eda1cb43c753c788720242335c66b0f0223f43d8885b11da0dac33b86fa8cd719ac33786fb06d623c447b885ea78b1db49d5939d0f1d2216410888527874e6433c8468a7831b4c25e53bf921a216a9dec77709a215da9ddc7a9121d4ee621f8466a76f1ce43b153b58e1e15fa9c1d3830afd4e663539398a72b17d438e86a127294ece1648306a76317f430b53af8e8e1c429d6c777089215f29d5c76d02f20e34130836ea7530d7418153a788661d7a9d2c17f06e54e8e3bb84d70b96113c2bb53a18eee135c2e5844f0afd4e7e2fe83f50c394e76487939b920221729ccc0b504fd4e5e161836aa72b08143075393889e135c2bf53918cf6243c9c7c90111c14e361628370a7171dbc0bf836e9217243448553898afa1c3c1c15387816a06f29c2c57d2707137426f8032a70317fc36782270c794dfe2cc8576a6fb16ac21f83fd09294dee1318261198d) (ReplayFast.packedGroup 6 0x12342c08f970eea3e0434e804100861c247e98fe986ba0c127cbcb17169e2ad459d89fb15e2098439486b70d42169c22194551202243c3c748e38ca617d43bb87750ed21de47cb869f1fd22c5c5a78ab5167627ec22082610d6e19ec47188eb115e11042c19485135d3fc62a585329fd31a7c0208043008a18fc3ba87090e0e13ec27c85810eba0c147c08fd38e3217d43ba87691eaa0e5410287811d86182a7dec8eb11853e5e56f879915b13e063cc8a009eab1e645344f4b86a60c12311c6b70c451ede47a87b700e13b0e46088f712053ab60b280909bb3154c3b14297852e08aa48dc35701211f7e47c87de91df4eac457468982de4f7a141c90111de1bea0c8ca2103223b1476186fd0ef21b84141876312363ab41ae83bb0d1237644e78395148137661c5838f13891a2638380530dfa015c29c868900aa1a5402882a920923d54802901b208637647c54ead8dfa4f2c3b14dd9850a141450c47d591f61f5248dcec314423b140c882830202131c48d85ef0bd63f4a48dc91b20de17c47eb491b8eee167a429ccdf0fa30e2c680455b8f821ed2141c6e10ca6199c302874b0eba0a0c07e810101ee130c263854b01c601d43bb87750ba6105c48d8f39206e409c8348fdb1ec200dc04a8243009e056c2ad8f9703921f44140828510a640423e8c2b501a220ec45a87d090a7013c117822b061600c4a0c83f7083a417a2adc0750ab60a041429011065e08ba2adc24301c6021403a82b5106e23d442983450616051a141c75d0dc2194c333863f05050c361878a0a85071c6434e85f50eea1da438486fd0d2a1a242a585530122014c02880551d5a0aa419b8dd91f7a3f0435d8731043a18947a58fff1ff63e0446588cd05060c3448088f711c223bc488867b0df613342ad878f16113f063cc8b429f7b1e645474ead8eee1dd43cc8b1c9bb31e6451b4b19820e04e2532c2e119bd246e3ba891b123b168c2d285a71d69246e3bb8775100b201476b85ab1d7920162d685b11d59064676286530cce18fc5108ec328a6299437e87630d121a5438487690eea1ddc58c87070d261de440283ad1bb20aa41168031005200b448e84130322176448d8f1f82ce05026ecc6fd1bb21d8a6f2c2b5068a34cea3b8836900b1bf43b186890d2a1c243b487750eee2c6469988051bb303dc2a980909a6717d46c98d831b16169c35b87290f1e244c47588cf0a96154c6be809128fa130c6bb48058dfa1d8c34486950e121da43ba8777163234cc4028dd90aa602442618de5050a53348134de58eee1dd4a668f609bb31bf43b18d330eea1c243bc854b2956130c0488167066e0ee2699c7770eea1c1c37e86930d121de4117832f045600c4014802d032224742ec84131237246c29e94aa923b130c048854f0bae105425e491b8eee1dd438386fd0bb2104c7b08f971f7214f483481cf192e32bc1fe8c8e900b1bf43b186890d2a1c243b487750eee2c643a58fff1ff63d2c121828701d234cc3cf891b123a23a445a8839100a0adc2a9809101fa040426184c71e3e3f047678eab02b6033c05a81129a6717d43bb87691a663bbc3948625119a23dc488878f0b5a152c76a4d338eee1dd42d390110aa6024426194cc963317d4029805100aa2c645a88b3d05520cdc35b872914662a2c10e85a729961892532cec50eba194c333863f14423b0c1ae836506a6181410b8a65012204046994a658ef22adc4fe8fe914c934ce30282170bea1dd43b487070dfa024426184c720e6105c6ec8ff1026234cc7de8ded296e3792699cd33296e34ea6ecc7770eea37647de8d291a7616f468d4fbd9fd23ef26ecc7770eea37b46ec85bd1b9541ce38386fd20e604c47f885a10a6652aa7f8c3390eea1da43bc94d90d423ef47f48ded1bca1ca49dd4fe9870e08141dd8fe89f7b1de46d982051fe217c47de54db8e521cc471c53bba9b609843ba876927760c4c422884d120221ac42e891706d60e1c6f686b70f1d4eee3bb87750ed2389471c8e090d6e1e3c2c184412775536e16182c51b45536667f8d3319da34ec39682c50d6e1e3c18994d79222535647b8846a0e71ddc3ba87070dfa535429c85d320e617c47ed54d58e0e1bf42d085372955534e38e94cf91ee23c437d48a191ea22823e4c8f90f9152ae3bb877529563bd476785b71dc552aea6794ab1da9533e2dc85c31d7552de39486b70a7252dc29b54cba8821e3aa5bc5a107f21e3ca208622a95f4eac43054538dc23b123e0c8fb0f814f7e07f80909d8b1a2476286e29dd30e3c1c589c09d8b1bf41e0876094433b0c38286fd0d1252dc510865b0dc6185c3b0861904ae040c02280910046095c1ae820e94433b0c3448ec51442095c33386e29d871bf474fc665165b10dc3af4a219d8a0f0476294b7295e1a243bc86e30ca61d745968a2106ba3a7ca658dae9d3f0e2ca674a218d2a1a2482483531d3e4f7c8028ec300a22c8c53d82a9043a2882761c7072796501402284f89d3f04042f88fca965b1ddc3ba87690ef23bfc7748e7116562cb477c809106ba1adc26184c71bbe3b0c74f8d2d042e169c22185830d4e09841c38fe928a609cc80d54c982020242762d4b70dfa1d8433386651d8a53245958b2d295153263ba94c89d8b52bca5b86fd0ec2199c33294d31d8a077c1e754d396562cb404894d182020f3aa67cddf0722)) (q (ReplayFast.packedGroup 6 0x1dac02080450bea20c45078a2504c20dac398885b10be243447b88fd11e25332418c19110ba410c492883f0c5208142fa801b002e1a9438d807301020c2c11492bb0ed601f401f801d00860114041825f128e4e4c42d890d117a207c47e94550c1e09fc3c0868b0d8a1b1c2c0846101ba104c2468acf157e20c456f4947840a4aec42e892500862aac10e83a5261918a6022876913d226ec3148f80908f0874312462980e6020400d830b04524aec821807d002e1cd4a2f80d90d3a0b043b5862904c64e4c42f88f7108e27bc4c3821d0e621aec3d5947f13ae17444ed46298616006403f807302821a7438d876b00862aac4c9821d0e621aec8bf8629129a164c3c049259dd228fc1ca89cc907f410c4a3883f14720ebc7aa483f8d4a1dac0228769006a1d2c38d90f314de29e44928a0904c60b0c9c985f5040a216c48688bd103e20fc305860f04f60b9c1758245084a0ab4a6cc157283143ce02287690e760ebc3cc90f28f631ec442d50f3966208148794947a0861e644a38a69075e28e24a3c76b008a1da438d8a01075e29bc53c8a0927261a7442d890d11fa251c3c05043a0860b2444354cd8f021bec2c084cb09f5410e02287690102006c03983a704524aec1d5879929993ffe2fa90428c530b042fa8905120623ac47b88cf108e18a4312831107f218fc30382e11ffd533600c807f00e6050400b807d01b2020400d8229008628d45348b31151a26d45008b41072a081410e917ea57717fc987517fa61a48fc8bf83bf03924aeaa65c65311c552ae57891c4a8ab17d445e881f0c1609eca29c63f05561b8aa1bd31b24820c3c986482391d6208a9efc19b1f354eee36386e2a72f49f48ea819b21c5251e2c98946a727098c9cb51d3a4f643840cd91d2a61f194c39b88b8a41b47bc10c920985560a2a8f7c65323cb1b0c37150f38d3a17d438d876b146a2aec13182c306d6216c4869043917a20fc30582e70c7e406e19c87609fd313342dc855e912323ac4484af19442439c0cd92809443064c0d390d28a2b145438848878082010c7f4485d910e18fc0228769165601040218a2110ba27ec578901b23ca298a80dc6a10bea1c7480d485d9442221c3298b3b0c7e01143b48b2b0bea01040218a2f0d7621748218a890e62087431288c9121a22f487991e586ba0efc18450f38c7e01143b48b2b0bea298c38e860b0d4227ea834c2d90e21410e821902714c5410e517808100e6221c329801b04562174517807d002e01cc02183c5074e0efc55a80d913f60e1c9869315050a460a42ec8870ca62cec35d863f008a1da459585f50082010c8218a890e62087431288cb120221748348a6306ba0c2418282c9070a0afc55a90738ee2098c1b54af187862bc2821c0450ed22cac1a98af18082010c1df830913f608145314a21910e194c59d863f008a1da459585f5032228844fd86a107622d3c39486b715e2298c38e82052037182c45e890d10b60eb41d48a89156a09841c3948a95e30ec45a780410032005c021835d06120e7455a8979135e061c57893c491870b9c421c8c311d6210a510c8870ca62cec020803f00e6006c0218081145e08ac8219073110e194c59d8041007e010c80d80450ed22cac38e88870c7e17d41a990f3079e27ec1c283af074e1a8412f8b4f156a182c3b682c31442231a879c71d0bea0aac4fd86a104be182c46088f7104209ec1c383a7156941ce531902720372a2410e91e521e6406c95d506f918223dc4105043910e194c59d8a2f0d7618fc0228769165617d4020804320de298c1ae902706120c145448385073a0afc398821d13f62ad4312825f0ee2410a837c0450ed22cac834c20513f5417e3129043a95e0daa578c5a10b82171c2e48b17160a4e4c5785037a83a2182813c04100863d2e1638f4aa0231aec398821d286e0a3a7cbc2051fcd221e7628043110e40442ff8b3b00e6006c0408a2f04563f7c10e8f96a023221c022876920222caa80dc1a712f1404637f876113f608141ae8a62a00b08d4809455b8ab601c27ffc041008a47bc904862124193fee486885b06d520c612f86a1040a20c27e9c20526192886a4b836a91731b0c31b4887910e2d3c39a86c50ec222de1e086e2910f288457886c70dc6221c38f87370e721cec59d8b0515121adc2d68899122623ac41686b705563b1451789fb043a097c14548998eda1e3a443c9af008a1da45958a2115e212fc3af854b160a3f4c29f8ad90d3e010444c8b1709a213ec2c0897903ca17cc45b88b911d622ec44389151ff619c49e48f969ff7119c05a89fa91331cac3b68441099a160c2ae88ad11ee226428681351f2d3f4e2d6854b160928862d88a211d8b1b2415c86e2944301143b48b2b00e6006c04089fb14422cec39b86c30c6e1d841a9822894431a8400b848f00e601f406e8a2f0036020430f822b14423b147cbc8e315113b16041801d091e01cc30f84130e52097c35e876d007e010c10e8831285a09c413990fe94430204039801b0c3e08ac041801d091e104c39486a1145e097c00b807d01ba1af43b68043070a238c544821d10621eac102948b14c60e7455a48318e521af43b6821d22fe4c3c248883091c70d4c39d87608ed317f43b448cd919a23dc44747698cb6185a0c8c191007e011476286530c7e28843bb87750ed21a4c3bc88e3097e) (q (ReplayFast.packedGroup 6 0x189e2fb862686df1dc41b746098bea1822091c0390245082601d8208841700ec10542078076081a1f3c03d07cd0f9601e83e487d300f41f440bb806e02ea05ec037017902de01b80b6817300dc05c40bf806e02fa09dc04b027504e60258138827b012c09e4137809604da093c039024d034602480d081ab012406a40d38092034a110c04d0441088e0268222843f013410f4129807204a21f5c03d07d5049601c812491931dc49c64401809e1002201c04f08050ffe02783fe880f013c2034405809e1012312c5f70c49220e4808882917f240445f47bd921a1ef245dc90d11911e9647487a4903323a440c480d91d220323e2c8e90f8921ee47488d8907323a441c47cf91d21f3a43cc8e910f5205e47a88168fc723d43f147d791ea1f5a435c8f510f12136435884c904f21ac41347fd90d61ff23fac86b0fe9227645d889c911322ec44447fb91761fea3f9c8bb0fe52306475946e908323dc420487391ee2302434c86910e5237643488dc914f21a445348db90d2247a43fc86910fd22d645a88da90cf22d4433483b916a20ea40dc8b51035203e45a880e8f4723ec3d1486f91f621ba3d0c8f90f41204e47c88128df723cc37d47bd91da1bea33dc8e70cf51eee472867a80e31ef403847b58f7601c23d9c7b500e11e9e3d98070802b1e9c00a47a58f4a00523d1c7a300292196432886b122e2262455c5c102fe0db437c876d06de19e437886731132243c48088ab0ac90dce3b8837286db1dc41b643718ee20dc23c0c76b0f0115863b785608acb1dbc2b2455d8ede15722afc76f0abd158e3b785628c1717d4305460d8bea1832307c5f50c1d4b1e02b92c69e3f014c78f48b98bfe22e20c8c773032114ee3b9853aa8bf1dd4a2f545b8eea516aa06c053281951662fe9458a827015ca09546180a65182257c057095d50061249400a7df01049f75403849e500a9fac04127e9538e04e80c084530154114422b80aa08aa116c055045908c602a8230882b015c20a441980ae1062209c0570825104602b8410882f015c20b47958eea1e52117c055045d084602182108af71ddc2bd45798eee15e22bfc7770afd15de3bb85768afb1ddc2be537f8eee4dfa3c4c7730f11031601f80c483fb180c0fe43df8c020f7a097c041025d037602880dc81c30144070463d8bfe18f20a1c0530285051602981448293014c0a4414780a6051a06fc05101bd036602880d881b7014406d40c3807e030a063c03f018d050602981408c3317f430c463b8bfe18ea31cc5ff0c7118de2ff86368c6b17fc31a420f8086083a10bc043042d084e0218212842b010c10a43f7808a0fda1c1c7790705186e2fe861a8c3b17f430e47878ee61e1a3c2c7730f0945fe028917ea7131ddc9c447698d521da2a40c7772901515e02a9456a9c30e3ca6f5475a8ea19eaa6fc17f27aa4e2a3d0c7a10029537639a8760a99b40dc148548f81b20294a2ac0a70d31514e2b5818a87bb105430083dd0e21506e85991ad0336484a9d3c711023e4dba9bcc69104da09ac38884d989b2136c019536f8d221a3c056943ea64f127c264530f8d6e18928bfc0f7094245fa963c49d07b6104a919c6ff0ebd45fe05380daa2e7014402a82a8844f17fc113930ea1e71afc2e480cf2792506c148505fa0be170c2e48c96a0bf323c2e38eb2a087196c3af4ffb8d42081413d4f818b6a169c6504f558e721b1c2ff8653291d292652480570a691e3e35d87290f1d3be62fa85f71df12b9e21f849686af1ca43958edc86ab0d5c1aa4acfa6f24c9c303936e8c2f4e9c30b4abf8e72152c3b14a5d8a9614d2524c7390a6a14dc1ee8412944b133c27c49d78326069c86c494782ce05943b1492589a21c421aac355012123c647881ab035e42b2478d211034e44aa470c73b0cce0d543b048cfa58e478417092e290bb455c841819b2265216e8b99233039e4a0a423d169227a066c849482da51248e40e7917886d7007c010818880e7010c020885d00e60ea41b58385124a18a61ae830886d701cc1d8885d008a1da41b58887057e1c3c7c0885b0d4a1c6431482610ed620b43c08ffb11f920b60208045108d18a61d483b10c510dae03983b110ba01143b4836b105a216e3cc8b30905b0ea438c86a50d920ec43b586291eaa098410282c31ff65152314c79915750dae03983b11f022172039c85d008a1da402080730036010c04090430c520d74443902706120afc381870f04520e143b092bb0c7e1dac020804510621a94416826106d6216c430890d11d623f446788f111c2287a478c8f114f22c8441fc5f7107d23c63b58041008a238638c8781108f160427d483f8d761cc4423482d8d4a1dac01f8045154e283c5378aab0bea1c6412f821d0d761cc431288c91196243448088bd11fa23844168608906327bc4e389bb139a17dc35d8731043a098c82f482d8f0219ec2c0843d08b61234549462990ba410c492876b008a1da4039801b010220fc1858229257618a45038a59147e29742fa869d04c60b141b5821d0e621aec43087ab11d620b4524462980e6020400d819110ba410c492883f061608a495d876b008a1da431486a51062287c5538b2104be4e4c2fb821d0e621aec43087ab11d62b9c416c82d119e1b1c14594530c4920c642e81912086249441f86290d4a0b0438d80730102006c18582292576) (ReplayFast.packedGroup 6 0x9ac1c1566f824659b61a0966b90ae1f6ab34c6210441599e3108221080a21fc40e56658c5a147c20a566381d600dc02581070f6659863ea965cacbf1b6c36a8698acbb069c092565b8212064c09246118d5a1842b2cc87f0fd15916b228806acaf022c2aa4d739ae616cc6b985ab186d59560428554aca704dc007821e9ae735cc2d78c34aca310bc20b54fd889253f2b27c70109ed59360b88554ac9710843db448388e2120c34c5649847e00ec02581510f71591e27187108c2318441fb564590260882b21c11b0e2159060838124ac7f0494af888eaac7b0be4097563b80da01a40378207101e1f6c3e396398246002405b563180da01a4005800f2c6158de36d861cac6b18b43345633864e0c6c3885631816e57ac092562f8212066c092562d80d201bc1428095044202ec3e08814ac57128c2968410ac530274061562781520622b12c80f0fb5588e18781ef0445588604a80d30172587e3e087caac3b025406a561b813603c406d56198e1a1bfc19b561784a2084ab0ac253042151e60229478ac271ee403887e510fe04ec00883feac23135c29b560fa3e647a413990a2ac1b1c942a185a30a15582e2c2866aac13042c09b56078132034ab02c31f028d580e3da88b50c9958062d4930eabff1c0c3878536a84710a4a1154c583de081a7bccf7905c63fda76dd4c51db557f613193d327b20dbaafdc7392bf543ce10e90f2abf71de416483830d221c429d7c779059e4ebaafcc2d7070557de07c80c6abeb058c0a355f381e6037aaf8c7d50fc157be07880c6abdb1afc44c42e990820ba2af5c7c50fb157a62208468abcb1ee4af255e791521fb2af2c8a30a8d572639d95c8abc704540a155e185820c4a9c5c2632715577e1678710abbb07fc1f0861ca7071afc9c155db8d9a1d0c2078634abb314e42a681eaabaf081438e860aabab19e41b955d3869257461638302ab9f0e2c47655bd8e7656f2ae6c3a30f0d572e131890cab930d343b155c786a62afaae2c66f0f01570e163834d060157060bf8370ab7f081417355bd86a61d8aaddc7a90f0156e622186c1093556de2209484ab6b0874a3f444d889a1a62ad9c7af0cf556c641b9477068d56be1c8817d2af556b63a18710ab5719d42ae558f8e361a94ac755a98c7e20faad3c09b006556960f2928aab470b141c8956cab431cdcacc559f8e725662a9ac71b2a69567635e93c8ab371cd4acc541f8d46507aaccc35d0ec5565e0b08140ab2b0b241c1478f8f1e510441f55938e8618daac8c731043a20fca49d4930621563e1ca8780a85b1b04a16558da93e5212ac5c261071e522a146c0cf0d820a32401c80303d15626162947eab0f0f5c27c5585819e1b0457355838df61432ac0c13528e555fe09a873328e5125e22180cf0d82125aabec2c506d955ee9ea836caaf3059c0a35577899a098ca505575849a08baab9c087011607aaab8c16f03d6021c1b35483830a060c1c09482aadf133c27b4d339a660adaab6c17906d955ae1648302aad30de40c55273a4e607248d2556782c60502ab2c7d50f65558e1618370aac309841b7555f85921c42aaec0a501c1556e13684d2aab3027c060555782de0242aaac58b0ac118ee39b863aaaa7241caa8c7f30379553e9bf86832849553639e86cb0f29552e2c1817b270d551635786510f0a1d7c27693b08c77194431d46cf9162157a31dc6350c7619f436794592a8a08a2aa4c4d109e9551e0fa820eaa8b07c430c554387ae1042aa0c59709a24acc35983f5087615540b684fa8df7227437d553f899e13d2a9ec3f709e954ee1278228aa7307e4114553782220bcc0975535872e1e02a99c3e510d201c2a98c6af0f0954be26883f10b2e13d230bc6610c2d54b62cc8788aa5722c437d55298d5e4ec2a93c0a301b154962a88762aa4704340a05521822a05940a0551f805e104aa8ec3bb0f0d546e2a5875eaa335274456551782d604baa8ad41f0ac122ae43288aaaa27028c0705511822204baa87c7b510760ad29b0c7550ea24d829bbd37726bd507ea0f8780aa1b091c11c88f8a56713442cb83f509e94a7e94f87532565542e3d187caaa130ec42ed5507827654163ef87a6aa07028c06d55018e6a1e52a7fc58308822392a7ec597277953ee2c194eaa70f07949c346b38d620fd49d8459b8d66166c3c254f784c653daa7cc39f279953de1c88781291a0dbaa7ac0f701bd53ce3598786a9e31b44a2d53778ea64ddaa77c6b30b3a1e12a76c4cd0b1253ae220855ca9d3090ca0c54e788861572a72c115028153862208560a96f1ed4a53c83b056d529626b8576a91f1a743c0548784c60dcaa3ec6d10f2951be07a80dea85b097c460542387ae1052a03d38f11954ff6458855ca7c7056ca0c53db8f421e9a9e8c39f07713ffe38e8ffe8ff316cc3fc53cf8eda52da3d5c6c10f554e9621d9406a727162c9e7538d8ee252929c1c76d28594df63b79422a64f1dc49ed466b8ed619aa987c26129c14046028948e9fd311049e84b198eee4e0a30bc5fd0c2d28862fb901093af1cbca3e491f80ae4ff2486c7712749240635c937c91f711bc99348f98bee4c3a3c7c76d0f1d23de3bb892491eb06ac4eb48f383522882476c771272523ae0258b188c4717dc311429780aa0a5a344c2570d1123a63b68fe891cf1dc4a5348e58ede521a46cc16b27c5)))) (q (q (ReplayFast.packedGroup 6 0x5eb632d97ab8d521b8abd4d67902855e9e19583330e215e962168410af4711f406157a1821a050a190c32106321c42bcfc25527cd5e762688578936f26dc4da8090af3710dc2aa564b809e592abccc01900420242bcbc017003e0242b1cc7c12c715e5623080b8af2702140448662af2359e4bb7578f893e5b7a1ecc3d907ed5e3621b84a30a321042bc5c04f07a654cab18c06f04e658c4104880b101a1f0c3ec80b700120492bc4c25b0cd15e1e0e5970a8d9b1b3431b565b82aa596abc2c2fb27dd5e0e04f80a10d315e0628e977aaeff184c1fb56cf84925b3ab03c1cf2c0d5d0e01c9742aefb0f4c3108400aef7059caf15779807e03e404844a1894212b434c54f1883a0f4c1ff83e5097321bc43b44b18ba253c214ec4b109721a6214ac295053a1a62bbbc50502715dd608482e102455dce13980baaee3021404686ad09915dbe0b3851d02855db63da976b90ae0d02bb4c81b04455d9e293811902855d9608a8f1eaec700a406c5761846a07bc105575f899e152c27c575d829a041c0e8819f2c7d5d6eaf88124800b21e43dc800507fd5d6626497578d5a123206ec0a5052a03729e3c103278d5d5601e84230f715d4e04c80d091e723cc84b819721455cfeb9f81ad032e3c5aba8c5051f3141ee83a85e720f55d3e051943eae9b014c02a9618ae975ccc7f1902d05c63db2ba4c70b07c213e2ba3c2df02ae048aba2c14d2e5f041c09b5005ae5e40147fb54c585c65312ba1c7b92e831f64092573f9f520654794573da05a06b4791573b8f721d5c42a8346ae7303acb9bc097016d585e2fe86032c2d5cd60a894b6ae675ccc7b882dd1ed15cce16f82e11fcd5cc624080c2ae5f090411d8fdeae5b00f401d8feaae575cac0d481971ec95cae7b881931f5158e63ea9638ae532f843208bdeae4f00e401e8f72ae3f5c7c79481a71ee15c7e0d4971eae4b007c03a80c2ae470bf4b6e572181360372b8fc1ad1e1940a6b8f9029046e404ab8fc24504763fe2b79c42d2de55c767e681931f595c6e04d8f42ae3341dc0cc8fb6ae2f0db40ddc1bb2e2b1fcc4315713a7ea01dcb6b570f82c25c3ab88c7c901a15c3e086812eadbb17f430196dcae1b181c7e6570b829e04e2b84c0ef296d5c1e027804b1f1d5c16013812eae071bfc38585ff0c0214e429b84a3082540e681c87510ea640c281cd0390eaa41d2b80c43b0cd15bfe1b896fd8cf2158ab70c6ff0e1a5b82b7dc5fd0c06095410956f98956586ab7bc5a3099a157ab7ac8b50f695bce2ff86010a321052b78c93f12860242b77c4792ddb10c41fb56eb861e3df2b6bc0412dad5ba623e84f4adcf243c9cd836cadcb5b9479981a71ee95b960d581af1e195b8eb718fd51e66069c0ca8f752d8a3ecab71d6e31e3206640d58f172d8a3c32b71c1af034606d47cd96c51ecd5b8609f8336adbf03f42644e9f8dfe3a7ab6ec2530425598e0aa823b2cc55b6e38e860705cd5b667e28fbb05c23d9a838d06720e214147ca56d7821e0274a1f56d59166525c1b656d38886158272bc5ad1cad22961a288a50a8d14c60b38521028914a629485310e215b46126822cad9f07c4107560d899a5832b66cfa71e4e066c0ca8f6f1f8e5b2e0b4812ead9318f4a9d8634ad8f187412a93b0a3d34a3c87b819b23d15b160b693f4ad874474991827326895b060799526ad7f1b7c36c869888971c3c22556bd8d2e09ac1368b18ad7713342b256b187565ac45cf56b9889215daacfc54b2b3d5ade2ff87432d655ad627c848709ed0e8635583a10f0d5ace2678710a83f53b42c4941e93af17dc4eb56b18f3250ec5ce56af82c6050ab56c2c10e661ef2b55c13524755aa60b28146889715fc22a844aad4f135c29956a58ae64e12aefc73b0ef2577ab51c0ed055e02dc3e08834ad431b14a2d569fa77e5222b4ec255042d5a6ea8b8762ad230e8c3c4568b886a0fdaaa2c6510ec953eea7d8b9d0e322e5cb488b9f0e262e6c39a871b17120d7432d8760a9f75a445cf94fb0cfa1abc5b78b970e2a1c745cd8b890e6a1e542d086e907460eac1d78789171a2e2c5aa85810b320984a508b94a9f753ec5cd87172a8953eea7d9545ab9a2e22a7dd691173e1e14a128b9529f62e44b4583af171553eea778b8f2d222e7c39a871d172e1ba42d294fb115e2244aa28b932d33152c8215545ad222e7c39a871d172e53bcaa28b8f12022e62b45d691173e1cd4374947d0ba216842e78b5517262e5409a850d115a5a2a286c6eb0dca1ba4a6a949d0626143419c853f0ec55a5e3ba87412d2b0b1c3885691ad221e6c5cd5691ad222e5c38e8b890f322e743559694ad231e645ce96910dca1ba43578785284a2e542d394fb116224543b484ed20861cdc5cc86b711315a563cc95cd17395a4e1309488ad235a443cc8b9cad2353bc5c7568f84c22dbab46c3f50ed15a2e2c0855d0b3a11045c7568983e208a2aadc70f2ce2556c1c15687826a0ff49314663899e1552330c6b1091a4ec407e86630cc20242a9cc83f043a234c42683168cb31964a9c863cad035a040b381431e3e145c195967cad0b199c0398090ad07194c20b5681822e0464b3e567f820207aab3ec7590e21081e1708206acf70514b3cc119022e1c42b3bc09b01e20302b3ac16102825034a058710ace7059c29081428917041c0934477891611dc34c567185aa) (q (ReplayFast.packedGroup 6 0x49ac034806f0836129c37084c924a21164be190bd2e424f1e14082b4813f027c93193c70202107ca5dd26528e305c40f553c7813e498c20f926509da499c2f792308c230714ba944a5afa604a224ec171020251e204fc3d7093a49ac21392652f1a49a404f847903db1784933409f83da487420d809f093a49ac2139265094a42f404b806d00d260c4278868923621f343eb962e894b11f4c1e449d88360f5c30884a51f163e2424e90bd01fa5e0cbd1449d88360f5c30884a503da487404f924100d201bc7c58f89012e127422c847924ce068c05c87c30f7e205c3e486892826187c318924703de088414086e124a2591c8a480f720211a2624784a3094e49a4c1d9148893b07b490e809700da01a424e848f0946129c934914903a6034c3e687d72c5e46c427984f124ce177c932462b84b24f1a24ec3d708360fdc327941283db0f5c02b804508363e2c7c4982b217a18ac8d8810f09e24994213926b094a184434484eb03da00cc055c0ab01521a620f6c3d708360fdc3029265084e49ac30884a5013e49047c58f89005207b438881fb0d321274aa184570aea14da0f6c1ed083612947c58f890c5a52ec9639471248d1a2620d83d71f123e2c2789265084e49ac30884a5021e015c022846d0d3202a401981fb09d61c4431684bf082518ae315926b084e499434484ed24cd1a26c1590bd0c5649ac21392652cca027c9208057008a01b4034806f083606d4c1b923102e260e440a983d08b260fc3e187d7024a04a400782e124ae1a249fb9251248e09ccb1886432c5a08848a482812a4d60febf980b92292024cbea583d87ae5fdc1fb583980da01a420d87c10faa0494094800905c202dc92b82730d124942c1bc62b24d6109c93283d72f1a178c9345835839a45242539502accb0f5cbc69269020248c427685e324cd18ae090862b07ae015c022841b1f163e2425296650c221a64054803304d6061aa5dc06900de106c31684130dc2123c2539251229209cc142820929765872315c3d7083611b424e80ab2a8660c422b84cf0ae213da252c62b094a104ab32c11b07ae106c7c58f89023a18b4b32942324ca4fa42f29268b0570274c14c0fd2f45591e034806f08360a1404c822101aa187c2478412ac6b0b2c019409fac6a12fc04f563587ae106cbbf98353051027e20d95432826133c3a1809f305660c429b409f8836550ca098743013e0f5c30a8057008a3e2c7c4846d07ea58d4935842724ca591c0fa8033059a504445c563587ae015c02282550c561a640f98033042604acb1a409f88360f5c30a8029013e60da30ac47b0c2a0fdac1bc0450836550ca0984cf0e8660dc29b983507ea0844a008255117160dec1b841b2a86133c1eb982b2f1a11e427b58378836550ca098743099e3e2c7c484f124ca14dc388842730560be493583f52d39027e0499837217a01b40348f8b1f12123c25284a3094e127434c9269229202a490e81d301a61f343eb809f2c5e58848d881a309e6499ac1ac3d72f1a49a4c1b90bd00ae0114036806908363e2c7c483f709e213b430a91b124ce60c424784a5094e12748a48699012a07ccc1a98390fa602a43e4921d3077074c069583189da499c1eb978d24d2106cc18583980ae01b40348f8b1f12123c25284a7093a1a648a481f3012a60d43e987c901aa034c14081d304de0e0490e583787ae106c7c58f8901fa11f41fb861509921294c19d7830185027e22c83d708365dfc935842724ca13b493384f123620fdc30a8057008a01b47c58f890fae60cc252849d0d3207ccc1a90bd01fa027c0615835836a58bc092921d020a02a4019583388b20f5c20d977f24d6109c93284ed24ce60ac9349831899260be08085e3246160b60188210b057106c1eb978d2efe60a6932842724d5609e08184c8b04b069c0d791b124ce13bc932842309e64982c11c4ab304303dc26444458d8e1114c0fc6ad0d31607658c81830065118e35184410b12118aa64c1632991606e1628317297e5222aafc7792abd0a5614a80f52021606621f8462b02f1c043b158158c0217fc38586ff0a66604e2158412acab0224b2a58118af615f426b85dab01f0b241ce93a8b01b194c3b35807b00e0762c05c0f32a05602626b85cd0aed601e3fd8914b00b00ac01784dd030e15f2c01c38906d9600607c94e2afff1b0c31a572f820e5cbabfec14d2c815fee2968142aff3059418f8140afef1aa430c566781b6036424782812ccd1b3620886cd08295fce04a97f2afeb0394883539f8d624e7abf9c0e501715fc63ec8126afdf07bc10f57ed8906030abf5c3d3083a0f92bf4c021003205b4bf3c43701215f960b481eaafc710ac2538410afc312dcb0d57df90fe01c2beec7570a8d5cc607e9730afb712ac07b80daafb303e40f557d785c20d1abeac4a701b55f4e3ed8857068d5f2e21d97caac875994388411d823a590ab1ac42f004e008400c802d0c26134c10982cd06061c443ad9634afa304ecbe7d65908055f363a28668af9705c4bbc57c9859a0c0abe3c6130cd15f160b9875d06cd12e620184b907d15f0e0cd97b6af8310bc20a57bf88761552243c0f9090e030abdec0f901855eee07c80c0af7311f426457b7812e02e2bdac25b01215ece268857caa13542406f57b1826e0d14badc8570fcd5cbe0a6975b2e5d5ebe04a80e501a5) (ReplayFast.packedGroup 6 0x60949349871839a4522c12c1cb0392465a92fd25f25c648bc0ea916ea4bf609492f81cd228d61bec3581b330db46b48f081d5226561ae877908303aa42cac34c1cd2289112eb5e844b0705619e380857e891332bc631821d188111d623a84890d31619695092e1032a444ac31c4410ac5618607d80c6b0bf194439b8636b0bb465497681c924cd4dc69b892d2a88700aca21585ba4fa06848715371a20e065494b535f87fa4dc29adc1670285496e9af925b0a124d6aa2cd45904595026a048f1f0a795b1e30e96c7041d61669d5945cb0af110433d88c1292e22bc7f45855813a0312c29c263058a0874188828b30a35074424584fac0a051c0b08302b09b07fc305584b88921ab4a41460b8d3a1c6430554498e1e0b34a24857eb093113ca41584788aa00ca26ec4dd08a615daad9c4432b660a32c22d83d2ce1610e34f85f5040a097c1c988df103e4e62a49c21d29266106320883ea41b483495d583f885e1042c03c6bf0b92033cc038898b07b00a40168188aa2b11042c49514b0771dc4220817d1182158435a85a10f2960e605a839321ed60de16183892ad95a4e16183872d2560d638e886110be3ef4420860b0ea60b9a452c15f11495a163329684800b012c00254838ef2520a9e7c5f7279d584e20f9612aed708fcbb5578b883a5e2ab37c1572cdd19663818658a6f31de49bc53878b224e1a1eec05707b94df6220937c9f17109c7c54e578b4e395ab3ac10d2ce954e63989538ad4b159cb5255af886213229bbc58d2b5d22ae2e088aaa6c34d849bb582b858a5a4ac02c6cb305558be0ab962ea993014ca64577582ae5dd2bb9c0ed2ee55df6212977caeef054cbbb578f88a66012238c4712f1d531611a94c4acbb0554b2e562181ca5882c18c1692cfd59a611d9668840f08fc10355858b665612b21c2552c8560be25594f4a58f10bc963461588621852be2c1712f355e860b097a0aeff096cbe25739886a5dfab90c1952e71275e35c89d6ac5710acb15561d81ca5872b88c251042158160b29604aa1b1ca4a86559d8b92567247cc72911f123ae0a688ea8c471ca4311429784960a5aa13c771284d236602088d8ad1303a415a971110652e36b588b8caa870924b4440dd81ea0372078c0f12e411a06214954283231a040c854138852504aa00c043280160ae39e96c8b04b07240e59192ac6b0b34b1a44978b7e125abf8c73528bd5f2e0be8560af8f13349c657a3a93e0dc2bcac65b11c51d163a2863caef30a4433c849aa963095ca58568387ee00ac061566584a2083ab30c0fd018d58de21c96372f11590e21a97c689d713ac3885613809e1414002d613000a000c3f2813aac631b0c68c562d8096054c3db561fa7620842a2ac23b0c0e07bc10442a584d20a94a2a54a7a7121762963c6310825498607b84ab2a053e2e123868982be1eda28cc0fb29c512be07a9526813f1a3434b84bc80bb027c930841d24c6015c2119265084a49ac034841b2c5a598485e805d23620104277816d24ce118437092510a320244257824f091e129c9239149050a0254bf9961f01a9146604f9261083a498c21192650d12106c02e91b102da155428c926909de60bc93344af80ae0244bac8657258d0176b168689013e498420e926308464994212926b00da01a420d94a7008609547c587ff00ba15549f38519020203dc9349231229207340f4405dac5a027c930842324ca01b40348171246207a404f9261084649940b892310a9a0214b30805d243a1074931841b306a49a425184af09925d642cb85d49f17027c930842524d6529c12a9661217a58b42119265083a498c036806908363e2c7c487c10faa0494094800905b65e541079267006207d42709642a94f490404f9261084a49aca5386e124a1529eb3090bd2c5a027c930806d00d201bc139963107c602fca5387c6acc3017490e964781fa538ab17c2e1025158b602e921d013e498421192652c5a05b40b891b1246260940d590bd2976499ab16d64700ba4874b1694e3217958b6b23982503d648c2344c09f24c21074931842324ca1094935841b0d1258bcb165647820203f49189825217958be2a79682ac5b027c930842524d6108c932875d0dc259fc1e74689813e498420e9263094649a434485e9246152ee07e84812c511a2604f92610202108ca5d41ed82e259fa02ec41b013e4984212926b083a498c211926500ba46c40b683d124d213bc0f643d189461464b41855480c71d741e7405d80ba04240bb806d00d2040407e80f7246242f45789149038a59843ff81e880bb01a420d805d2462018c3e987d90f921f141e884c908b25f0c2f790bd0902499a1e8c09f24c210749318069094e1a2404c914880c70174b2d923080bb027c930841d24c6106cb17926700ba4524253962d09921f6424090bd0336018a02ec09f24c2108c932841d24c6015c212926b00d2106c04c805d2f9642f40cd80630fa61f643e487c50d1202e422c84c880c70424036812480bb042404f9261083a498c212926b00da095412d824f04b2490492b924724a20b840f797f10132018c02e88190f9e1e941e89646ac5f027c930842324ca05c4084841d24c6015c212926b00da01a4037841b033e04943ec88390f8a58b48a480992f2a1b8485e92512ef2093c9238285056958b63e28839013e498420e9263084a))) (q (ReplayFast.packedGroup 6 0x2ab4bf887350b9e185c7278e6d2b0a10fc36085f511261eec12f8cfaa9371e641d88e7883b3076473c99871c8611042c18c710b521e6473b853b17a633ec1c2817b2a96579c2b041d9b30e390c2c181d88c2f1aa432d97ad2086185ca4d8760b30f53bc73b85850f3239e40ecc3b1075e357c6fc8bd318e216a40f2817b331222cc3fe81d903ae033c09a9986b31315842af8443099a661abdac4392f69661e72d84b11c9d66162c5937d8d4e02d49be56998e725a62bf3c7991cf1594e0b897e6831b133c0c64293849607dc14982288937224424d47e38fc6205cb295983812a0342cc0c14702821ce4b3c597f8866011402880f5296165f60b493f4b2f743940da91d6910b02d43538884b2f353f42fe95410a264acacbbd407107d644e0138085025d54ae3b794ff099a54aa445d58f072a0814c8989028b6f13342db94e68feb11040be859132ee220444588a90fea15842f481bcb2ef11040be859132ee15844599497119219bccb5597782fa16442f481bd32d61fb433793bf11915b4e0be85870b4a5b4aaf4c58b2bd165d61f0812109f565ce22088c0ac8b08d4b2258e98d4263a2c4cc70d3131634e3bc98d2b2e31dccb4a58ad884a62b2c3bc1a730ed4fb63bb93ecb2631cacc9855ad8eee56b2c73c72931cd575e35095d6b2df1aacae656678476599acb6d58d291565ae220858308cd230e35095d7040a230acb4c6ad0dc51ace32786b2b2cf0e241c68cde91e323c498391e1036a43bac85c2c532166532a15c26328566532cb2c2330441658e3458576b2c31aa4327840ab2bf561431ac89310c5102e3a186c32bb61b8c31a82bd08161322caec43709915a3e131968eb1871cf4c6153d383ca05e42d9942727b24f4a33bc8ad1166533ca4b867706e1622e131988b3299645e3529916b2b709441e75959858a070c1b95951819e16cc8bd58bf8d5e62fa30dc64f0c355c560bc99512e2a4e1acabc7b12731655604284c8b2a718fcc9a5951858a55b2ca7c43f28e912663658637318608641fc82910932224c417594d858a41caca5c3d707ed57569cd944b2ba961f635e987ca763193c23c93b09a0f16142c78d06889b1b1c2265949809a012c18b593d89ea13dc1f8993cb28f06a48db580382fa600aaead5d50ac9650e2fa869f328565161fb84fab2871dc435f82631181650638a82c5067e0814b4983873226217aaeed5dd27315116c9985bd288964fe65081351da964f60968090b277504c29c45b9a92e245c43188b1099a16e444c86710ac964e636482a8ac8b07bcb22820ab0c705f42c59862b26f1aaca125835840a1a84c1a59358d563b12c99c6bd0b7a2262c98c6bd0b862262c93c6bf324d64bec9483ceb25b443c96e8195253964ae341868b0dc55546aa88862b253021c0428366b24f1af46bb5925a81e0f3ac91c6c30c71648636483b8b23f0ae41dc591d8e8614dac8dc1610289578619f95e0b1c36384c6559198aea520ac48c26329196226131869d291956b62ff95acadfb4efc4765581858a1dbc0bf988931225bf2a8cd5192b01619e2e7844f30ce6342a46d48d2911645e1c79915ab165236a468780b1df1b0cc77591390820b9ac88c35b06b2131c048590f82de07aa174c2e9120556b626b95acb21b0e34c15590b843a217ca6a8310b21300b40c355ab920623f4a6788a92b556166b3c81489137616444d55c5a7361ea4ae29488a95f52bc41f50f384be43cac77c6a931dd641e21c84c8adfb5bf41b95473826a16ec0bd94732a32157ac82c77104c261f621f987cb207093c1175889858a05fcc4459018d421eeabdec09d2f7963fe1d193ccb1fb0814aeb884390860baab73c6bd02f21724b738898b1f75c540df58f98d6e4f12c7bc0ab030d63d635082c3070e5a4cc79c205306963c69df88bcb1df193c37158ed8d524ec2168c70f05a2114c2bf584789ba611c2bb58eb81da543ac4dc5f7313563a632095d6b1cf1adca2e58e582fe4f549c558e381e6036ac4cc5fd28020c02168c2d13131638634598dab1bf1734b5058dd8e7e1c4244fc6ab0f092136426889e85eb0bd438858db89ae17342bf58d9b0121a2cc6558d78086010418358d5843a5172a22d44529cd634e364946cb1a3173ca3e58cf888a1752c66c1792bf9632e2e6945ab193033c2e291a4b18f541409c58c583664322c61c6cb0c69531e3d1814d298d6306357861cb17f0114021861cb17b17dc35c8443118162ee09f84db023d136602b84d90a52047ac5cd783018962dea2498b58d1e1c42a24c2cb289162ceb1a8710b16305fc0bc8c04b15f1ce4b0858ad8c0e0f9ac55c19b21d962a639b8634b14f015402b863c9033087c40c87e4b14b07c411558a3837e0bac42087eea0d300bc0189068b14350cc41f589f8bee1ae4460589d89ae1c42c4dc6b911bd62661698032b12f158cc4ac67906dd624e0ca88f2adff22a49df96feb123217c2b18675299d623e0be8ca2a86b0a2ca1a8624b11b1b2c39e8636b11740dc14658898ee222b445994cf292e19dc1b9538d82fe4e32c43d30922fa075491e588582f205fc6015883805600bc0c353ed8d5a4fb2c40d2d7231a0724929427d816a1a9c13e587fa40a446c0d392ecb0fb1a9c4605177a46e07548bb587ba2e248c40ea92eeb0f30454bfc5877836606d49765875a2f248e40ea9306b0e7) (q (ReplayFast.packedGroup 6 0x682611f82431fc1681e45283a7074953de2ff8603052d0b3e48d9a071a7617f46978cdf170e1a7438c82cf1a020eb46658c2d02f2164ca7b5a07874e0b6c1d288a4ae9b10e437148a592365d3445b870b0e1a17f418083a7079e67ec15d82b9057a22946978d3b1402337c6658d010d3a5d2c131838b02c266a482a94a90b0251e421d84f4914b0f3ccfd83a712365d341859a072e960104bd0816109fe52a420d8549114a0e541c38e7e914b3f9c8169047047e1d544525a0792361c3418088b71bda36d41c786e120a9246e2fe86032e22246acd2c4433349246e48d99ff04aa676ad02c6ff0ec5246e2fe86033336238a45bc6ff0c7e22dc3b0891ab4073f0c7dd96d904e6337ad00c47d07ed3bf62ff86010a42105274fcfdf0c0e401a48dc63f0d0e19fc37185fd12363bf459888b70c7e3a7a48dc8b70c7e17fccfe9a0112363c0c74fda032071246e45b9a011236190438685fd0bfe180c15d82111d3e0e9c1de8e7d06020e3c7cb99d6b40767ec0b3974d086e52a2d00c63f33ff1a1c33f86e2b3fb2d043208b48916f18fc343867f116d3bfe1ca8f969d3f34e43208d34923718fc37f86870bfa19fc2ff8eff16a22d3c78286411e0e1b8c47087611d3e040c48d59fb8bfe180c14b9618ae1b5c347dd59f98e5e54aacfbc67f0f0d67d65c38205181967ce77f82051a7567c63978624b3df0b7462959edac320eb4cf459eb85860e2c17359e9849e515acf3c5fd0c065c42cf2cff30c0e416acf1c43309ed6786004965cae9f0454ba759df875a515a990c2df05c24c82ceecb490f3a2d3acedc439334567662cb938908921ab424684c729c5675e6f58de10c82379aceac6850d1a1b8aa59c4372965674e4bc839314c54ebe26793ae85d30ba43c059d1920223344eb55198cca199c0484a9d8316061c2688029308d297654e9519157a29743cc8ab694bb674425f86ab0f0a253c2c08051153a015cce88053152a54643638abd097a1e6c2278ab11546169c52e99d6b3a301d403d99d1157a1e64ce98ab6ad73135cb5c59d1953a5462ce7c73f09ae542acd8c44f3361546603b807b2fe2155439f84cf2a152a76ce78aa30a7e674454b99d5156e12fc54a84410b0a168402a879d0f322ac455e854b25760ebc54e81d9132a29c4472872f2a31673ecea8ab733a22a5c2e799ceb3ab1aac3c2894f0b322a8cce88a970b0212fc54a85a133aa152ccebca9d099a4df44e759d59562674454b807700f615542e8879b15796746ce88ab7091e01ec03a99d3a9de1322ce8c05500a2014c3ce879915622af495d83af0762076453889951422033c10e9143026a152c54e59cf8f322af2ce6c3fd03b1672e365873d314d672632998a8a9371a94a4d59c7899a232c468944b113a16dc2f5850aaf3f010cbcf59c5849a08a2ce1c127001e082aa85c05300ae14f2a04c7032811034ea8580d2b38320fc0ec59bf861e088aacbc10d2b2d66f6cde8c9f0b6a3bcacdec5a70b5232caaa8c38d016a5544ab05851a8fe61441484e6d858a39b26f2c2431bc94f669ec81d6b37716a49ea58038586600aab0c38d2ac15366487939b1222210448988231f7a1a8413082c3070e1c7410295d7291609ec17398d305d6183c212824529b16256c4a93d6aaab1104aaa428f838a48aa144c28f0ce60a22cdcc6030462403a145c6bb051516e639585b8b0c709841c6876f30c61a9c37a9856b36f1a941cc8780b36b097c9cc59b3843a098c3d559b18da212f2cd7c673113166b62158414b35713442bf59a985861c6ca4658db826a606aa17c72f285d62ce3bb868f08aa62cac5ac777316a15fac5bc77709ae173439f98b731b5669e3948898b2171cc4c855563871205f4ab159a58b7e1582335c6f50dce1bb437b866a88d7098c1b7446588d619b423259a38bfe17f433459a19f7a575accfc69f0e3216243c059018bea1dc41309900a06f110c3dd43db8c7a18dc1ed983e8517653410e90370515667612d8366b33709541085999816a4322167c2cf06920e741805553aaa6563accbd1910392495aa17c6b9285d66562ca86a32a6944d616f9134b3270274019589d8eee6272432c6f90dde2194a43594f8086010418257798d82033c2d9977895cf0e442c9948c892f16cc24b45658bea1a7cca78ae6892f05fc221849710c222bc2b286f9290d5af61c096bcb3230e3c5c3598f8d865b22b7ac5f52de9663612f8179071a0dbacc5c1f304dd66260bc8370b30f0e741dc5827b04e1b8ac64c54331913af62d98ebcb1a709fc076827aafcf0ea4b5856f58d4250b2ac1c5430a1d4cce63a83a9188146569a19195050a4ccaa4dc25f271d125e4488496a64f16a49454e7982fa305273bd43d0fe1226e44d85109ceb1dc416281350e66560a736c135264d39961c88c169cb7173c7214e4f8d924fb2721c44f0afd1b7636e86989bf31ab4c694d5f81e60362638c90b2bd92f4e36287350c2d2ab6b7a864a955710b420a41d9955a39dc0ec8e6517a6165c5558e4297a72ab473b81d91cca39b472194fd17a6393c2e797e697a739b472181d91cca4e24a7e8bd3155a39dc2c98c7124c21e6473c83af293617346fc94611abe396c09a80cf22a139b65568e771557526c5554cfb8146061a556c1d9326e3992555cd5f0f3239e43628aab0f3a39d2555c6a30ed607647328c711556) (ReplayFast.packedGroup 6 0x1c74350820531fa069c78d4f6b8bfa63c4d114f538bfe180c6c6c24f045929ae33f8ec490a7190c2c083851b6a337c1628261077a0efca448bb518a6218c0bc87f310a602bc0f281bc90a7314c5da8cdf0c0617f410a81e53421190e7818d8d10a6190c3868691070667b48168a6b067e0b3c37f85ff0c060ea41188d910ec6400cbb28f6c94d70b3ccf68a6b07523512535c70d1efe40b2321d9ed059e1c347d08f890c86565c18146439ed63e847c482cf1a8a36d462982b92032190c07780e901da3f247a98f2902c657d4b0d8141022a3ea49d08f968c8767b48168f6b1a8a3e847c482b92032090c32188370569190ecf6902d1a8a0ae480c8243059e565c7b8815714d6299c2fe94770fae190c3db834720aa106c3a599a3024e022c08281408c87299c6f086430f6d3e867b599ed205a0b3c37f870d0bfa17fc301830f200608b49f0824f060241543b099d69ed767b481682cf0bfe180c16d833b1ed6400c116823105464f749f0808b1ea64064ba595231f123e849fa8fa89f4302640e796889ed767b4816833f05b60b3c2fe8603061e3e247b581410116058410997329ed70b6ccf6902d0dfe17f42ff86030c02043408a97331f525bec1099055011e18848208413082a3bf49d0876519663bcc0bf8e7c90a7214c78199f71ed60ea47cfcf7b1bda36d41c88bb49f2f05fc6ed4f7b9ef60e5c1c48e7e9ef730641c58bd89ed7364c6a28397173d214e781867f1ed6214c1c8838d0f0e34ea429c85319960e64cb78d9290a719fc1d48d010f0e214a7b5cf6b17b20ea45cf4f6bb32219fc3c38c189e0b3e847bd830f1f493beeb758fbe9b1b17fccfb8f051e063634cf682cf0e1a3dac8168efb1eff0c0cc4c959734653db61878f889df717fc69a85fd1df6180c10a8f971bcd3dae2ff83a9345e0762781c5ff0c060b3c140823133da1a443869a311e063db47fc8f7f20060f3c1c18f9f33da3ff437f98011e3a09d40dc81b3201a3dac277876320161d5469c4f9f8e1a1a441c190031ff260045c382751e393dfe2fe860306f20e741df8fa1042a3f7cd0b8fbf032606647b5900d09de680a7b6cf03346217f42ff8603043a3bec7b68379073a0efc6f38c13042a34d41028fe11f763e7c14281951e8e59dc78d4f6d8bfe0a04cf686910e1a19fc3c383cf07063c14b608c131eda40641428f529edb17fcb9e4f03b4620a04cf682cf0dfe1a44386867f0bfe3dfc5a1821d077a0f143c383831e0a304c7b6830f20263c0c3b197651f125cf61cc8d349edb40b47e281a92e7a5b5c7b650138bfe304c3868691070667b4167830f067e379cab595972dae3e247be81ad1e213dfe2ff8603059e08c4cf686910e1a3ff480983bd078a400c1c18fbf095e3d24cf78cb30392305c7bf81a92b2e3daacf7cfbf200667b47fe82cf0dfe1c343b197651efe679c0e4830133de3f7a809c74b0ea61d548099a15201568d6b6b807529c568ce7c4830f200568c61678281077168a638c9a28b45f0e446095a2da05a41543aa8f790876411ad15c28106d20ee2d14c69d15cd67b61e099ecb44f214c5c359edb3da67fac29c7310d76614a781cf031c6e08746c85a258be24162d10da211f9d5bbe2fe86012ddd68867df86211fb9686e212842720b15b462ff86032da13fb682b86071fd92d0e5478b43043a28dad07d70d1fb967b6cf699f30bfe0b3c301825b045a1a1c348867f06ca0f041dd917305521e1c07b9684b3db67cc3ae835d07865becd0d99f306ba5bec1e1875d0bfe0b3c301825b045a17f4d109a03341e0874cf68d86b4430b3c2fe8e2d33e61d741ae83c32df63694d07820519dd686e2fe85ff1df6379c69a8205341d680e80585f11f7d67b66a2998d840a332a7b4c8531a762e1c1c88d0090a7214c73f839917b1214e1c7838d18310b3e167853b3436214c167996f0a76686ccf6970f077a19fc3c28581070a180c2fe8215074e0efc1d68f6919be35146da8bb518a666340bc88630fe60794d0181bc9ed30b3c29d83bf32de686ccf6970f0c0617f410a96d934423da4d11cc0d03ca32aad10cb87343f07946164f69875a0b3c29d9a1b0c7e0e1430185fd32de08541d386a131e20814aeb8bd91aca3da4463825f034e6876413827eb4371a1c33f944ca7c768249f158f1abae63c4b495a19af2e0302d0bd9f51769685621d8f78a7bf4f7cd09c1a7032a3d92cf9c25b33b53de612c99a2916f3f0c1388fc88fa302d49c942cf859e1f44429c25b06a6676a3e8c2cf116e1f4442983491fee3de482a4853859e22dc1a48ff720aa0e9c42947d1859e1f447fbc6870cfe52f23e8c2cf116e1a4438685fd20aa684cb6e8ff70fa25c4c1c1885333e637b2429c853072a0e3c6da47d1916e0b3cb6e8ff720aa3cec13c8d3b19be0e9c3e85a1386920b3a7bcd6dd1ef237b2d08cf191f8609cc7dd5a0d850a3efa79fcf7b1e7e07247cd5a07849e08aa7d1cf9f1f4609cc78b53dfa7be3d9ab74c43b3345246e044808733450b3e16783c5059e1a1c33f86e3020267b4452c16303d50b3e16788a512361c34d038305077a67fccf6810d2dd213bcbb79a0d0bde17847ec5a0da0ee17a47ea4ff3a0423fcc1398f32add35ba4d06901f04e6683e7f785f11f75407e7e185f1203d683678c85f11e61682e80a9a0b1fc55ba6385966109025ba2d05c2731e45))))) (q (q (q (ReplayFast.packedGroup 6 0x1f5c0944611827640bc0ab80390bfa17fc3ff88010faa51dc3088feb33ce4074121864305b6048c1a380070e961d4c3db906108364ffa321c5fd0c060852308c7ff0faa58ba1e4c5fd0c06666a09dc13b0f82184480e83c31f9a0f240778fe10cfe214ca8e864290a71844cff46438d0e1a442ff825b33b610e432183532796214c8b989711292401c10e893c9fc303f407b8f2d1eae585404a80b68c2318447f083c98792069c0d58f2d201752ec82d461187921844781c5191e591846781861102765a147f583cd1f9a0554b1c82792d113c0e0758fe08c230b6cb6e8feb05c65a221e4c6111f9a04ec3e08fad07923cb40cd8f03079a4072781c0ed2c2a5cda308cfad07923cb409d87c102aa5c84a6296152e4e40f21e4cfad0212402c09d87d507923f34b8e815502460b6cb6e8feb1e06184411e82411e993c0e2ff8601083601a4781952320c23e942108f8d2af6415c3f284130f9e123c25396071ead3c0e07e803f20b2686c781841f20c2059482b825b27cd402e026900b2da2401a1e4c3cd203a0f24b7594c5821204ec3ea819d02460b6c17196dd1fd50f260b780fd007e04ec4048159029a41647c6843727ee532480382531fd60f2481e8271298918467d6810902761f547e6971d02aa048c16d96dd1fd60b8c81e86112e4f0f1c80e46119f9a05547d6803901de1edc3e697271eae18441428ffd200d5c9e01c8fcd02aa03bc7d6971d2df241740e38802add70f2481e56158bfa180c13996151fd55a261e3903cad0b095cb34c5fd0c06084209dc13b1ffb0c74b684835acd2188400984028277401c09d8f8d029a3ff401c804d0fc255ec3d983c1106a4072abdcf8d0bfe180420d8f032a46418421090570826105425184a709fe41747ab81d511d5548e12d875d33b53c0e20d86ff0e1a1c142ff9059083e5c0c781413b82760f0480e413b827620d607795228277401c11b813b106a0ad2a91c3c31f9904ee0b2813b200e0a041e0901d050a3d5c0a08027205b03dc06c413b863e04ea7fec23704763d367fe901c82770c2c3f08f8d029a041cba2813b205a41747a683c31eae07247e64f4d87863f340e18f4ca05b13fc2ff86010a06142482c8aab20ad404e026823b0f65402e026804b200e0c8c7c64fe1879a3f327d1cfeb06721c347b9830505c236827d0cfa31fc23e8411c85fd0c060d144278813043e07bcb888fea9fc3056c1e28fcc9f473e8c185830f2b2e3e327d1d9e71f460c3c7c68fe11f4a3ff637090609fc3679c1e28fcd1fc23dcc7f582e102ae5c9c11c804d0f7221547fccfa1068d3f8607380eb1eae3cb414d809b01c603627d2c41b3436108477e90569f473dcc0ab82391fd607bc170821f1026213c1a04fa19f421d2c7bc843b0eaa41627d0c75320c13d369308fac9e0b13bcd124f0387ba415a77fc32f1ea538ce07380ef1e99384e343867f29ee384ccf486e29c27384c33f8ec51c3f093cced4e138dfe214c3b083ad1ea5214e1a996d08c8717f42ff80831e0619a2167cfe10386071479e4259859e17f43218e2d33da1bfc12c88530ec218fc77f8e1307460e7c6778da531e237fa709c64310a667b437f8761059e2a3c33f8e131c16131c6ec96849c270b3c37f99ed0ec22a3c33f863f0bfe38cc55f8dd91c3e5a14ce884c31c253bfe37f99ed0ec21d8c1678a8f0cfe1e1c1e781710cfe0404b42485384b20b3c2fe86431c5a67b4343870d0cfe214c3c38e390dc6676c12a830119de3bfc6d24853859e190c71b88530f3a38e2429c2cf0bfa190c71683a3073e33bc6d298f51bfd096632183bd059e2a3454799ed0dfe1c342fe860310a61d843b182590cca0af4048821102da0c04ba58da490a70b3c33f87871c7217fc71985fd1c5a67b438686031c6e1904d1682bb19de08441ca83011b49190e42983bd0c853bee2ff8603049608b26c3cefb1f89214e34886871b0e0b3c33f8ffd0c86361c7d183a9077e3e8434886871b0e45cc429864333da0b3c38685fd074a59dc18295971f123c147d28bd9181a2e1c7bf8719322e1604a404fa59f42190c1c285fd1f4a31dc6558c2d058a1a7438c826134220664a464fa582f23404d0881c3032a3c427d1c6870bfa19fc301999b0dc53e867d08d8710a6190c6f683a91cfe306469d8fa52cee3fe465a81791f463c5c1df82ff27bd3fe66c38ff91f4b0b3c34386911f493ff61548f530dc53fe64298fa11bda361c348868722e667b438685fd0c063e24182999b33fd3f867be81cf1e853e961548f5333fd3e8632188531b0e0b6c7cbc3a907493c167c482a31e093e2602086030c02028c08780329eff62c4c478b6c9ed705fc2d485852af53c0e33f80729b0f3c0c4298d930bfa361c34e87190c860e146658b9f0b263dac6a2839d322a35927b6c26129193dae7818ccb10a6364c2fe8d870e322e7c2c999b7120a3ef4343867f2bae18fc3714a6baa3267fa429c64307463c0ccf685fd0c0608545358fe310a63daccc68d869ed729accf68643077e3f142fe8603042a3f8c42999f5077a67b416786870d2264d47a982a92cee682cd0f48538c8619fc1cf88530f0929ae33f87850c860e7c321885305820cfc1c283bd077e180c2fe821533da0b3c37f86870d220ee4535863f1ea60aa4b3b8f6b1a7230b45c3876309de0794b6c4f6b8bfa68447b58e7317b2) (ReplayFast.packedGroup 6 0x3c848364f4d84b651e2790c5ef01793bfe77f8fb303263dd277fc19903563d92451c8a30332065c826494380a63d32451cfb303623ea2450c71d31f9203607780eb1e411f160ae814f1f21177e027804d20110fc60ad9030842741d4ba8906a817f090cb3740bd8426001c1f88f430bbe02f4343867f33ce1b8a05ec5df1fba10c407b8fa10dfe1c347dd88a109e23d9c45180bd342265fc7e287612db20c143a98bb0817b13c47b385fd0c020fdc22c8f19008a250c3ec87c5101a02fc05e80ed00163f0c103997f1f89250e7b385ff2ffa58bc7be8fc51dfa059c9fb9a2117012286b7788a11fa9177eb778fd50bbe22862f58fd0902f096ca0247bf85fe5bea2efcfa108621b842ef8f191f8603b42fe860107ee116427895231ece3f144518157017e1f0c3eb812905b65becb6c45df8bfa180cccd9a10843f129ca094213800e084c2ef83f1043d1a2611b8275050a5a8a322d74b1285087e2ff848f28261bfc38585fd0c023f3c2498fd908625bbc7d083f71e32116401b80e52fe61f0c3eb88a10f7e13c47e8841f043e3df429c85052c5a054c5fa82330a8e19143a599a31fb9087e40b8f1901ca00dc0248f8b2b2e3f7418586e11dfe3f0c7df8285046e087c34481ef1f8a5c8c7dd47bf8d1e1c2c7b384f72ffa3df428e97810afa17522efc213000e1efc1f885fd0c023f3c21483f708b217fca0996ef1f42128c7ea8f191fb258840ea8f7d1dfa177a1f8c3f1000d1efe10980070f7e0fc6b7783f08d13107c34447bf8bfa180421896ef1f420fdc78c8459006e025407280b90f861efc3e480d505023f84cf48fbf050a1b847e14fe18fae21ac0248fdd08423e2c7e884f11ece5ff47be8fe11f8a055c12387b69fc33f847f5c3232da13f867ee842107f2688420284ff2c093e2e21080490e1614fc7c584f71f8a5c8c7dd82412c5a3df408697f89f9b0e3c3c04fa59b52372c1c78cd29ee31c2c2fe860133c60fda109c00704263dc47d08f9b1e324f7c0d184f31fa93dc610980071f5a0fc42798fa5077e3dc40ce819b1e513dc678681a11ee13e9678b800707e213cc7b281b31f490fc608081eb008a1c2c2fe8601011a022c03b808502e20fc41fb4fad9f42001a1f8d93d0e160fc427b81692f3204ba7d2c3bf1f513e8e0b497d89f4317f4300843134013e3e8388fa10a02140c7c74fa1a0c614247c848a38bfa180421896ef07ee3f5423e88a28427084c003870b0bfa180421896ef07ee13dc23e81ed1ece3f54451c1b51e31084e00384f309e217f42ff860108620fdc23e8fa12826116402486ff0e1660c41098fd11e323f547e784ff0a7200dc04a80e50372107cb878fc905fe5e147dd8fc5047e057c3db80710f86229c7d14213809217f430198311fa23c647ea8fcf012a03940dc841f1f925e147e2815f1f4a022c0b0812d04263df47dd9a050a0a5924cd188a32fba3f727d2d8312f0a3f140af841f006e4fd4af182ff1efa3eec282823f2c921edc45187c31f47151cbb987571f861b847ee4fa18bfa180421884bf07ed177e2ef8fd09f1b10b477e4f898dfe1c2c02980570a713dce08581389a1f341c6874f5780a2569a5eec16d2f35001e0038f7317ba60c47e64bdd8bde2f7482d4f4d821a50fa782c5871e093cb62fe85ff2e513c162c2858317c93c0e240966097bb001c7828f729387300c2c78bdc927b16442c98e9890a719fc3c248018e1613d23d9c0511f1118462ff8601335904ee07c990e800f001c3088f2d02763f34b8e81ab201512be0b884f88277184479680f9027640bc09086ff0e1a17f4301957303d612bc1df816302e2401c1818f8d2c3241643b18213061e1d547d14611800e069c0d98fcd077e40f2257c5ff0c06677c11643cb8c06180401f999285330a6c257412384960a64a2b400782760f2c090870d060620040038fad021204ec81783cb05b61844b3781210e1a0c142ff830b27c2401c1878f8d009a055c09187db10ae0d1c3a587d50ffe679c80e87d9007203bc0f487b9038e106c2a2905d20b2059c28e85548797001c7d68109027640bc30881570796048c3ec87d510721ffc3d98fcd10a6407407781e9038e071482e8f57278e60ba429c13b000e3eb4084902f02ae0f2c09187db10ae18447fc47b3878a1ecc7f580071f5a042409d902f02ae0f2c09187d90f8a40744298f2d04e6190a429c1210e16598424084fa8f67001c7d68109027640bc0ab83cb02461f6c42b86112df641843a983468c87025c07680b6879704ec1e5902e800f04ec817800705b60f2e17086431fd5001e09d81210e1a1ecc79688531fd60c14003903d04f22dc2003c13b02421c3442983050f66001c7e683cb1fd63cb480e827316e1214e2fe8603042a04ec38681210606001c400c3bf1f991ece090870b10a5001e00380ef01d63c0c80e4007827640bc30885fd0c06001c16d82e1042a3faa308c24704863d32003c13b205e055c30881e90bfe180c40087c3000e1ecc14b90071f420a042578f57039a072482e8f8d2f0268923d9c13b02421c341828feb205e055c80e87b32c8e3cb23d9c03904e602dcb1c89c3001658ec3d94853a97613ea003c13b205e055c01c85fd0c06214c1a0966f10aa001c08387b91f1a3e94ccd906090a717f42ff860306164f84803830f1f1a04540a0808b0421200609d902f02ae)) (q (ReplayFast.packedGroup 6 0xedc2e1844f0b6a4dfc2d78b072ebe67722e1c5b50b662bd22dec3b7017602442de85c30b4e26da2e1c0bb012216a42dec3b7163616d44cf4433858e0d24ca740bb8b420edc0288057086602ec57b93c1089e2c742d489b681770edc21980bb136d10ce21985bd0c2226742e1899a8c23171c2e48ae28b7b015c02985a10e8e14f426b85bd0b82172457245bd933616f44d0443380ae01442d093c1089e16d42d389a08177015c02985a10b7e171458e8b090e8e5082006c0ed04e65154408880b10d21f0cc56800d017510a6214994a814f029c07043cb810e022cb8280c0852f139438841ef8f322f5a066c5cd29f9005605c80151efa038c00383e10e1651c4bf284f880b310cc003401580b200540718065800e0f84385947109f1016614b801581720f2c7cd810b00ca038c00a80270181005605c8f9b00ca00fc071800707c217f430181371e860b3c07480991f865c443708fbb341e53dc00a80570c2210ac62694b133f6361c62f4015800e02e47e783d31fba0164033803d1f7e68840f780150f4621fc40a977d019a08821e5c0650172001c1f085fd0bfe180c71383cb026e015402b8f4301d23f0cb8886e1341e68845914e27800e0194a5d810f0865203600394bb08670f84406429b8946087a09bc03f0c0618047ab4065826e389c03280ed01723f0c07197e5095d01967138c4d0c2204dc07280b901c6001c1f085fd0bfe1b84219806506163bec1e68f7d1e863f447ee9a211f9e141476c829b2e1a549cb9193df17e90196219813701ca02e40328123079a3d0a032c4330dc2389c6268611017201940348067000e38cc1e68fd11f7e68847e783d30a0a100cbe8887d001e5da2719c43301720f347be44339c4e02e471999fb1df61bfc3708765189a1844cf390390bfa17fc7148e2f1c3610cc1094e33b3f63bec1e28d86989b1bfc3858c4d0a71389e0719471086e04dc07680e50172038c00383e10bfa17fc7a18fc300a2206437081231f7e688471394b10086683c5904e279fba3df437f85ff1f8a67ec3b0830f0ea638ba400c00707c22002626c42b2e0512beba48006826f313405c8f19026e001c1f0870b095d04de05c81371e31313605c8f19052f05a409bc0e303d502e603480e3000e03ac07380b9026e3c2c37081231e763c7440c8f2f07a6188414b8f111c663c5c08581c3189a389c20196592e15389e40c8f2f000e0f8434785090a0a3cdc79884ab086e13bcbac4c4d826e03ac14b8f1100d2039c78580b902463c743708f3b10323cbc3108e331e2e070c626800707a60144071870d0bfe3c3471385051e6210dca5899e71e460c14cfd8f1b05c20c3c6cf4e33800e206479783d30f6649847868f3703961424713d7cf11d50a5e075813701721b8479d80e71e16048c78e88191e5e188462680512e9e0a5a626c0070bfa17fc0218c4d16410a5e09b80eb0172039c78581231e3a1b8479d88191e5e188402880070dfe1c2c2fe85ff1e2e0a5c020816105365e84c1785331e6e52cc0e38251194a31363038f1a852f03ac09b8f170172039c78580e333ce401c09b80eb0172039c7858027000e1b8479d8f1b0c0e3c3438685fd053660bcbfc8f371e460c140e382e1189904de30180b90bfe0a5c07381371c4e3d6c7198f59000e02e43708f630c0617f4b888f470c0e1bfc2ff8f490c423a7c3af8ef69d3f1b843a88f629c4f039c09b8e331eb2001c05c86e11ec6180c2fe97111e8e181c01f80e30bfe10dc77e8f3d1d3e3d243108b23296267ec7a7830f1c4d3bf621b800701ce04dc7198f5907a602e43708f630c0617f4b888f470c0e00fc03480e300a6059ca5880911e9e092c7a48621101e21c41f4480f83de01a4033881b101e22d41119761067e192274fc0551df652c4cfd4e33800e02e437080e7026e3d8c30185fd2e223d1c30380e300ae1844215821f094638cc07381370856087c2518f5f1dfa179c7ad4e339ebe00fc37f870b0bfa3cf429b81cb296267ec7a78efb1e920c3c62f4819894e087a406c70b09f510ce00383e11fda188474f421f8bfe1804c094137813602e4071900682270f4c1ff40bd903204da05cc0ef101a38ccb7c85e92049001e00380bd043e02e47d0880c81733c840038f6509da02f42788f7108b23dd47d68f3320123eccb7280b902aa044c2f4907724c25e047ae81c91f2502e605e80071eca13b427887ff01723e84b7240b9800e3d947ba80bd0faa596c27684f11ee2116405c97fd1f42001c7b284ed017a3ccc78b8f110bc65e0479b40b98f821f54cf080b8843f3eb40038f6509da13c47b88459017a3dd47908f3301d6087c8328feb1ff23eca10fc0071eca13b47d68f3309e23dc477f8459086617fca09821f2de63bf42478f5d20ee3e4c0ea96209fd702f40038f6509da3eb47908f3301d613c47b886e120f23dd40aa80391dfe1164210900b1eba5fcc3e187c10fae592c80997fd048e40347c98feb2065402e0038f6509da3eb43708f2120f23ccc7ba80bd008a0144091974f201a598c7c9500981d63fe6b2d95eb1ff13dd60038f6509da13c405e85ef1ee9401e14d80d89dff001c7b284ed09e202f4b728519000e3d9427684f11dfe02f2802c5fd0c0640a4b8890049ecb001cb778f649ff30654bdb4fe182125d0a7c8da0533453d967b285f101793e2e1d6982e9ecb) (q (ReplayFast.packedGroup 6 0xdc44308863116260ea496c8c729de3c6c1d598bf017624ec4b3897312a625844a685f50e3a0b0c497895b096224b44ab492f8e4a54aa496c497125d231e0a1996f14d22804a778adf12fe62fc0a18b31040a1a8405d8a3504be02d41c9827f104a3c6c444996b1635219610e942e876f1aac36286e282870edc3cc8f4f1656050c4fd88c7156a2a6c5318205017628bc12f804500825d7c58285ad0e56219456c897933a64e64638881e918f0edc3cc80450082050cbaf8b050b5a1cac4fd879b1e9e2cac05d8a2f0d7e24b401a8899121e53649cd8a6308662a24c86897890cb0edc356807302850ede1db8865118e24d43cc896f0d3e17d435f876d0a760e141cf89cd04c6615c78d89e091bf0e3410299572d252196463825f317e1e6478d83b70d4e237c4b38b0b0a7602d41c2839f27261f0a1dbd4ef1e36231c35f8ac512a61aaccb7853b0f0a29141db8385073e160454982c302fa219457a48df8d4217d478d88c704be1afc3b6807f00fa020404188df12c265bc29d84412de20e141cf88c1129a218447648df8d4217d478d88c704be1afc3b688df1426110446088af30c665bca1d8a3e942765bc52948dfa9de3c6c12f86bf0eda0814c2183932732110440f96fd1f59231ec5f80bb0082011450f996f0bea281c38e879b145214ec1cf8a0f05862bec78d975f29de286c50b952b1425209e17182e1221d19ee522869f14b1117e237982688b70e5435185f5040a117c9ca845b2b1e24144118b171181116e22d8461343a19ea22fc3950d4622f4463887311be209c481827f08be563a58bc45d04fd2bee05d8041008a1c843958a292ebe285a57cc6c33391186e354861a8c53010402183850c523ba254dc04100860e749d9461b8086011430d4a77808a1da495d8b2094eb0b044da4a4d86ba1d824b7c9fb317e27a23dec043008a1ac430e4663ab1e3b0c9ca40bb81761e644b780450cc60104baf80bb1eea1ef453a94ef1e363c845228af914a62934266998494eb3dd44b78663075a02ec7b1807307521ab455a8ad9071a5c544d747bd9eea25bc0228663008200fc02182db07261ef42688f1b09f6165c56c8f65016a08147cb90f68f7b3dd4022866300825d7c1d680bb0f7a3d8c039872d05821ab458b47bd8176011433180412ebe2be44b783ad007e010ca778afb0bea1c7410287bd14ea29cc53b872b307254ac1cf82c314dd1ef605d80450cc60104baf8af915f60814a77896f0f7a2a6c4398fa09537217cc868fad099a0ea454d4fad807e010c5628aa1073e60e23dec2c101761cb4022866300825d7c57c8afb0e3a17d43b687bd117a3e86ca995d69eeb011433180412ebe0eb405d89fb138e276cc5f94ef1e363c8439689e913a627844e085f50e3a0b04a954f578e32507a785c041007e3c2c57891d9008200fcc49496f808a198c020975f12b602ec3cc85ad12f253bc78d8afb0a763d5c4a98961073e24d44b794ff0882253435b88b132012c5e58b8ad89ec71e645444b17960a3d9458b85f50e3a54aa790c04100863c8257dc6631e3653bcc5f804500825d7c03f807d0102020c57d8ac929823d8c266858326fa259a7b8c21925753d96022876916553d8e33180450ed227a27adc7370ca61d7a7abc65332692be62d685a715f127be95d89ee9e7b1d543a99374960f012ca83499fadb64e52331c99f0cc602ec0a18f1b160e2b4c58989730d3e14ec1c2839f13ea2abc05a826127252c1e3cd80ba933f02ec0a198bf0f362c92331c0bb29de050e3cd8799168902ee1d8814301762b7c33199dc8b7b01fc0208045010616f2331c07f00820114041859d0b7b13f433184fa81770ec45008143169201fc0408f57169e02ec546996f14d20d9c19f85bc81770ec47a78b311e7a2c6c7ab8b4f0b0611045008143169201fc01f8081010602ec45688b3293a525c4cf84cf160e15542a1960d07f24e044bf866933fa02d4894499f8ee6096403f8041008a020c27c8555275e1d1c4bf8abb0e2265c4cb3826102fa0afc1b840bb810201fc03e808301760ec42b083a7133e2aea7abc3b11e9e2cc479e8b1b0b122804350814316921c541d48abb071e3f3413088fd11524efc7f4897e9e9f010c0228f498d52187279ec3b11e363cf45a74f1b89a201040228f1a9e7b0ec40a1879d16913c861d18628936b17d4a6946fb899a1becabf4143808a0104baf83b10286175c4da807f00fa25fc0f581e51e79050e1d8801900fe0114020975f028626d4583807d007e134427d897f03d6079479e856b283604d47904f4784ea4c6279ec3b1008a0104baf8b07136a006403f8143163a3c861d68a8c9dff01fc020804501063bfa78dc59909f53c468ee90eb03364a1a785c041007e52aa77fc7010e7e155427c4efd8d46545277dc1d3039e48ea77bd17b03a2450276cc0410086475c74fd2bf05c64b72719c041008a653c38784fa9c4f1c0427d4d878e1e13e258ec5af2d552c260bf8af5adaa157a572c1350a192b8e0be817b132526868ef98ab2511267e0be897e933b428c8ec81952389266e0ad91fa933316ac9af47c3954e62fc55a45c38d4a3db22dec03f008662fc598897f040a02d487a43b78b4e2b1205dc0bb01220edc2de85c3136e1f0c22785a126fe1e644d747c38b622662308c747058e62722e1c5bd0176024402080450b42) (ReplayFast.packedGroup 6 0xe401b9098817708e418783452eb604f2041c58f0b223062040c7392a3501fe1c382610586081438e86a1120a240c47e8fbd104621049df939504f6634c13f99eb05d60dc421282430336055c7f0407d802e1c24a51946c80e7108c1f2404581d203b4848404382a605449ae404182a604e201fc26901ae02b201ac6a90cb6186200ec01700a63ab200dcbe30b1a3a5a00cc3c106120c0c12881f50421005e01a8017057e653c1dd98d6802f00d42198017007e1c6434e80bb0032006c00e8a0904c6523401a8433003a006400b838f138d007600d8019002e00fc38c869d003a0e3c7b6401d8036006400b803f0e321a7405d801d0f0223f49df994d1375007600c8017072224d200dc581003616f200cc01b0032005c3ce8aae8037006c01a804300820d741848953070a221c15f8017007e1c6434e801d2919006e04080bb003600d48138229002e00fc38c869d0032050c02080431576283c537873506ba1d84184894d0c7e0e1495d807303b21ab441f8a9311961654add403f8032010c022803f1e922a9a01fc043008a00fc30e807d00e62c9203ec79d002d00fe01f86a913d100fe01f80170d521e74592403f828600fc3548b30807f1cd401a9027002e0e3c01f835d110e1d8415f863f20e621849d5807d107e20c203ec0810176006c01a9027045229da01fc0bb008601147a48a1e803b16047194019953600d200bc035153619ec4fd867b156a020c03f8019028226bc00b80bb00fa036400e8ad9007e0f541df8979030e02d40bc90c90c3742c40e4908087ab0f5433d80350082006400b804306120f0c4bc81871e150f5633d8ab513f60e344bc4083886600d200ec0350082010c00e83bd07820c22039c67b00e50076022867b0f7a12fc3568143169e1b1405d8041003600740408083075e65a403986690e7a663caa684110a4a5e3427c42018e360e2cc48418f899a560201ac67b028601fc03e80450102020c0c783d50ed201cc356803506160ebc30d8b4f140252e456f876b04be116c35d94cb168100d61ea867b00e61ab40228769031e00d40a180bb00fe01f400d8081010608a495d83a5075628d45a78a0129722b7c1008b4087ab0f541d5862890633d3c53c46298cf6050ccee461b828602ec51a83af14110f5601a867b0749063e0c7895714bd063e0a18a69075e28e433d8a63008a1da41d5807314b228fc3568719148a0f544e040358cf6050c02280350ed201cc356818f14d2298c4e08a59148a0ebc1d58719147228fc1eac58f322d063e33d80730d5a01143b4814307aa063c30d8b4f13f60eac1c38ab48c37050c3148395139a0eac50043d5807e010c0a183af14022cc456f8205307225fa0c7c67b00e61ab402287690176006c04082292576063c5448a09138e29e45398a7f04031dac12f86bb08b5063e04080bb003608a495d80450ed2010c33d818f145e27ec5958b3b043a3f4a0c7c2c1010202ec00d8229257601143b4804302861dac0c78a01137627bc4f483ab043a20c498686072661063e04080bb003608a40228769028601fc03e803f0086020c0c794b914ee287c1d5821d154e43fc98682730515063e02180810176006c11482050e360b0403f8019028250dc19c83c3111617bc9604035808619ec0a180bb00fe006400d8081006a2d2452f89f5168a0ebc1ca822906ce2a0c7a78b25040a0504a1b40358cf624fc021867b017601fc00c801b01021c5c0c783af04520d9c7a783ab006a05045538ab5139a29bc1ca8205286d063e0a18a0104020e9c0a1803f0086280433d8b4f072a010400c8017008a25fc7a78b31040a60e48f48adf33b2063a100c67b02862d3c1ca80bb146a01fc03e801b008602040418229151a0d9c19f931b265a081410e94b90c362d0201ac0bb00360ebc03f801902820204114867b006a1e745444035802e02ec03e80d90cf60cfc393803513f626ec4c3838b332e4cb48c88ed9050a0f1499d403585861dc4020803f006a010c02283872d2650dc887934f23f240ac996919124ae217c1008273299e013404a810726760f543d083c50fa6597496e49578cf624fe3ce8a628cf719ec29d493b875e0d9a33dc3a30cf524b60d38193219d231e161892e8517098c14547c38e3a56fa33dc385118e02ec03e8041007e006400b801b01020eac33d8735125a0eec1de83af077e03640c387630ec208a416c863f0f862634503893f147d1f0e03f80190282005c05d807d01b21dec020803f008624ec4c987c3139a0794102885d2836073c93c493b810202ec00d8229002e01f406c98bf008200fc49d8a1f134624fe0f2817910ba49f4142927a92770b0c3b8853f118e1dcc05d85f50e3a63c441889c7130e17fcaa693e50a2616842658e7513b524b64638735075662fc4b3893f129a24d416186a10fa308147ff93bf2d2519ee1c285bd0b02231c1d598bf017601fc03e808101063c6ca77892d2de2281c51f89c114a619ec52282630fa124b600c88c70756005c78d818f1dfe53bcc5f892d12b60b0c4a9893b164a2b4c4ab8b1292b71dec01f80430f862a4c55089cd040a02d457190ca9277231cc5f803f0586254c4ad8ac913d22c2c35380b502fa3c5449d495b92a6231c4ad89e111be2b124adc953058605f41b88957306a274a4abc5f50d3e24ea4a9c0bb04c609844dd493b82fa)))) (q (q (ReplayFast.packedGroup 6 0xfbc09580328007134c1ef40018c860b941c2803b007211a41ce800112ee29844fc8003074e2a1c16080611652183c38e884280c327e44958037007600e458d865b2f2a1aa45a694db1d8a1adc516825f04fe207c412890b0fe622642f481c080071a843538b292d1a2b5a000c96d00021a9449089e716361e644ff400186d218343f7803b00721fc438d80010f02240cbca8841128a0b0417540018e36000c000805f00c200dc01d803d007254d44828903120e50f442087f305d60bb40e081bf05820d140f2884f0fd60604af48799124e2c6c56e47f192462c6c3cc8a668fdf1e641d587f08c1b00dc01d803913ce259452b958f0e36240c48388410fe60bac0e082c103ca0e9c62f44698c861fbc1728385074a0d742348977156627e413086ad10422d3430684bf11c61d845778a870e722c0c7628a3f1459183601b803b007a18fc32d8b290d421834837827e90430ec45168929135911a6234882104c2097c50683b10f322ae2410c6a506ba00dc01d827f1042207c4118873277e241452d87810dd622143cc87f0910b1cd43b0865b29122a923f8d68d165d1fbe1728385006e00ec01c87ef15ae27444a88a910d4a098413f88250fe607040f289968fdf00dc01d803d0fde2acc4fc82610d4e29ac13f47ef88d21a8c01b803b0f321fbc13f826104be2ae41d88a0c8fdf00dc01e8a6a88d324cc4e5879913fe0ec44dc892913090b961d1839f29de227c3b98385007a001c01b803b007216642348a9f1522252c51e89cb0882221435388412bd2220445488e515321ce42678abf0e220ce415f82e488d300dc01e803908d21fbc5288a43137e05f435381bf1cee57a2234c037007600f44af895112661104353826104fe513c23447ef858600dc01d80390fde1fc44ef47ef806e00ec01e8039134e1fbc44281bf02fa2b0a4d3c261058600dc01d803d0072210417589a715864e64535c8251112119252dc03b007a1a745354a238e6a1d8a4f6c09d030d25b634e8a2314a51fc60be89a731451fb64438abe8cdb0e7c0ec46438cda2c3c3219937167119b63218b390cda25b42c594ef159919b6336896c8c1f00ec01e871d0c1d19b63218b390cda27b41c9996f14b519b601b80390fe219bc3368a7d03b205f40df87ed11524efc2b18ae98df20dc253ec7f113da190c59c86a129f22c7a4d3c6eb0dd200dc01c817d037e5bfc3f647f18fe21ba401b803d14fa2b342208469110222a44d3856294fb190ca778b388fe3190c59c8037007600f401c89a7037e1fc47de943d0c1e57a458f8acd29e616741fa939f223e482c95582ff27ea0214a7149a782f6269a511cec31681190e3218ae90f322cfc1d883af144629f41d581d9134e4f4c4b64929806e00e40bc98fb12e5190e25f8acd0c86241401b803d0b1e50f42324643897e2b342c786431252294c3ce8799163e2cd458d8b3e968300ec01e8a6b8e32183a321c96d073227b22adc0ed046e156c3214017802e29aa4a1c01712852cee00b94b29663005ca8c4b2b802e62da592c01731652a7600b8a9c9643005cb5e4b1b802e2f4a58cc0172ca5113600b844c8897005c2254b17802e6442589c01732312c2e00b984685a3005c16844d9802e1362582c01728912bee00b984a95c7005cc244adf802e532256cc0172c692b4e00b981c9593005ca58462b802e18aa562c0172ab5198600b86609577005cb524ab5802e520a557c01726f12a9e00b93a69543005c9b74355802e0d5254dc01729512a4e00b9384951b005ca234447802e111a269c01709a52a2600b943e9507005c58c4a7f802e4fda53cc017274929de00b93fa94e7005c9f34033802e00ca048c017012129be381876294d30efc1e1983127520c2438182cb0ec2196cccd4a3f843a28fa531c275296d297e13a8271210929666798d1b07222de2529c719291d29163ba98dc947f50bca209930947317d438e82c1050528d638587010e0e6162517c017086e5262514c4cf2ce9287e1cb95528c2f185caa148df84c2237a22dc76b08b50806161820094370e2ccd44a178ed6526a509c70f2811222e38d888a938f1ccc4e348a18d422282507c4391f2128263528fcc927b161c49e43db8d160f6a503c5ff337128062dd957e929b04244a649fb81ee5f52089c41d022500fe228803e93eb08d4bf749ef8b9e66c24f4c0e533050b4e16998ba92a7133c4a949e18b9a673a24cc73d0931276e3b795b293a71084b3349cd81564fca4e3c4cd28e527063b795aa93771cc4a4949af871a5c524d1c76d30f9230e38e88c293271ab49d8498d82a6584a1e8c43907a1261e01e978a92ff0bfcb67497987320e545da497382f211aa4b7d40b052d259e95791a3039e49c24b0c1c522a1256e3a198a692af133c2a584f692a7015c029854b0e7214e230bc0170d924f8439b8617280112ee25d84b30d3125360ce9746927f1474abc493582ca5d9cb198141028e14bcb3c467b858e19ea24ac6bd0b62110c24a46578cae4792443c017279520c68bf80df01b6132405286c9303d16962d885a519451ef600b97b48cf71d1cb594595838604e200dc01b182a3bc42c58ea68037006c2ca8589180118a61e9841d07d1187601b80e50f4d1866c14973109f916f626787391fe110ce3bc82c92d6d0f563a385d90a65050e00b87010ebe605c12d955681af) (q (ReplayFast.packedGroup 6 0x5332493c557075e33a41408d1f0756249c67c4885875e33a461380cb0e6208744428d1f026a24a468b85cf1a460eac67c8263058a2434a5f958892531aec06783fd0ff1221661383af19d2032c25885cd1a2e348c0678885043a1aec13182c5299a243231accf9184e0ebc67482c504c6032c2d0873d0d9618f41fc89291a3e12c42e68d171a46033c48686352b7124a61d78ce90502032c27f8733026a261468b85cf1a46249e493817f0bde24a24c2c6c1019e1fe24b6c733043a0ff4ce3942e92cb021c1144885875633e2065c8850762330c1d58cf904c65534695821d0e625a8468f80cb184e348c09a954f303634b41c88b7e92bf05f4a778d090882162c2b08951916208924a5c4410c1925162298b2481971aec13189e713d60ebc6748c270e62087416295cb10c2217ca0e93ab29aa0a44a18883f28ba0c4418b80cb048a1084b9a492b8e2213d41f08006925304d426685af03ae1fdca2594ff0abe34242c294ef1a59249e68f8d23099a330c2d78263294222161d78ce8904b42e40e4908890431aecc6a47f1a40e0b8499147ef8452093412787608fd74b24187922c8027188432588d510ea204c200801304451f8e12281510ea650623e6c25504b60c123c6c79d1d511b3e21183e88d371e74770466d817a0c0416582288c2f5e0cbf6460d8b0e5f2a24ac2250b4e1b3a068c5870b4e03442b0844129de36fa068c17d0cd902f61638300801700e40aa80ef0f4d002611b87e30f9a0344004800b01791036220858b0ab9102e26689b48813094418043578e5a1ce42a58abf099e020419c863f062604c49e74227844a224c1fe8494844b1e6448a840b0c1a1fac1ab869b0f16169c11282271ac64aec3298af90b4e155c3c583a71882550c6a9959d006a35dc6c28f55081a102425f85d707ee20946b842278d861cdcc5392bb0ca62be42ab82270572185ccb497ad08520ea47238e710b062b3c25185d88de310ac25398208d370d5c112860d0b4e24543178d8b075207621abc7eb0c1a169c48a862f0d7e226438f872d0e5624ac71895c706ad08963f5860d0b4e2454317882f0eda1bc411286bf04c62264376872d0e5638c470e920d1eaa1a6c81b8e10844b1fc43f587370ca6183448a85a7044a226439687ee844b1fac3f892bb0432194c39b86f10c1a212c3c682251aa60b1480d8310844b1e343f592bb044a1af433986f10d861cdcc538617006a194c57c860d0816169c15c9969085220847088e2b1c12128c412c583159d208657c842b257608643618737314e212c43182c50622522c19c8385301a0f3c0b8810101211fc6378860d0b4e245431788631c621cb444c867306e63042378c7eb0c1a169c48a862f0de264c4442873b061624aa378c6f10fd61cec185860d0b4e24543178ec90ca6089cc9388990fdf1cac49446f18c1a245443185a70fde1fc435f88990de21cacae58c968fe31faca65860d0b4e245431787f08fdf1fac30685a7122a18bc7aa87ef0fe30eb46c547ef8c1a169c48a862f10c61afc44c86f1290e05f460847eb8b4e24543cd860d0f32208473d862f1e021fc43f787eb11321bc471a88631962572c4a248218c1a1e6c3cc87ef074e38d23f5c6bf0d7a1faa3f7c5a7122a1e6c306879910c61cb444c86730d7e1fbc6c747f18b4e24543cd860d0f32218c39588990ce61afc6c783ad1c6a1fbe60a8373075239ea1b9c2c502fa0dca306c6ab08161e12285c17d2ac1102e20585a70b02142c1b6c9150c5e218c29d996f070a0e7c30781d9104a0db437c860c8c1f14ec35587f08817142c2d389150f3618bc43188c50d56249ccb7859d0a760e141cf88430c1e20844a58e5d12661fbc205494ba6f605f41b748219b1207644768de28c1f14ec1cf838532de1aac2c0862f05723b1431f882131de183c0ec882512171be41b648218a760e7ccb78843070a242c41086f902fa0db2493c5a7122a1cac44c86bf0f36142c431996f124e350429d8b9b073e600c6b049278b4e24543cd850b0d563b1431f862f099a183c15c98ef0b02218c462890bb2de14ec1c2839f1042210c0be860c8c1f16747518c0f330a34c2285c5a7122a1e6c317850b0c1e1e64780460f922a1e6c2858557121664c43cc860e9217169c48a879b0a16218c2ab879912161cb4c99860f8c1e167a485ce35121664cc3788927128b0eb46c749338d666582493c3a71cf639e4a43490b9c6a1fac35f889919621bc4ae583a71cf5142e48589270a161cdc3cc892b8ca624a6040876106a63872285c90b0b02169c48a872b099a2264338850a924f242c2c085a7122a1cb444c99330ce21ad449384cd0a172394456949d0e6e2be432983f90ebe14fc28549278f321cdcc5387370ca6020459687611d66248e26188869217169c48a862f0aae242c39699331245242e2d389150c5e155c485993112471e647648921897e167a485c7990b4e24543178e31110b571c76e484397062ec4b498bd4904b07640be8baf2d262e02410ce6f1b62575c67e47f18e6e194ca5a91ee8fdf36c467e863f2bae39ba3f5cedf1b1e38d4a328eca8c5f1adccd3460f897e3b2a306caf506de1bc4cd7446989821b1c37184c316620d546ec446584926292176c62f27c10b9605a943d1046577423241c1a9fe05f4bd141bf8d4e208ca1e80b5278506063b7997280c3) (ReplayFast.packedGroup 6 0xe14af6892712820f1cbd686c70b6258c24a0c65b2a52227c494c4ed0ecd249e35f872d2756507410e990b051620fcc0d829131ce091c0a888f981d21084a5b47ed8816196c23486ab1d8a5e5404f853b070a183cb4787ed16e62dbc5c38b810e5a653435f821d32160a2c430949730360ce4155941d2756245c3b097ad0522639c31787390d8e124c2848d128fdb1aac205865b1d8a14ec04f968f2f2a0e14cb787ed29125a4c1628ba08fdb102c32d84690d563b14bca809f0e9614ec307889f0b0200041c2996f10c2217c9d594d50fda23e45d08b89175e2504162872d043a642c145883f31ce0c5ca8682ad08420544b0148f98e96183ccb7853b070a227c2c08001013e102cbca86ab0cb63b14234886127561fb4a4b891710be210401a81ff0586249c47c8bc30c5e5a642d68bbc924f53ec5cc82e70c5e0ce42d687610e722e4a47cc85f29aa1d2c307996f0a760e1444f85810002027c20597950d56196c762846910c24eac3f6872d05866524a4b8917287a54a4af6855d11f20f1c3b087390b5a2fd247cc3e10b025eb423c86c717c22fac35398188abb0874c85828b107e639ca86833d055a15723f6cbc9182626045cf8bb50e621aec10e990b05160ab441f945d06760cf42aec4212c05102e04f996f0c1e032c20587ed181a301c5d683af076211a4b498bc10aba2e5a3f6c0cb013e227c2c0853b326e1fb40be850b10c622c447c97f10b420eec2af8561099a1104a778abf1d1123e6065809f326e1fb42858861287a102c44f88c30b3a3a82461c0b50d4e65aa3f6c40b0196027ccb7860f1dd63b946e983af076211a4b498e211afe157631f94ae8817032c04f889f0c1e102c2ae87ed0b3a64dc74947ed8c1e027c065840b0aba1e2ccb79937161a3b946e985f70d6e5a4c4309497320a245c75b862f098216b476d84c30fd91576285886311621574a778e9d0b4e252a2aec50b292e245c2d3862e88170984cb78c07175a17dc35b993729de5a4c5fe8bdf10c21a9c0c0436d8c0e1094b01409f813e196ca94853b113e13b41dd8766813f14ec1cf860f03b217dccb7809f11c611a41b6840b1bfe39cc6da993729de0204398871d1cd63924a958e608817027c1b6853b073e183c0ec86b70e521db43558ec5113e16041c2996f326e53bc0408e570c5e244c488890f1046512c2058dad17a2356c67b8e631c7e0814cda440b8aba39046d3840b1c791576220855d099a33d472c8dab179e610c6ac436d88d2238c44f85810a760e7ccb786f9326e53bc04088c5081a11043118e5727fa0db2234c53b077a0eda206cdef0582369a04fc53b073e183c0ec889f0b0265bc31f809f0df211a41d883ad0c4653bcc9b88c30c5e244c4878fbd28961034462855d08823904aeb8da6918b36b41608df4881b2dd4678840d19ed230e72b86f387762afa311cdff058236d2234c09f057e65bcb4e863f0a760e7c44f87730c4656f41d783bd0de611a469e8d5d1aca64dcae384e1040a175c72b8ff52cf911a6311853b077a027c15f853b073e56f452e83af0e7618fc44f877309c211a412c967c8de714ec1cf95bd14ba0ebc39d8cbb08d23402311c09f0a760e7ccb78623199e18d61608ce08c47027c379863f0a760e7c30781d90bee65bc31182c11a7a36bc35d883f04be64dca7786a111964e3c6d684411b4d188e29d839f113e1604cb78d95176e64dca778df51bde1104462409f8c7e14ec1cf860f03b20e14cb789292b7a027c3118763067218d447c95911b2a230c6fb48f99a7a230c6ae463599c2564465d4623925256f4307809f0c7e14ec1cf81d9070a65bc39a8739326e53bc31a8e570c5e244c7de93ab11f2188c49395d719c220fc65d49279a7a08746ca46239bee20fc6ae409f925256f4333853b0d561dcc36483bb0ec6283c39c895f07620ae4364863f0a760e7c30781d90bee0e14cb7993729de175c31a8e570c5e244c7de93ab11f2188c10c83f90552097404f892713ae33d44d18e3c92bf0a848bf8698925324a41d6853b073e297431f860f03b265bcc9b854b0aa6257c5988e57098618bc4898fbd2756249c4eb8cf51cb2575c6d54929925214ec1cf8a5d0aa62cc42a599370c7e183c0ec996f12be395c31784c312263ef49d5892713ae37cc41f8d5892bf14ec1cf8a5d0eb2183c0ec838532de64dca77854b0aa62cc426186350baa517a31ac5f71bfe34046da8e6b1c921cc431a49298a760e7c52e87590c7e0e14cb783af077a24a47398d011b6a1a84102993729de571c7ff8e6b1c92398445494fe925314ec1cf860f03b217dccb7872908d234f46ae993729de571c38e8d5b1aaa54ac6ac44698a760e7c30781d90bee65bc355993729de571c2348e570c5e244c7de93ab124e275c67a8e3d04be268a493ccf31b52575c72648c58d4e02d431f865b1bee575c462888908cd18d631f865b1ce6230c38e83392a562afc730460da736512c0be860d0abe19e457440cb819634bc3cc86351a59221616582108c6b1aac3c2853b073e33e45bf86350b32348a31ac0cb1a5e169c4af40cb81960ec466140cb875e33a461380cb110a34ac39e86cb0c6a348cc6885cd1a2e347c36080cf0e6604d43fc83f90c7a08641d58cf904c60b14c284635910a34ac61389270962345c36080cf07560ebc6748cf90c6a098c162890d0432))) (q (ReplayFast.packedGroup 6 0x37cc6f899d11bdd07060e085b50b5e16a476b41c18382328c2d18c98838316b42d38c92837f00f401d803721f10346bb18228813f1cb4188400f8c1e14eccb78385013e06fca77800f2b7a034415b82070406342c4ea8d1105ce18bc2d885ad1a06070468242e78c1e0344a77853b070a027c0df800f32de56f4103820316ee243c9cd98371841081e15b838519a236fc6cb8dc330564e7410342b78e6a0eec3b14207948e18bc2d885ad1b6e36e40e0c2e7276d034600795bd037e027c29d838532de183c10382b707761d8c38f87350e7207040688d9f1b321adc2d6833b113103461c2982b10c6525c458891732de034431785ad0b6a3122068d96f175e0344c9b8dd483830984cb78da5176a374416281c1326e376a19dc2610d3e17d4cb78913121e06049cd993706750ade29d83bb040e65bc00795bd199a183c66c87310a762dc404f889f0b020e143b187350e72337c66a86b70b5a2264487860d326e335a103c53b070a027c0df800f04061c7416195bd0bea183c1038b8116e61cc4c9b8b7d2a561bcc5bd42078a761bcc29d83bb001e64dc3b1871f0a760e1404f81bf001e080c38e95bd0bea227c2c082b7040d0b9e2608922856f0b0ca958ce7184a05e4c1b81e50b5e04d49ec42079a3a308c220958d3005080e16198f12d2618fc430885f0ece3ef44208339133d003ea77800f0406038ccae42038a760efc1de82b70eb206fc302996f2d3a1994307889f29de0eec007809f0ee21d2c2c08001070a1dcc101820704c20b9cc9b8abf09c2105c2ae83f310c2522415f82c50e22001c70985df2cc20f8cd0893e3341515765d38dc71b8a168c0be84412f8d0fce35085f5087e268cc4f96f51bce0ec469f42e7837e081c350809f04c2003ca77877132de183c6db8dbf05ce2184c4f8443326e36ea173d96f29de14ec5d2809f070a0dbc0bc8c46840f0adc31f860f0a7665bca7783bb001e33446698cd9157e674466a42038a760efc1de82b70eb206fc302996f2d3a18fc307889f29de0eec00784ef013e1d2c2c08001073e0e14161871d31e2189c33988cb121e64dc55f855d10c2218c9df8fbd11621ad434f8fff0c12080c1f187ed0dd20ec41d682070bba0b9c0c588cf07e63dfcb84929a8fdb34545bc8d130b4605f4a7046e9887e1ba469296d317011ba63b889d7313e098c65f46b59a06342c4eb8d048ce74e6c2aec53b013e0adc31f81bf31e2183ccb794ef0776003cc9b8abf0ce62dec5c0855d33a22de2339d803306e3092313d8f1009e01344ec89f1126e1ae431388cb2736600cc9b89e28b7316cc2d78eb4892b11a464885ab193111a62da85b10b5a321a15bc53b0d5611a476288e327a1081e48e8804801f65bc355853b0d8e003c1a9977f2979003e355853b0d8e5134260863f0cce130c103800f056e1d6404f996f092a0afc16285531662014c02a83371475125631f8667040e154c333809f0a760e14cb78b312de227141309937157e29540e08a4e856f18fc0df809f31e2154c598893903ca2622103d4ef037e027c15b98f113aa081a15bd4ef32de291c103c5530121003e261863f0a7653bcb3084c1113e65bc27781bf013e003c15b98f1040e0efc84c42b78a760efc00784c30dc206fc302996f2d3a53bcb30889f09de1d2c3bd91d52132474411e80ed056e20f446d879f013e227c2c09937157e154c59889dd12722794266817d0929003e44f84c3037e1814cb7969d0c7e14eca7796610982027c3a58581070a0efc0078207058663c4c9b8abf0aa62cc44ee893913ca13340cd85a315e9081e2a9866716625bc405a89c4801f439486f8157047e0b841a388510faa2024093800f0212081caa881288abb2e94c788b768a1700ac018826e881716c42d385b519110fce1f9815702b60efc8f043f3a3fe0efc0aa92e2878f48940e4916886770984b49948b1b350b9e35e8899326218bc3968e18837f227c205865b2a5211e429d86ab32de227c205865b2a520f1c04f81bf058a0cec3f6860f0e96160400097951d8a11a4c9b855d0a16525c48b88631162217c420817d006a07fc1c2969909da0fccc13891d0ebe1d9c35a855f0e3e0ce437484cd11320b9c6e843c78cb61b1cbd683c7125106fe19d809f0fda183ccb7874b0a76227c2c0800108165e54355865b1d8a11a4c9b855d0a160e14a9483e1006a07fc43081bf02fa53bc70596990b72380a2aec65b2a520f8401a81ff113e160429d83850aba366cb498861037e1674702455d84c2196ca9483e1006a07fc44f85810a760e143a582c5291221849d581bf0aba11e46dd455d8aba53bc6b5455da9de3a6c563855d1d290cee20599372f2a027c29d838532de19cc4748cd719ce0cec47648e9813e19cc13187ed0816196c2349795113e160429d838502fa0dbc431833b116233bc474808119c919ce20599370fda1aac32d8ec52f2a027ccb78cb719723304c01833b813e102c32d84690d563b14a4b8917067619cc1318ccb0e5a250444c433b90c24eaca0e840b0cb611a43558ec5013e1d2c29d860f113e1604000838532de249c66f8d351406332c39886bb043a642c145883f0522517419d833d11f1249ea4b89170d56102c32d8ec50c1e249c662862f128364dc2d38cc0924f217ca6a809f058a1cb4ca49497122e2184205874b0a76183c44f85810002) (q (ReplayFast.packedGroup 6 0x3d0a69fc2e1219523d647a8941033206bc84b4ad781de2b5a69ac1b5036e434a697c19b033e067488d4d2986ba0c022c1d17d251a073c91e4329a3164a5c0e7925085b3160c69441fb86520b640fd82a89a07463492981cf253132e665d8cb925d92d3e03d80770aa92c2617d876090b7216c5a781c50386452a506c2552a8d267e4cf89a1934207140e19144934345b40e7922c92c313345844941941a2682100cb5516b62dac1008b56905b340c4a089611059270e49e89c29a5b13447214d2ba56a070c93a4d23835606c40cc91c49a172da43ce8b6a998b331468581b11a45342e87181b925ad33169a192d3035e441a567cacf1a16455226ec4dd288500260a88008997732ec662911b032a4a9a67cc1a50372432265dc197036232ea5e9cbd31a5606bc0d5909e99cb339469691ce925b33e44968195213d34b60d390dc9a57442c0d391f4891b19fc347848c910b221418149f1888e27c40014885910a0c22691c1ad2215270e78289c293cb15ac2cf493993ca24e2544c70d0e162a2268fc19d2511347691e930903a24a3268bc10d32351c8e39287270e46386268acbaf05c60b7c9894009861e002256ec04b15b9342e0e591a89a130b2c1824d039282488a0a2c1670289283647a91cb032a42aa4cec17306cd23ce479899d141a63148de4cf9925a4702679d0d1034e470a677d27d250649fc9428243130d33a6047965699cb064c0ca90ae99b34f7c78c9a131e1a064c78b4cc5835e06648694cc3852e0bdc5ef4cbb835a436265cd0ed03424a22644d0c3034e46da643cfd51f9206947cd4bd3a5ae2f4c8ea4c7185be5f4a624c15b2829309e0b681112c7a0a5a610c01f030d2c7e6138b1f184242640dc91de984f309c0d681a9036242aa613d87f035606bc8514c21836e61dc8764b1fa1ce61dc8ec4b0396062c7a603c775023a63da5f0d1e321e2066c9464417885a105a5efc16d2a212f4e0da90e2975f4c5499d82e123e52eb660f838b1855000e0018032965f2cbc8e891d705ba47625d3c039007a00dc8524add809e2b7258fcb1f235a05448eb4b81809a012c9154b7f807200ec01b909a865307e419482d896f72dec0e181c724ed2dee91381cb25712de65bb84129513047c5444b778c0241a259cc04b16712d3e8b181c9243d2d360e6913e9677012c59d4b0382aa2c0a5a4c23d04864afa5a2cb45269210749a54b45884a10849a341f583ea08543018710968308fc17084a4967f18743e4961c9677013c0269248967301340249142964b012c5924b3580aa092c0484b2f9d3e0b7c17092c096530b7c1709240961f422485c81cf219d2ba65878ae8964b01248a04ab3848e2aca4cdc9dd13352c7e0ab8155029a48ba412c82521c52c3e58781c5038644ba587d1ad039e44ca073c0e722da03948714835884220d2586c1c90396463a581c15b029e46ba578d16d245a075496c40e781d6039c84448db91b62262328c43507ae10a4328841295df60ccbc1807515b112960ab84a495d344c48de81c923550abead882ae83d305540f44add8092453256bc0e901da420a567c1cd039249da566c1cd039246e2563c1c921892b0e07780ed21c9051608a814495730a8caa14ab3884e5cea296c52d029104a60ab966d02512a962aa84ff153f23acaf897fc9533059c2aa4a91807a54ca543c7070dfa058c0b8853694fb16a475e4a6b8eea1ddc2eb4a67a1d606849434a6185f21c4252fca5f267a08f498e4a5f847e090c98b4a5b94b6297c1228237265d297e52d932904764cfa52dc239048e090c9954a5783e2503a528c5271469291e11f97d6880b1414bbb96590809290e5b480b5185123ce4ce81ad11e528f63a18538945311049c64a0fa2e24a040e79230941b06740d09098933b2bc44ce4009850a00224d1c9ff1346070c0e39152817702ec8504a03854255724ffc9ff13463bda4ffd1572426075494540bb82b6425405d909c84f3054405d4207840e462c8448279230127e62c195b693e30fb4019449b843a17141fe849a93d71e7460b49e7978e1e645e449e5929e0e3c4be484982de04043de407d8e1a01f224dc0cf0d8251fcc2888490cf2126a4f1c0511675277e0f9820e93bb05640ae815f23ad276601380d893ab055c17099c293a3184cc169738939728a4bd049bf88fa598241ac81310ea20d24dcc0fd08625ee24dac1072f0d269eaa1824f0cd9268e0e28efa933f457493e81c92431265e016802704dd201638888050d31261639585c727891fb601487ec9297154c2a893f532892506098882d038607248b3493782fa2bd2494cf7f18ed249e0cc81932421248e16182c51b4924762cc94250d065eca47cc02d025d23a6c0b84f891b71cb4394872b1c3118d61618634919f184cb4e48c9919244ac856819f21b5232646492b5036a4732464c19b0346484241ec59102f20794aa8480583f609bc3f6c02705b11f460bc85b32bf91c7602a824f012106ee0f2817903766622379c5b303ca6332374c4ef2d3507d60fa82148d6b0b0c1c387d08ce718fc0404627836606b48f0460faa020702306d6c30c1a09c413c910c8c1b3d1c87d46098d0a19f41e082a88abb0b14130890c87e71ec446443e38e6654aa19dd11d240e069c97742e784f2181c065418d8e72063215bcc1f19ee05ec5ba420794be460c139908c8407) (ReplayFast.packedGroup 6 0x428c41390f694c7298c69d879d1a71298e3cd87991a6d197e1218a628cbb197c32e809087bb3dd432983dc823f59c41be826d023e00ca14ad17f0dbe1b6414a50858be2421205fc109017d1b3653f86cc988b2eb462250cb8d024bfcbab50af897e1b1cbd596eca1371cecb4a509982a605640af91aea12f27ec01597e2a1274d148cb8285266902fe16f80bea1131d6c3884643806e2b8c32150858bca4a2a838c04f009245d2195c11706560522830c1c5038645225d6cbad070e0e5463a4f15959a44f20c1c80103052b1e8778ac721250f661ec90608c33027430c48c59e2a2312837d0e703464a02836c0fd20da59820c1c36d0306175a836d5590905343e3cc879b1dbd341e26084c328090b6668382d91a1d2b8e8708ae321e141a63eb8124a0c310a47ba505d97ae2ecc1c38b84a0b730644bc8b86a0b30e247294f7b9ef636d41c88deca07b134427b4feba2224304187910095c718848744ab382be2aca1a5c3530ecd060e81e8feb09a22a4c0c1985506da176c36384c10986415c2519059163e0d2c57186df079d41661b685db0f12415c7d04efb8d4a3bea82bc4c10986221c827d4c30ecd333e1cc8ccea07b53f481bc4bf0bb5409e1c7839517453fae7f582b906da409c36c86df0eee15d405596bf04de00b4c7b4feb86da3fac8134ea78f363a9a7d6cfad18293fae26890372a9213dc218812d0bb6130c7f583cea06f13441e793ef09ed33461c5838f19a1404e13992c09c331644747436da0260db2021ce19008648e21afc36106bd40c6598875e8697545ca0288172abe0d2c12699230e9140be26384c5012140a60469954a0370914b01436da03617942f49300848309041b6502789a2408e7308578a03b043cc7b50138bc2404a80dd3730be24c1a809c5eb0bde4c0a4a8c95129fd402e2f585ef25d540263cd8b68a00f03dccae4fff992251ec6164ff99f6e3f640e28f5e9deb161c2c98ef49fe31b8c261871c9fdb3f5c0ca8f349fd70d640484fe1a3ee069c8864fd39f9a13bc69f4fcd9f9a4784877819b251509e60d38193216209e48664fcd9f9a47340ca90ac9f9b069c0c990da9f7f63c45ea4fa19f421e747d6c79b18313e8660a8799182d3e5e9ca997505d520c607b88309cdf39bc212841d23413e4690d915f039249fa677c85b19de261c8ba81cf24693dd636384bc9edb03bc075910c9ecb3d9496b80ed21d93d9607780eb22153bd6778879b1de93d8e21b98229ec3001c212841d20d53d3e19f990a9e8f008400f805100a6062466c8f45859e24c27a1c41d20c93d06003803d002a3e4c02581510216631a79fc30507921d82790c41d2fbe044a78dc5cd2fe1306e839948904c2306a1afc35f01213c5616282c31b353c3652980ca9e174e74af64f058b863beca464effb366653277dc69d01951fb601499088d6b1a8435a407f920a01fccd044578fda115a75ad8751d6a49d40e491a69def4504142922a85a311541684b4d90ea100a4ffc9a322ea48d40e792849347268c8b281c92441268e0e281c322990f1e4d189ff078e072c5a6461b8326186a774cee51fb63e740e98f449dcb3b747dc81cd1e813b760e281c71ec1165608585949db72d7c2da8bee9db3135c9d64ed78b5216d460245a596d21e6c5b6440b8b4a102c6484019877a0062761d87330f53756aba8dd4933705544cd49a382ee268a523c76f3179248e0ab8a468b7316d42dc46239246188a000c74b000116560a785948c3b012430e4235846a588a245c77732f10dee0a6848a8237046c1bd49d184aa2742595c9e116551266360849889b300b426c49db8d82276a174c71b05d13af695f827321c93ad60e581cd22a13ab60cc81951e6529f62058a7c9d47577ccc04e9f8b22161c6b54e79a16609cc9144e77a4de49dc310924c9cdf4674210919a9cc3175c2ed844f2f652d265a492bd047e4b4272bc0c1010e0842719d6771a7d37fe0aa81249a7f37fc69f8199035e436a69fd28b034643ba691d0971a7e434268fcd1f1a464a2c0d892b49a47065c0d293069a3f4bbc954819926d906de71981b71a3e477c0cb91ca9a3f348c0d291bc836f38cc0db81a91a3d38ce71991d91a464812719c1b725da064c9534e1982b6053c92e49279c32249c945819f23c1249e49381ab2399386695a921103264c1a705d7191fb137fe89592b5032a4c1a6f8c27104ea437a6f3cde7032e06c47da4de7a09e06647d54dd5aa8608c416583009ba70dfc1dc49418a322c7a16ed20523fa0b748f548f5928223d46e990c9036a46f26e9c1a3033e42626e8c3911b8f0e346154dbfa046408414b4db7a27642440cd91669a6b067c69a4d2b9b6e34ac0e381cb244536de944923903a24c1a68ec0f72a4d30860bc817b1cd12a766108a9c9a2b0d741e74b7bb356167a567cacf310d2c364af901095e32dec68e461b834e186a56bcb0d15e1039e56b80e699133224c37987a991332240d681a9159a41f2644d82530e20cea586cb0d30d24952478c8f11a2a61d40e58c889a2b34540e681cb035644ba68ad86b036a61b2679ccf3032a064c8504baf9a2a2eba6cfc9df0d3136662b595689453098c514437b813a0dec0c341b7836e348c0cf92809b2f07dc1144c4598a230741c78c44925b24b49cb4d159a2a47c416e91e6954f1c343858aa6859f0b3c79f4d89b41a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x268c97d9235084658b2450d26311be1e6c6298623114232aa46fcc8111be31cc6308a430fe9498e616879b18514956574861b19dd46ce8da89872366069c85f493b905a06662f5819921ae06bc94341998332068c875447782fa327a23ad661244e24ec92a818b08ea04ec3ba81b7075e1e4cc949559018e11dc78594f3199d11d63ba83cf0f2603e4aac95f728e2498c02c8474a4c712bc23b493ba4aa3e8c8f183cb074a0f3c0b5893aa4ab460c2ec524d9e0606da89fc9df2872085a868c4cf025e547c29c4a3da1a244fa369c59f127a333c67c440f881e28f225ac4b50da614e43a383b8a493161c2c98ca0a483163495345bdaebe19442de523d87762c7a914c4791449489ea7783a4a44b0eec4795219899e53bcc839218a44302043298739099e5d7c2a5993a9e873d0c7e6521f877a23ca8e3c4cf2b0e14d2788d0d5238e069c9424d3b9a763c426c4cd891f853396781836c91f308bc118808b11f12f7e3b984ef10a62f7a5f0cce517c1486e6758cfd198e0a2c6984dc18dc61b1c26443f39b820e341f94ee794c60e4c6f548df9d2e3b9c7338d2711be375a90cc6ab0dc61b1ccae9211899210c427c4e39877e14ea71bce390f3a38da8ffc08f099147d68ff82289b2347d46c88d8ea3eb1e6c3ce8d92a273367c89c91f5033642f4846800921fd36463cc8d90a36b46d40c992209e8717a42f28f109e8340cc7a18f40a3ff195c11851f9a5ae2c9491c930125ee45e4944810b0082108c0749504a3e7065489251e5a836002442e45258be2579420f842325e510be2958525085d478ea7780c4a387133c8f150d1a1a206840d991c2a1a342840ce90d0a3bf00f401d93248c6318c4d034bdf8a362f7a887d1f9221e06d49aa461781fa185a65dccbb2541474e9aa92a10342444a8d8d2392186065491150e5a362474c87251b1832e06b48685139a36247b489c800923e547768f291fea3a7068493f51cf847a090c11b930aa39305accce400da5ce00349785167884e108c9b1511b9b2e18f2837c5350a6e1d0c209400da5964b0400690e6a0b3109c21292f49b5336a482c91de8c0f4b1430392f493bb27748e94cf9a236473c9534cbba446459c94c8009252932e665c8cbb19f241ba28ac51f0a2946ee8dd81b1035646c28ddd94724cd45f68bc92cd24724b8400492d6a18f431c0d391ba9a7734ec8548195239134ee0d3819321ad27764ee909d032a46fa4eec1a7032643324cdc99b13ba4772667d17d1a76333a8fbd2eb23ee4a92906c08d025d477696f815702b64772905c04b00924522902d2a52232066c90151fda36248740cd90bca3f75cfc7e451f7832a4462809d0e720264b4a8fad21d22c2002494951f1904e09cc8f451eba3b24d4a8f3c255041d479697181a72229478eb8784ef0a6d2de689c819322c110be2178b78a3bf36a46e551d9a4060b8498f4937858a24da8ebd3690a0a49a28ead2a9240e066c88e51d181f6556423b51cf83364812239c4f708e613e28dcc1592361367e8f9910703364a5a358d69d04aa1ac46cf51af82d2544223ac47509f909fe10286a104fd46b62c985911c1138662c98e18a357527cb6951a984c21dc4c4d51a38f3a37228d0c9011122244c3174937899a24da33bc3890ced270626685a31381343e1c68261016a1a9c9c946778b0e19da34dcd0f0d363b8a6f5cdeb0f321e6c6f44fe98b26161c7784ccf8722333a33bc4cd058605f433b47158e2a24ba6f5cded0f3a37aa470c1b326d10d561aa88e11bb2024240fcfe9103d45f669d917d1b6534ee1c98389072e33fa3b2c53f0ec9337e69d8979072e337a8cec5010a12499233bc6772ded441602880571ee903160629913018d438e88292d1035e4cf2867d0e3233a06bc0cc90cea33b4a640ca910aa1c749f496b81a321c5463ec32918f035e0664868518fa31e49fa8cdd19b23fa4b840d39112a33765ec0d581af2141463e0d190e4a31b616c0cb81ad219d460e25f9660a30317dc35d818094eb1ccc53a46ed84be110c3b786ed0dde1bd49c899328ddb110c3b794e7288a22bc376942c9fd30e5c1cc8cd49a7737b41c98d3a9a43372c1c98d1a903f373c1c98d208dcf098413e881f11524efc7f445638dce158a8bec389071a33728bac70109f145ce1af876287e709841f9827c8ac71bd437686f70cee158a8b4c0911536195a8b2c8cb0f52294a8b1d49f284d457e9b393650a06498a6d4c397072236a2485c90b312d0fd635883f49dfb1c6c77e43f587ea5b1a33bc7710ced24ae37f892aa2bb1b2415c97aca2ab10941f44fe18e6e5512679ccf31fc13c2eb958fc891db3c2c47642af84860aba330c3f50cc1454e7ec8f77034e3cda3f8c7f126ad3f868eb90e5033649fa313cfe125b10cee313833a9a3f347c4938e0b198545360fc87ee8c4f189c87781a9215907f613582d503f9452e88281a723e13e56a7e962901860284cd54a07a06a3d7c8128f950012281a59fc049167d00260748008a28b0c0c8a1c7030ec144fe88791f903364a7289dd5250e3a1d82888d4812f661ddc341868b089260ca880d28103a248c287dc5030a0248d287cd17103a64a0287bd9c532491a2604a868886872534b358342a1eb00e4ab2894c86870b7c1a140138476004a86fc26d0159437601c8037214524ae386870b1255434e129820e904f) (ReplayFast.packedGroup 6 0x2494380857d089e11542ed80e10a2624ea3fad71f1e323f240d98f668457006c11583ab0ad6176425f87f48457006c11586870cfe1de45ef94672ae60f14cd186e297bf5b8c4954b139a420e5c1cc8cd28457006c1158b078ad61fd43bc83ab0702279622285d88feb50ec4f2425d872e0e6460e422b84ba1e2400d87f532fa1de41e183c507520eac1bf8ee7221e2c1cb6083812ae6519ccbe87792cfe040403b8b132c9e08ac222903d0bb108ae27e8d911b82132435484a3215e085cbff8031045646546f585eb23b12c4e1c087790daa1b6c5898699093e1762583d4670a2659323fac25d00362c7c9f7810f0ef20f3c304c6d90dbe273212ec379003504ee2c88593190503163fa879b0f3a32d205dc9872081006e00d8b07123a182405d82bd2fca2c1c00d80c5027632e42b489192e1e1ddc9c483c1199e47ec65c8581032e333c37082952d7e09745bc8783196232046278c730d46286a5bcca670eaa4d62583c60900361ddc05d810f2d8a514c2ba8187125602a4b5f4a678ea61d449a94a43b32e4b7248cc4ef222232e2304c0bb078a02ec00d813b069e18249c498608c1302ec00d813b0a320d3e479856b163d04ee1de80bb803602ec304813b069e4fbc062408f811a023c1b348a596f245c21a7c0bb069e18241dd924c90d705e49408351a43a07248b0434f8c1227b401080bb069e64a4a71434f869e0d4481798548c13006c30485cf01760ebcc94886b27de05ac9c491ff06cd21ae05d8609075e64a4c87801b10d648923cfd3892421182605d83c3114a02ec00d87770f3e05ac2689389123a0e9466791fb06420ee448c8367011e0934c1186088f3f229400d879f11e524660b5992923920d9c0478dc0914b02ec9f7801b10d715ac1e1923c8177006c05d88a510d6173c48c967e81bf0384c8980de849f039c66c892d19e61a64121899b1a761d542f880d710ba0124521828513ba093c6cb4a43aa1e15046bd4471acaa4e24cae40f9883a108c83140bb90d6006c45280bb01f2519c2388f03302212fc06340bb803664dc05d49df8eaa057c6f2499d94c647c46f548a19a6a428c0d191c481772284452886b0176006cb3f8171207a15a4b3f9573199e367c3bb8a631bd647c410b89df0bfa1aa434c86c712334e2481448df9d4e3aaa452c86b03da006c2b580bb0ae613da450c3bf10d7006c1e7993707491e7e48e83a48177006c05d879f32fa5b149fa98830ad615cc04683cf074a54c4a9e479fb0621e7a3faccb10f3232ca3cfc01b123a1e7a3dbc243047a4c6a05dc7b732fa02ea3dbd38900351e7e1d283ce8f07079450740c5a7120312089c10f13d9006e00d83c1022511de23b8c728d6303fcbf24197a3ee299c0d6819721ad044e00d818b02261ac4369c3c5243d1ac6089801b03160f141de924c8227006c1de8112881f103c6408c6118e61fd464f46358ea64a7c89481952609139e2f884e70ea21d5497244e7881e2b8c656411380360af427081132fca062c65c84e7075e176429d892089cf006c15e97e509c2044c15c83b90eea1e4429d818b1972333c2cf91fb09d21ab4237880482275f94b8780c1018e59dc8f18029004e1ab41d28ccf2cca04bc905808d029605b40898fcb0be24122089d783000e00547bc8fe712565bbc82a972d2072090200dc01b0776044a23acce91339044e089801b08ea062c1e188f28227006c23a818b011213840899929075e130c2ec44e18d8a1b1c2ec4113aa2e00840b583a50d561ef43714089aa2e0084044808732520ebc68385d88113545c010816b2e1e643c65c84ef0a76167c25f86ad098a17542ec91690e7e434200dc01b010e022408983a50ee61aac26185d50bb21cfc1d883af0d8a0edccd184c7099e2ddc52284571009103e5218c8084f31d1c19b4113a9a2006e00d8279022611d41df853b03161b4a00dc27928e22294a33957300361dd40898475075e1b1425f99690d5a668c1df83b1106253bc20744b587260e2467e440f831628f46678d9f240a1d547f48cf908de1ac434c825d1b2e44e42078dc91a8236849e98db0881f47a451e91f10c6a0b840dd8cfc84f3006c3ba811308ea062c1e788f519b20e941d7879307621e443c190110176039c3bd892d19e6090c66c88f50eea1e2c1db8439320e23ec2e884a3100a28d427084e716062b7469d8ba70eaa1e7c29289190a821eda05dd227079d006e23a81130bb202eca388e3903160e946678a3d240a1d5425f801b0b3e33e205dc1130bb2062c23a85d7079e0e9447a84a90f0612ac07384a319e624b412184ff0dc612fc26084cf081e1474276854d16062e9c7f889dd01762ba442d861b10ba506c083830f160e073c20e8f108177062c4ee8cf323ca12d43cd8c8104f2290c05d44b5994631dc6428d0f1859103e6798d3b133613e43aa89d116fe17c483895e5083e43a4788819b23b5044ebf281130f221e4c1e783a508ea0edc355843929de641cc1185d1093e2f7444f83b12e1e0ebc1e783a50ee60e140c584e9100a103c16785fd11be1d542f88fc4881f3f447d881951e61044e2eb970f099e1764bf283cf074a2f7c20784b509fe123c3b98385024211d40c586ab097e1b8c255849f0982128c626863f01ce597c29c87470f0a0ee4279828104ca5b1c8f38669037e08cc450899f10b60ad441b886b0226)) (q (ReplayFast.packedGroup 6 0xbdc087818b0c2252b42b987110a36620ca2983b90d92273432695488237176ca568089073a1fb4053810f030e007c127844d05ee620c32694ad0316514c4ee9548814f046c3ba8925014d18d6535849e82370eec0538f030235122e30883b8823723fc044839d013a1fb4c2a811b03160c142458e5688e31dd43628470866327942cf40a78c6a02241d180a705eb1dd43bb82ac814f022431a824f07460bd419887930762029c356859f0b9e53d2198c2f501120e7431a945307460ab42b384ab106203dc21b879e85eb0ef41dd8089073a18d4a29824f07460cc43c982f51656167c238c6ad08de1a6217ac635049e02241d182f5319e167a17ac08907460e74127863507760ef419894530f2233cc1d7847107621e4c07382db0ace15a42e782f50e221a645bf82cb2ee2597cbcd879f17c234ec27c808715661a041148b3a8663039ca298cf3125a090c04482db018a0ab42b3856906620a0436482a9056a1a6441b86a928ee1f5ca008305059a367cbb7899a9b3f2ba430d837b283518d6044839d049e23d40c585730aea52b4c4180890c6a173430883b90d921a6432684fa8c6b23d4a56818b310618d432686430d8a127a326c6a90d5a5bb231ac8f5031615cc27d4607a60a18d4303864c9a13091c11c823f2621197615e8a9b0cba10c4c764aad9c6e1e643cd8e3493bb144c5ee424f8d1a1a54836824e86831a3434a86852039093e1a080890d2a093c4e583af05ee0bec3468685073a0e8c3c883bd0762301c661871109d20664683852b014a40b2295d1b1231e20b4295917d19760c3c0ca9102849f02241ce83a306822ab4a2986950f220ebc1dd83bd076211c412780a5331634241374471811259e4bc88d9f0291093ea2986970d1a1a54342808933aa341c4ee8471049e367e59592290b3d11c658180e728a624b467982430d2a02246cf8dc1059609bc015978d08e22cac2cf845908f2379429591e5061e46ca6f2cb0301ce24b4679824324a911c623885d49b831c4428985670ba9367e2e789209a0f1a140fb91f4955b1a3434288f50f22301a1a0c089155a0d0417b83a305fe0bec1ce83bd1a0e365e05282a12059341ea2986951396348404482db055a13bc6cb85db0c224fa41dc829f09e6341a6cbd9d5087213bca298d210d1a1a1404482db094604b42798ff11a0f06fc6834d21933e0312683cadd1a6a149407382431a420c2c1dc82811a0e543a69aca790189348659c80e70a4a5db4683c0c519a7216c211841d13464bea292c15b0a490dd628e83749073215441c82b494071e7473e434181120e74556945307460eec1de82ad0ace0d042558a0286830314679892d04861a5404482db01ce0cc414083ad053e0ad44ee883728ee0d0449f899b9a76266c3aa8346868333cc5818ae90682186c187941a866303141dc8d912d2a0cc4bd389dd15d20a1430d885c955b1a5404483a3155a23d44e58cd31dea24ee2ec893b0189334e34b97b2955b02241ce868d0d0a1a540558187021e047416687ed04de0eec1828ec53336184c7134a99933a5afc237859e933b1ddc2b496be8c871ddc9f8422b87263142044c643011208ac25f94a68113598404449258d8a41b247fd66111f312fc3f1c5d91db2176a30cc1e503ad08ae044822b2fb205c4cbe86188457006c04483a706f21464c9794e281130224386822b00361a441c183a907560e7c1df8cd92e1e031416784ab01bd12ee8c69370814f1a6425d80a681130224321c3ab003514ae630879d18c5035e9d08920811f1aa4b634089811260c429580d7011255cca338adf0a7608ac00d83a9078a190c1d396712ae6083c04780c48c8708ac2ec82ad097e24f47738cf8811f55c49d095f3011d14ae044983101ae14ec06285db01120f1425f822b01ae006cb389573041e0e9cafa94672ae2608c047cee7133a0ca2044c0d7045623cc29586430456006c1d3808f325202249d094a70991190e06b822b11e65c3c00d8779079e0a54a1d8ee70f060312295c0d7045623cc00d83a70a5618e41e091c92a2e6754afc4639a1ca64b2295c5db0d8e08ac06b8cb90bae15a42b3801b075259c41d390f70ef20ce41e796bf2986128c1be86390e921c42292c15102be48da24fc5d711fe176a1bac43715310386363849f0d31035e00d839f074e0ea41ba837707760efc1de80e1055a035c15685670ad208ac00d8779018a36443f185db01be13fc38887430a5623e4531970f14f2267c0f28ef702a213bcb2f86330c86079456e8a79133e090c07384f30a4a33bc05a90ea8827023420947e3ae1e0ab42b4822b00361de49d086c70d3213cc492874909561b1c062822b133e039c42d803d0db6128c31c8add2d9e29e453181e50d3639e42c192f9026a1f8a53ccf9114f245bc0e7922e94f307140e191468c671d5431a42ad9242176206bc22b19e624b41218d91018a006c3bc85690ace1c443198d3b13361d5453181e5055a035cc17885c81af079406b8049019e334c9d087490d36597c30f8541155a2f82319c22b19e624b412180c5127e146c58185db0e9233a4b2a98ef09da085c2558ba7125a039c574861b28362c9442e81cf050a432493d927914f218cc13992f9296d334e7668cb38f323b2a070c22b11ea5c3c06280e10bb212fc49e893b895620b2070c0c5045623d4b87801b0ef2) (q (ReplayFast.packedGroup 6 0x347a09bc1a5093e05b42a584ef01fa1bfc33f878506be0bec584812b22761b8409b94810dfe1c34bd082cf24923e4c7ae9033201a00246df435f834a127c0b684ef0cfe1e14a4080fd0bfe18045558007007a5c3c09785d5002a009cbf484ab018608cc1678459249241947ea81e72f1506961af87f5101a06921eac6e10ec10d7e02c800f1e06139c8a98cd9093e152c343950103821a1ca8082590bfe180424f854b155610dc37f868f0e1a11a425e805101ee0f541d2835f1e7d139e78184e68a5713bcb7144e79b32336224fc49f0dfe1d8c25784e706ba4fba293cfbb1f923c641738fdc89cf1bfc3b184e707760662273c705125612bc0b586ff0ebe12ee24080fd2e4a1ef224fc1010dfe643c3b1448b82be05747e244719fb23edc0ca8f368867682480a43d58d1e180c300818515a50ab67e881531ef90696785972b1f3606747b341a3847a08dc7ef4199ae7e47ec78c81a11f3504ce0cc8f191faa068c7cd40d7871a1b9a053c0430112003406b8133034a029c1d994608267010c06b800d026606962198775139623ca099c4330265035e00680430112035c3bc89cb126a55aa06bc00d0086035c1ea84710ee61ddc15681a488e311c40218089001a24d44e595d1127e2944b5a80d688e3010c00680d7011224d44e595d106060b340a08085018d0f5608a89ec81af04cc4798cb902c2043427784e913965e84acb97fb0ee61ddc06b83d4826752b4a2989cb163d003609987750d8a41b400644338d8a1dd4836440f81f64744063419799a6103a099c133001a010c04481970ef20b241c1868d20d9065e0068f03032d103e4cf8a7910b6090c292803d2a1d065e0998043032e06966f38fd71f3a06947e54197811204cc730800d0cf60ee4364906c8267591c00640b381661e743cc8b4a81672d443cd8b46801b003415d82b9057a122c02180890a760f0409987750f221e4c1d783ab081e32e431c84e909de1c445308197057e0b2c33686df0dc213cc54c8b0d0c6e2ce413785250eaa0b6c15c86e11a120d1c42a801f0be206fc15d82bd055604b43cf9797083610ac26080b30a8e139c90d8a59198e34c424d8cea881f1dd43c881110c1104ce006848b0086022429d840f197204cc15d86df0dc213ccb0f802303e626742cf812d0f3d04ce0218089001a0f0415c813306020b241dc40b390f6106c21587b9016643c4571864a881f043ca56860882670d2405e400d8086103c65c848b011213a400683ab2abe0b241c18cb909de065c27984bb0a760f3ccea82fd2c6e10cc24f400d8086103c65c848b09de065c2798089025a12ec29d83cf06b20bf429399d502661164817847100aa14ac2f8800c8267149c0448043081e32e424584f3079e0bf40df834905e613bc0cb853b09d212ec2cf87770e221e441dc80c5050214ac8b3878314c62ab42f882a31cf204cc9fc8b8131d6439a295ca630be237c2293c0430112122c1e782fd05e6103c65c84ef032e13cc29d84e9097658dc36a843927ca149c2cf8921162e256c2e94527a7ca1ddcad68711093f18b4531869b0be239e42828df125d1103e24594ad081e010c044853b079e0bcc46c834913ba127c1d5804324c23314062852b14c6149c805452b998a6174531852783ca37c224fd4ad0316620c1a085732a921c4432687913242190a245c04311e62c7c207cb0728a5010e1df8042866304ac55042f58d0e19fccf986e2849f01ec03c99a283333ab47d981af1e2d046e08d8fc502a23df208dc14f02b63e12021c0890746010c00386870e1a19fc1dd83bd1c261b8cced82330f9a046c27f8199075e0ec42e885cd2b2e53d4ab4821f189a0b3c27792491e8232ea0ccc089008619fc34383bd0dc6676c21c811b010e01e470983bb073a001c1f08199099267642ec41998d0e1a442e584ab097e55a4154966115425b841dc411b808619fc34383bd0dc6676c0438439000e0f8408d85d533b2132208dc11b0086384c1dd870d0cfe1a1c1de86e30112676c3e697a12c320e8c2e784ab097e55a449e859f2cc214aa08dc0430e1a19fc34383bd0dc60224ced87cd2f42176c021868701120ef43488e1309560aa41dd839d2c320ee2021c3bf0085029e29785272abd010e08d840f0086029c04483a305e9029e3ba88f88087103c04480a705ee093c1ce83a30086022427487110f220cc4356849f1c9e122a021c3bd081e046c04480a705fe0bdc17d824f088a277402189250fc5010e8c78199219e090c22286ad13961f8c021879307624fb434c94f50baa11b441684ff23be18cc8fc440f823602241d1840f0eee167c49e8fd71f6a0654b308f34881f0ef420746078dae1b72207c11b0112029c17f82f705f6093c1ce83a3070a181c3c883af0762272c661871109d21344c17840f0d060384b5985d4881f24f441696612cbe463c79e840e8c6717c48f992ae8c0f272c303859f127a24ea303c9cb11fe13bc2b484f3133659dc04482db304612aca7a965f0836176c15184ff14b6031453181e50a8e3af496845478a4a18cc1a3885510b221ec45385470c0d266e04482db2cc2597c69a80e71a4206fc1218525018a18cc0f28347164a160c82c941691ff23fc8bf84ab302123fe4e5966113ba066441680c48f3f0aec817411b814e02241ce82f7031652b42b987110f22046c044839d014e) (ReplayFast.packedGroup 6 0x48c032801f2e6203fa091c065002e25f43ce897481ff019400b8043033215ac1b540f99f12005c127805700a617f42ff895d12ea25ac4b886410425019607c83c5034a03fc03280f90cfe1e1c12099e7024506961de80f881ff1b8407cc0ff1c7203e4cff406589de019207cc0ff0cfe1e1c07f8f0301f21bfc00b945f04b218fc33f99db011657341cf82cf00ca03e437f870b0e1a470c9fa98b5034903fecff806501fe0b9cbf240ff81fe67fa0d2c1c108e103fe19880650f7e005c120848b05ea13bc0d2801700ca1a1c27782f506be03e437f879504b2001c07f859f1242116410f981508d2261c83340ff802e1a1c70f80f90dfe1e5412c80650d1e1c2c2bf87b301fe16d406240ff8d0e1a4415486ff0f2a005c812900f1ebe0a146c8406585360dd407f806486eb19fc1ba878707e267fa032c06505350fc61ba870d0c0617f4ccd8307002e03e437f86870f2a0bd41f84375877e0a6e33f83750f0e0dd407c829b002e1bfc343870d0f2a12bc2e199e706060fc6ba58dea86eb0ef414d424181fa0902173c01712350a6e343867f05361b8c00b99f329850a6e33f86870dc6005c07c99db0e1a1f3431f86870dfe1e5412c829b073e3c0c16785990a4d0b3e3cd80170bfa30245c18fbf17610a6e00b80f933b6095404399f30d0e1bfc3ca82590e161c34120843306f20314c5a8cd91dae1e6c1f8424181f212047ca859e8247001c2fe84e7093e17c483a8f3105ce3fba07cc0f9078a0dd407c829b0246174c27782cf0bbe679c120437581f2005c1ba870d0bfa180c04485df2e220c022efc3c101f1174e1ba867f0f0e03e41ba85d3002e1c342ef830333ce5d2c5d9879d1761177e07c84af0b87040c2e145d3802e1c342fe860301125c441834241834a005c003803d07c217f481c8c09341e02e42f8907504823fba2e1c437159114ae0b989e286eb0ef407c42cf8dc203e6cff837501f267dc27783bf002e676c045996f27ea005c2fe99db010e010ccb7970f189a156c1cf863f059e2d5c5b28b5331e22d6a07cc375306203e20d1c00707c217f40d140f981f20cc600b82f5079d03e61ba801700861a3c34899ff05ea1efc27799db1c3e0a6c1af81a5010e022c2ef80f91b323c0c245852b0662250cacb8f8b01590cc600b99ff33b6021c62683310ab712aca84452b800e00f4b8783a5025e0ea4b58802701b20b3c4018d8886eb14ac33f87870a56005c25786ff0d0e1c1433f843706ea1b8ccd18f03010e33a490c84ab1b322a9a2a3c15721e914ae25781ed33fe14ac25780170bfa17fc21d9789079d14aecff8017095e10eccd1870d0f9a0dd43478d9915120e9478183a9305e437a219c70d0865149e0c58cd887930f041804133871e170a00bc01702660b6603b807503d504ce00b81ed340a005c0808133086e221a099c01702de04043de923280c717f47f980ca8093408480682851eb9005e024806305b21c3400b99e70601005e00b8077004204bc031961705b2005c02481330c89005e00b855300c61bfc16c8761002e10ec54d42d98782018ecff804900c6005a024c0490dfe1b847fb8760826f17f430183dc80931a1c33f86e3026e005c21b800707c214ac0b68049091a131c3339a18809314ac3df801702da1d7409b867f0f0a149c2ff86010a962aac00383c90cce278c024855b083a151c16c85ef3421151e09b85270792122c1af80170e961a3c38585fd0c0252042bb894b2f020b6c08d85468ab717bc7e7452b826e0162293c1372042005c2a58fd50d0e19fc37180070bfe18045559065083a013c05c874b007a1d74819815b29d20c2c7a9900d2af20c3c7c943c9ae4a003c1e44433860a0e921eec2ff04290f26b6b9481138504de00b84ef0dfe0eec1ea86ff07761d841e4868707ba04dca8043dd84b21bfc1dd876107921bfc1dd8761002e199c2a584370d0e1a3c348870d0e0a0c140078e13026e154c4f183dd05520e941d3837908d255e47fc8a06826f0eec007870d060a1bfc3b080170cce152c09987051b32154c4f18f03074a0e9cabc813687e340d47fa8b411eed0ab65198b3d05162a2a00bc0173409048e02481230bbd005e257816b002e0d749fa41a39f76683c45b80ca802f12bc0b58ffd34060134b9186ff0ebe1b8480f81a3026610cc1dd83f1091619fc3c386910e1a0e0c003803d12720d7400b90572e1e03dc10f82ad059e03e44018d892a1d0fc6003803d208e3ea41f88f291fce4064801842304e601342ad44e7800e17f429344bb8f322fe224fc5f1208d122e05c8fc301da3c62219d23302d61c1425d892a81f303e400343f19f920574823435f8866682411e8fe2855b1f1415641a589160fc47e84049809e01247ac41379e8a2a9a099c49f03da127c0d281370a561bfc09986e1149904ce24f81a5026604dc68a852a826f04cc0d2849f09de0d7cb6b8953093e069409984ef06be04dc28c81331a290d7e4518c86826f127c0d284ef01fa04cc37f86870e0a5c4c48c835f09cd04ce24f81a50a9613bc09b81332ef6069424f81370a560bec08d85ff0c02152c5559707002a001c27785d3083a0bfc16d874b0dfe2c2437085471692297cd0481af1e45174e7e78f2f035e41922a3c007007a1ed442b8347202a682ca5b4137834a68d40d2849f0a9613bc37f86870e0a520409b84e78c1e)))) (q (q (ReplayFast.packedGroup 6 0x90c69983448f8b08ec3aa925e88c3118476e8fda8f7f2fec5e48bef10ca304a153d4f5054e19123dac0f72a051ece1bc83ce8f3f17dc13199768e2305fc9eb440f82f605f463a4007800e103a303c0070c0d185e00386168e1b001c89f4635800e18d2385c00710090d060038340801b001c00640a7800e029a070c00701c1145600385148e0b001c8d746ff800e25ba37dc0072f4d0a5600382948ddb001c84d46e7800e393a36ec00720d91b5e00396948d7b001cc7b4699800e330a348c0072f511a3e0038b0c8d0f001cc5c467f800e59ea33dc007184d19660038c068c97001c5774645800e257a321c007139518e600398328c67001c33d462d800e37e2308c0071061183e0038a44852f001c14b4609800e1842301c007313918060039980889b001c22644d9800e1362055c007015517fe00393ec854b001c15244eb800e13aa222c007088917f6003955e8bbf001cbc144a1800e128208ec00702390a76003829c8643001c19045d3800e5afa294c0070a51165600396b28a7b001cb3c4527800e5a5a28ec0072d01144e003965e8907001c24144e7800e4042257c00711ed04460038110893f001c2894493800e1a62246c0070e21122eab4833a88e305eccd24469800e133c3bc8abf031a059475144619dca3e720bac0f902e9117e5c3958f176910ce06782631cd908361068f48880b0f4c201425d87220e6467e422b84ba08ac61543f1805600c42298a8287d70b04ada41a3834662d21f2c35d0ece56641ae870313a20c121eec39d2ad50f665c6930f16dd012637c8048849f093c778432b87320caa1bac8f32bde22921afc6bd0dd90d0e8138b7507162dc2198cbcf07162ea2195c391183d0bd669d875519e50b9e73d838d1a6d0b66163833685a305e40bd8e66859f299c5bc936a8333066465a4175825a05d214dc17d12150966185813528c248ea127ce7b1dbe38d4abb8d8e849305ec494416b800e05aca9b908884833c54c36423b847645dc0e681cb229d08ee9399302843f44040e381cb2439084e6fe8ced02f255820f3c39d1a2906967088dcb067e3b2a0d1c2d10afd06666478c971882318c51f8cae826f001c49a4123897e432a08dc157068503fe25f83d881f30cacc2740f18cb262a205dc2931a0d02e639986fa81371a0c22f40658b5625b2031c88911850126397889a808f25040db4017883e101200ac23f13a9004e2108012800f005407c807528e2001a00ac0150cfe1a1c07c8437000e05c454d86e2802b03e400382e728e1001e00b800707c217f42ff8603009201e402a8057049e0054d108fdd16460844b8640158092005c2fe85ff00c600544b589750c8225c200ac04900aa005c127800700ca1c144958b4f09fe011c031809b200a116402980150246015c0d881e7008602ea04dc07500ae015400f80070bfe03fc061859108c23c74797862112e1018e0248053002a005c127805700aa001c7cc906b029e018c22c9005130d018e02480170e0a01944958b4f09fe011c09185a1049e01d400f800701863cec04d846112a9011e00b824f00ae3d84029801500aa011c0328007007a3e4c806906520f2053c11d83d30c4201665a687a68093019400383e100c6123407e80f9086e116400b85ff0c0202e40cc8fdd084a01640b68bdd012213fc02484bf30263f3c1e983e510da21d42019a2104922cd40d1404981f2019400383e100c610dc24680fd00b205b40488233002e02e4b6b8f9b29022f740cc8fdd084a1164024803d0bfa17fc30081372e1a0fac43888b50c8e03c45fe8969097e1564c098fd91f9e688428e83d314fe005408d953281e3001c1f080b903323f7402c806500c6123409b970d002e03e45ee96d7290201242fe85ff0c02161c25f981301e23ada0ccc0b9000e018c22c804901f2005c2ff8601342a0694a91825506be12fc67498131f9e17847ec851d002a046c4c340f19f9e019400b86ff0e16010c705853d09265c6c4a1405980ca0162031c0650092018c02c8017000e0f84347870b0e0a17f4b3080b91e3211840cc858717be06e47e4804305fe15dcb868e92817317bc024409b802e06c40d78f2900863cda031c04900c617bc7ee4063802e03e4032805917ba0124173990710a64e8c4e1404981f2019400b8007007a0f847ea80b900b205b40249079084a018c22c848d086e2f7407e96d709fe02447d9823301363e4c025814f2a0a165204dc4ff00ca001c28e8f8d128641dc832809b29e2124c7ae406380ca03e402c816d01e2598403140f1886e2a6a031c0651e66001c07c805902da012483c84251faa02e401e85fd0c06408403197232066056cb348249201a013432f83dd2099018e032800707c26794031404980ca3f5405c8017000e00f42fe85ff342a0b9c21d81a520425e2438e823304aa40cc806815b009a087ca5b950f04263fcc1408049097e03c210fc065000e107483296f310323e3475a8f5d00123e4a109c065201a01348108007007a52dca878ff32bde01220d2c0172dd10666796801717c503fe00b85fd0bfe2b545688641159503e6400806581f20b6403240f980ca01d400f80ff01f213bc2cc80c11e8d03e6032801701fe048c33f8787008603e207fc06501fe048e00b824f00ae015402986ff0e1617f42ff950b169e3e3c5808afd15fe190483d9a2081ff) (q (ReplayFast.packedGroup 6 0x276a415c79d17a918961ea83ab0c4a1dfe3ce8c728c4b517c38196a107aa0f041de83b1075e0eac1e287750c4a1dfc3ce8d608eff187c9ee83bd043a1dfc07c879d19fa39746d885af072a4cd23bfc3c1078a0a541e387c5047639742f885e504b118963ba9579052a3b0c3bf8eb509de0c0c3ce8cfd072a36c20dcc24b03710f561de83ab07aa14ec63a43d587560f5439e81d90e7e1c7c1e083bd07620f1429d8cff1cf6358c72f825f043a1aec09a884d10565354a1983150ea61892320caf110622b3a1eac3ab078a0f5225bc3bd078a06dc00386d287ab517c1ea80a717ad0f56a2f80a7030103d6a3780f501b212dc01496c8855b0f041de83b1075e0eac1e282ab00f601e4029805533960ab40ec8a11132a29c410e83d515621e7455b93cd0cd22aa43208a21259e072492743d594ba288a156c3c1077a0ec41d783c5055a0f5444d853b1515226e1c789c887ab672c1ea889b071e0e4407889f70556098c4f99853043a1aec426882b0ea6628244dc89d113614ec519489d8a762cf244dc263058a1cc410e86bb109a20ac41494d528664e6c18b9487113626cc4d593cd3082269244dc05500a2226a1eac2c533960154028800f07aa2cf44d98a330e62087435d8263109a20ac41494d527360c5ca43889bb2b2073c8b543d5872203c41c8873504c60f54398821d0d76213441594330c4a18fc3b043d5b39625c2156d9cb00a2014c1e083bd07620ebc1e282ab07aa0b1444d82ad113a098c145994d13522184761941d051a2bac2e78f6b1621227616299cb00ae0144029898b144e3dac50e89e113de2864b438a149137015c02a807900f6003c9e68669113622743a9932d26a2228c31089a8913b2c9c44e8b36914701440298a42913b0a2c3208a2a91370154029935924d60c3c99b43d5b3960144029807900f60ef41d883af078a0aac4c88a8107aa0ab400793cd150a19a453d864125e246640e4926a87ab0ebc15583b11416264402983c5077a0144761879107820f5444d879d1509226ece5828b0f3a2cda374cdd92a4a2a6a088c1110dd122264a38690909b48241e7484b8a7a05223b2c4cf0c1d1c2e00785811d3e5a44044954e8cdb1b0432b46038e72180a32bc771285518ee32788b92d9e5fda288cbdb0cda38647478c7b03ca1444743859f02f6195c71e818b11120efc944451198f6144431d46f585860984cc4463b8cda3a3c5ed8db9072e079431d8e91075638f43ce8e8d0e6a0ec4bf898d11ad21684c668e808c7719b431d45119a0a2f6c3368e191d1e195c71e87991d2213442938e03322e1c4c38c8e8d0a223a2232bc66d1d1e0eac32b466d801e3a34336800f1d1a2f6c1d58e3d075e380c682838d32de115c6dc8e8b07620cfcc858d688cdb1e6c74846578f323a4231dc7991d1d14465608b1a89971ce42ca447587620a0a0c0c3ab0302115c0ec8181326e115c5ff83b1049a2fd42d184cd075e2f0c44f85812d1e52845b344578d561e1cc9b86c5075e1dcc39e954d07620ef412686570baa0384251911a87b3098c397821d31b506062fb996f0d560ebc1d5800f326e53bc3c383b1070a0a0c35d824d08ae06041ec8bbd1e9e2ea20c0c00f18022f8c5c186a703010f662fb83d917422efc5dc8717118d0f66c85994d067e218c5d583d91749115e5ea8bb717462f445e58bcf05821c5c497424db26e0ebc1d5873f0962133c12643d9916253fa0c0c00f030227e45b44181801e22bc459949703022da2141c0f1173e1e643cd8283173903c61d780f08507003c5cd40f196aa03c42588b910b66637c5ca82831736003c5ce858507b10a0e07896b131be12c439f84cf08ea0936362877529de65bc355848d16ee115c38540f196aa2e2c5c9813501e22e6c1269579050611d63ce8b9c85072e6c5c58b930e662e3416294fb29de65bcc9b8b8f171211d45ca952b067e3e0a126c0f117362e4c2a18b8b049a2d542d78b8d058a1dc4b5894fb172a062c44d8faf017109360788b9b0f3a64dc5ce40f181e24e6c5c58b8d001e2e74ac58b6e81e32e4c5c58b5501e22e642fb8283099a2e5439a81350e6616bc44b824d0a7e143c1fe98d1172109365aa8b8b026a2e341628733108a0932141c1350e6616bc5c682c50ee253ec1418e75108a14fc12640f1a9f62e345c58b55172616bc365851101e24aea126c3130672288a078c6cb0e6a04d439982c50ee20864ac4884510960a0c44e84cb27ca07e407882290c620fe412687650a1d14465c581350e6616bc5c685f50dea2e5c31d985f07f20864288884d2b110b9e73d879b1cfd097612e82e68373550c33641b1837206c4c35489b82fa05fc5aa4889872205f4920454f8e720d74acc87610a9e2cc243dd45b07710d0e1a1905c90b321648f0913303a646f242cc859227a07148e64859839a071c898447b88f611b4249485382a6041cb1f42499efe2f641248e6a90630a641e748198e32645a232c77b199e0d0a19bc465066d20361ca941e900b1a8c34e8e9290071c9caf047bb801e30a237bc5f70d761eea0c0c2632b961bdc0c0476b96d62d9c5ad8b6116be2d745ac8b550ed617dc35c82630d4610fca0388648a0334ec2808fcc9003457c8ce91d68feb087c95447518ea22b3a280c5030a0246d487d4415b0ce12c4aa683b10756549c1f8841513dd0fc6c4183f08f9b) (ReplayFast.packedGroup 6 0x4c629d8c45011206944998b5716ca2d4cca08b68800f04c41d883c1055a03d4109809b07aa12c41de83af07560f1400381750a76311415581a50dc2553425198c2800f0f14156813107620f0407a821301360f5436884b1077a0eac155816d0512173c053800705160aac5b582c51836093c1318861104608046148c2518461c9c38984cd2c150806352827b03fe0c245b1858504010a2e5a9838f16d50a26aa6947d0e0614ec1818c45034b0694145824f987e1e7462041a5995a1e746574131855a130454d409b855a0f041ea83bd0a761b141d88131078a0eac1d783bd078203d410983430136069420a945a834b0aac258824f058a098cae5886110be5074a6a828d034a0a2410e8ec90d961b84ac94289858a0aac12795cb10be53541318861283a0a340d28ecb0e4e05fc18b82890392062c93d41a59d961c9c10c81b9034a0c42127c2c51b063aec131828d082620a204dc343026203d410982c50762026c36883f3049e360c76a8ef1327e10cc3999885284e217ca6a95b50aea3bbc1fc954d0b42560a2bac2c52b1256d410c8eef096f1cf431e424f87e6026c1a1813101ea084c16283b1075e0eac1278d7d2b96218c45889f9097e1442127c17f058a04d42dd84cd2baa1fdc44b81d71402150c2f6824e8867084c1f98343026203d4162889708274e6cc42948687e70ef429d40078eea1e2400384ef031623cc0c0409b878a0eac1d783b1068651bc3ba85d503160f1c0a481472af200b4013808d06da1b84362809b04de174a1a1c3bd2a5a0ef407a821302620d0c2d085cd0b9e0ebc1e282ab086612dc0bb938907e6104a25bc263058a521c4308863283a1fec1468eb317da04d430c4465826a200a219c3c507620d0c20ac0a701e1104e7598bed026a02240bc81e501f2484a1f9c26327a60a345f2882f112656121a1c34307620a64c33946e86870ef4a2f853b0e060ec41d598df2a9a04c407a8213058a0ab41e083c507e60f1c1a184150606043c20987c509de2a72209cd8f1d963c0424d8ede87e70ef429d83af0762637c36281310eea565cabc946130ce12dc5fc80f1182a63245f643439d860a4e667834282630a4c1d784332b2e04c4c6c8a352af213da098c3ab01ea084c1498413086611941558581026215d4c8b87131762165c0bc83f28aeb0eac2328131075e565c3ba86c531be001c2ba8b70826316041d79597026203d410982c50eea1c6c09995c5108a200c36298df000e2e0c2bad4610da510ce149821301ea0ab41e083bd07620ebc1d583c5086655349ee862528de3b0c1c898df0b5510ce2098293042603d41e083bd07620eac1e287750f2617342e7946f0b420aac15e82bb0caa05dc2b58575086661743bf85ef20162f74cae870d165d1dfe8d1988b0f3a3502219c77b07160e3c3038fa50866335232aca790caa0e2c1c7879d19b519563bf81350caa622c3ce8d7a8eff487483092308cab371419f8eb088270a4c07a82ad07820ef41d883af07560f1420a946f0caa0e4420980a71d85104eacb80f90606632cc7085cd059a284c36594e53106104a32ac6c507620f141de83c1055a0a4c20a83af0372084c07a83ab319616ae16280f104c616acac5850a8b570aac430885f283a53541468be92b6a0f6c5f544158da2173c20a429381ea16ac149838f07222df2149c5ab042603d41d882ab052612c43ce8d8131163ae2149c5ab042603d41d882ab0caa217ca6a877f05161e747698eed2b120864149477f8f3a360232ad58b329a33020c7c733031d181e1c5838f196d16ae07a8213058a16a49bb8585261e142e3ce8b82842703d41d782130a1616ac30386550b0a16a4987879d19d519563ce8e228c8314f478f45ab8e6a0ab41e086e88a17142cbf8850b055a0f041de83c50b5618963688415b0ce113c41884bd020610ac20a45ab8a16084c07a83b1075e51bc312864131be0f1437083c1077a03e432a87c526c2316c2d58c588cab3184675838f1d85190628586408c4b0ec4285821301ea0ebc1e286250c83637cb2a94fd32b918961b685810f3a33ac9bd8da10d4a286a285c791055a0f0437483af0426173c303850b0f3a383a303c79d18c1142e1d88213075e142c3ce8d508a170ebc1d883bd01ea084c2e7946f078a17341558263019e0a34414939b2b9e1e746758da1071e239c07c906122e1084e07a83c1077a0ec41d783ab078a142c29d98df0556354c63182630c0e173c708828d10524e6c1098bc68c0f38746318d530d8a5404aa68e351c62150c2d786071c22619c418946124be1b843a986408c0f123c06783fd28de469420b919e8a170ef429d83c5075e03d41d58c631c4a05fc2d4850b0f222f1c0c595a48a170ebc1e083c5055a0f54a2f80a7178d03d615683c1077a0ebc1d580f50a1614ec6fe450b8f3a0f546fd40f5855a03d41e083d58e6a1ba207ac3c1077a0ec41d783ab07aa18940ec850b01ea0a4e370988c81eb1cf4362954d01ea0aac10c82930372181c25898df0f3a358467e8e51109a36c406783951ea1181eaa685a10eea181c2e784450f3a33f472e8db11cce391438d880c8c0f1e746b08cfd1cba39446d8825f0d82033c16098508a170eac3bf83d487b71cf43628775311a18f41ed86550822142c303462587aa0eac1e28625014e20aa426cd6119fa3944733825f0d4a))) (q (ReplayFast.packedGroup 6 0x1540298af907560e9c59e8b5115161b844d990f315e612fc56d80b5210e42dc0e481eb21c1006e00d800f004627f200dc01b13fa006c011c6e91466008c1478075003e030455b838d04c600840288053030e26cc0bc897310c2208ca0e827d15b612fc57980cf051a45848408273077e45648ab82ff0c3644c213ec28f00ea007c060805500a202d413e9081050a4332011c28f00ea007c0608077004204bc1d2818703d623ca00dc6e9051e01dc03a8021003e008c02887730d5665bc0978187018209bc17283af0caa0bd41b3899514222af40ec8415152e1724067801b108d10563b6825f051e12fc3638a9509261a9c21e844f0dee2a8c458817b08290d9e1b38a2b0f3628da1b3c28f071a0d9c536898f096e1afc39093c5130a22ac2e48a4f14aa4e845254367851e0e341618367169626ac59b86bf0e52261445596e716022c549d08aec86cf01dc03a807900f60d9c3cd89b686cf0a3c03b807500a2014c0f5800d078d0bd614789bd1312273c4fb89c5140a0e2439085b511d90b96cb786e9051e0b944de870d139e27244fb89c533960e2419f990b13e50b96cb7801f00ea030417a836714760b0c1724367b2de01d400f80c105ea0b14172d96f051e01d400f80c105ea09841c6802300f2083c1378021030e01dc09786ab0ee6015c029807b0da60ee4a4499cb0d8a0edc4308669092654c49e698c10b0211bc47d887b077e13b417285010a210bd603c807706ce0a3c010801f030e04bc5388a5d1562290419f82f5077e28f2374c28f00ee01d4010801f00f20ec41d680c1030e1c343748ab714ba003ccb78ab1025e0d9c0f582f48e1b28144fe800f0e251ba61478021003e061c03a80c1075a0ec403b802300f21ba45a8870d001e65bc0bc812f14da083c1b38d23016a1c42374c3ad051e015c3be874b001e2be437489b3167a1cb42da98f88efb01dc147807503d60144010801f030e014c00683c70f3626aa3a2c79713551c9e915916b039e49ea389c79b13ed0b6639d82d88e2353bc57046e18dc228ca386c07700ea01e403d89b68dd32a140078a8a8dc32cf410e8a8a8da3162438846cb8b1e206216cc05500a60b62343c25f23010d360ec8a71043a284216cc34d05b10a3e147897d0302260c007879b12e90a3e14787991305195602b80550d861d12320c05700a2014c4ff428fb39625c403b80750042007c0288053075e25241d882830d7608741d58931129e061c13182c503d60f1c147895d13c217444b1849712b10a3e02a8053026a614414792168c731cc441046258c9e623230cc2bf09190096012802b005e00c4137844c8b7f2b6424645bb8e6616144e045ab8d8a17fa2d2c18332fa40f22a4c79d096d14f620b96510ebd14be666838f1b4512de25b8de91bba1e1425b8de90b32518c0c58dd71b62313c5d88179096e37a46ee81e50b5202241268786896f14bc6eb877b1bd61b141d78c4f1b425254c658dcd0b5e518c6d881350e660b14131853d02ee619c6e486c1019e126cc2887f91bc608641fc84b68a7b518c6d88263058a39b4a4380cf10be3724a6a98d12b6a1cf46f1452f8ef6518c6d8852f1b9a16146f584b11b920ec41d78c4f088635046d0817f22c65212297c77b1bd65144627852f28c636c4a48817f099a0b140c7877d15e914be2df85bb1b9212c46e6424d877e4a2a0fdcd0f185104a648e81290bb2065e1d8824c8253128c2e8889f28762474267877302521234265849f0e8e14bc27086ab0b3a1dcc29d996f00861a1c25585a515ba0efc1de83bb07721b8c07080e7133e29e41408265032e090c29282b523ce13cc41b8ae90fae0494bfe962f02124852094c4cf0e0604a4a33957309862b7caec41298ee61aac255891d09c2227c2ce86870a76174438185ab32de0224a1d8619091e133c27f853d0a722b742a484ef0a9a13b41de83bb15d22e9c42d86e31fe2267c0738b0314f228348e781fb07720c2c09482e11e42268c96141fb85020eb415a81fb106e0414834453d8e0614f41de86fb03f60ee230cc5d10e0616ac04485a48b57133c3b9854b0a7215d609b8abe89d703ccbf2448ba4d2070c977444d8ee61aac2264433878e190c42c4413a5164aa40d481ad239a436c3218412882b1704aaa4413acee0f1a1bac7f525024aa4321837488171904291957886eb07341ba43f3808654b21edd3890d5a19621eac39d059234a21aad5c31e9656640c88698811f00cc1f7808e86870454ab342f985f213aa195c1632b2e5f240a043118872021447d851285171b1cb6f4289804e483213dc2f70919096e187814f2c11093e2558610842710e438e420188fa5ef20fcc4a30d0106e631c86a92d05069612d8a7282eb1cec260835481eb04d407a413194fa102a07ac2c12a71006639880188137122c7e640198d760874a1a4007800e553404d821301ea0ef41d883ab05565fc429d81a505160cac6e34007813603d410982c5055a0f041de83c50f221ba429d800731be029c5a98b6b16d22d8c38985850265001e1d783b1077a0f0409881b90a761e4415686e9000e026c1d583c507b6175405381752f3604b400c95410ed505d61de853b07820f140ba8a9b2a5e1daa098c3bd0a761e4415683c10dd2001c04d821301ea0ec41d783ab078a0aac62281a505561ba409883db324a07e42ea84d127c9) (q (ReplayFast.packedGroup 6 0x1e745fd818117f11e1e766879d1d9d1e0e3d297408e5f212cabc95972c9d135626a82d70919182e89388e1241d14de0bd955484f314dc3878278869b5fc41a685cf0e5e39a21a6c3b10e6a182c723872f1cd20d349c4460b81e21e0c30583af1bf91e0ebf887350eea18662e683208c171cd4bf8877518ea397c09a87331ca61754ac2860b111e1d84a6a84d106721864189472fafe21dbc2238e710e6a1dd41d78c751bfa1cbc72984b1097e397c72384cd29fe22b4a4e8a75140236cc29f959a8e5f155c24783208dc3130c24e46418dc20234320442f899e2afc040854b085d0fce1f9954e8e172334480460b8c7e194cce881d882eb02a49c440f181e2182ccb78d6281e305d43c180f11ab20a0c61881750e9602243978d650a860ebc6a394ef2a9e1c2c4e38d5a8f071e746b140f18e5e35943058d6302ea1d2c3bf80f0825317340c581288eff1cfca2f876bb2de0222078c72f01e23592397c79b02e9182e3ce81759ac2003c6b181750f3235920bac7831aae12c40ba41ff899e1daa0bac77f1ab61e0c6ab8d590e6a30c40ba84bf0ebe355429f94ff115a527450083af1a8d05d62238d5d0efe356c6ac84cd0f06355c3b7863f0ca6076439784bf1aaa53fc45681ff1a7a29d46a384c302e907fe3bf8d5b29fe22bc7de84471aba168c3c3800f1ac61c64a0f860b070a07fc69447878efe356ca7f88ad088e35742fa8c310b461cd415f82c72a562b946a34783891e1dfc39a87752fe20c862ea84cf0a96020455f83211eb610be09b85392b3210ba3bfc77d2fe2173c6ab8c311e36356439a8775075e351c09a84af1112453495d81d90a7a0ff491a85ef03b214f41fe926d246a15acc1789a28efb1cd41e18dd92cfd1dae37d818c85cb06141724749833a4bba3a2ce33124e04842194727823a27b236bc7470dad1a3e07b868e8e431984cea471397ca06045f347119eda4b6407690ee89cf1a3434280f709cd1c360b385828def3f84a0846e98dee1ba45b546f78b7e2db400790088dd316fc3cc8b6c8cb31ce438880808b7f1bdc37485d116c2173c5b185a103022dac2df865916ba507c3ce87190e1a2da232cc4bf0dd116fe0c08b6b070a19645ab838b0b7d19663748659097e2d7232cc18116d619643ce8b690e6a293232cc6f70dd2173c5b185d116c206045b585a129da22bc9d583af16b218fc3ce8b6907620d7414189a7107e4aec5b3434d8d8a1ab41a686588e23133c55f816b12ad1c362238b648dd306045b586e90dee1dd439a870d099e2afc040813702d64882386c7110c7e2d843868b6716be1b1439a86f70baa67445ae83ab07b51c4638686c50e6a1bdc0c087750ec21754268832107560ec400399690ed51c3639a94cb15f24aec3298f5b01025e9401883b10fdd1bdebf881811a151ba63ce8b688b7f0eac5ad400d801a16fa2d2c00d0b49023e006808e889b00342264175801a05d22a7c00d0a9d0fc600683f0834700340d145c3801a170a370c00d22e51976006865c8cc300344244655801a198208fc00d023d190600690308c5b003482b4183801a060a315c00d205d000e00680028c4300344f84061801a01822e4c00d1e99050e006814280fb003403e4583801a28ba280c00d0f79134e0068816893b0034598446f801a2512225c00d1641111e0068b1a887b003458c4415801a112a1b5c00d16150d9e0068b04869b003457d430d801a127217ac00d15b10b960068ad285b3003431542ad801a2b12147c00d15750a360068ab484fb003455741eb801a2a6a061c00d152502ce0068a8c81230034223407b801a134a03cc00d150500ce006803280ef00340484075801a221a02bcbdd1c4d0156b7b856100a711042884051895e167a010c8f506f22c7a006c07700ea07ac006401f852e0c0a00dc5fd074e1d22006c28d00aa003400d828f00ee01d400f807900f6164c01080c315c20dac4db81e500a215ac87680b514090146006828f00ee01e403a807b136e01541b580210036164c02880531d6a15c488284c88043003425f8af7051e006c2c9805500ee01d4010801f00a201e403d818706d626dc22481e50b6618b451b80cf22f615ac8bc4055801a006c3bd80b300ae187c147801b0b260154006807700ea0144029807900f60a344db8a8f0c82079413e8b430c42160c502865b16661c64c8b83a915790a363cc801a80af006c006877b0166003400d805715f23f0202ac3a7001a006c03b807500f201ec02a8799136d015602a828d00a2014c1e38043051d0a3600d877b05b20e9202ac00d0036015414682ad15621e5c55e42ad851e0144029839110d50a36006801b00ee01d403c807b0e8a26da02ac28f00ee01d4010807900f60b640979a1911e500361d7828f00a601dc03a800d03d6672c00d8021003e01441d883ab055a061c4cf828d072205e402a81e50f06455c90983bb050a0c3453c405580aa0144029827d242e07248ad428d851e008400f818700ee01d40f5834d03ca09f2006c2e5051a0a3c03b807500a607ac00642e5875e1b1400d828f07620eac156898b13222654bd68263058a68a44d2428d80ee01d40f597f100360144029828d078e1e744d5428d8042007c1d5818684fb015402880530e4d008e36284928037006ca1d801b075602cc4fe828f00ea007c060805100360ea4519807700ae) (ReplayFast.packedGroup 6 0x21a43ee886d10ea00f40058f87009617ec2fc85f7009e3dbc08397fd0f42024c02c8fa700b63c9c04a8f513016123c20089fb207d016e02788690fba002c7c38f6f2ffa17e401e886d009617ec08387a100b260047d340599ede066c04c8220809f21b401e800b1f0e012c2fd85f9009e041408787a1085a3e9a027c03d10d25b2c0058f87009600bcbf286b101c6405c0388243047a40ac17e8fe48017002c026c1632cfd002e7e3805f2b2e3dbc005903b0bee01b402690450846179c08a905110da21a443a87dd2cb637fc7d3810528c214b427f8405207d002e0058fc7086255cc56f400b80164114026c05f2eca24fcacb8fa720a23dbc0e3806d0dd100762f49050801710c400e901700be00bc0818fc700160134acb8f6f00da016c0b2902b009e40fc1eb962b0bce4142027c24301de013c20f80590f7213fc3ec8149020a37fa02cc5f90bee107c02c405b9f8e017cacb8f6f00da01dca7280f71f4e016c7a8404d807200dc7b78f2702c203f403b403b80da07a2005c2330116021c0818fc70862007480b805f0bf617e4a728141028e565c7d38027020a045c27f8f6f007600e481585c914fe414c8008427009a02f40058f5101321e82081c431003a405c02f802f0bf617e40b18adf068604041198fa72bea559cacb84ff004e041408b8f6f007200ec81585c914fe414c8008427009a02f47a880e901324f6a05ec5fb13f6274c81f403b9ede009c2fb85f50076414c12a82131fca4004170964505020a1406c8f508077009c27f8f090bf217dc213811911aa21d420184d9207d007602f8431003a40ac05e8fc702c62b7c16c823304a2414c7f2803b208a046446b8809021a565c7b7403b80be00ecabc40bd803a40ac02f80bd1a2e3dbc03685f1208a1c340a2823304a23e9c7f297752c4a043205ec01d205610c401d85f1208900ee08181670e1a0b6459a823304a2414c800803b1fc9007612b801c80db069c0c981ab1e4e3e9ca5d904a80b70714374403b807617dc2fa805b00da203c43e405f863e017a00ec4310206007202fc32f2002017c822830b0bf617dc81582390446205443780bd027e40ea05ec30b20560cbc80082390bf617dc111881500be411440e88dd0232414c05e8f6f2ba2202408688cf1fc904362fd85f505c2082a05ec05f208a40ac18585fb0bee0cbc80082390446207446e811920a63c24086816102aa40ec0978435017a0be412a86130e765f320aac30b0bf617dc197900104462054437805f208a04fe2fc85f50d9d04662fb85f50eae091c2138648822b17e42fa83e880db148481f804f005e016c21097de80d703bc80b824b0b05017e784805f09c61bea02fc31f205640ec036805f06163c242fd85f700d6059c01785f90bea2054409886f109e18a41f48345207e10943a585212f7e414a02fcf090472017a036c1190a2e4d6a035c22300bf400419683350919016e2fc85f709fe148481f8421080500be784802f1f8e05540ae815b029e3dbc822902b1f0e016c18d8327052d016e0178fc7029e3e1c0aa8f6f021a0574822806d0bf217dc2fa8d170a6213fc278903f097240ea017c06d00d617e42fa802f00b60d0c7c3814d02a23dbc815813f102221a4191405b805e016c815815702a23dbcacb8f8680b73e9c02d8f6f029a3e1c0ac9045005e3c24205405b805e01b478485f90bee1b3443b805b1f0e345cb8784ff05e6100c294903e80b7017c02d806d00d617ec2fc85f502a6042c8228647022a201c40887a110d2026404b8f511e4e57bc22c83e70349191e36688d7005e01b403585f70bea5dfc32390528d9b01b403585f90bea202443781152e1e3e1c191c15307d241140d2c4f1207504562fd85f5022900be03585fb0bee17d4185802f208a05640a9815f1ede3e1c81583232002088c40a88092e1e045616d82fd022900be185805f00b601ac2fd85f90bee00bc7c3814d02a23dbc81581a52002088c40a8809027e3e9c08587a3085b026404b82219ea259dc793413f8bf617d4cbe88d9027d06960178f8702a240ac0a68f6f02963c2419286fe827f0b6c08ac20b1fc900be185805f00b601ac2fd85f90bee00bc7a8813f020a04540868fa71ede02640ab87a3205620541918223200104fe185806d00d6052c78485fb0bf217dcb579673281a13fc81f840310fa206c111813e805f01b4035814b1e1217e42fb80f3005e5abcb39940d09fe40fc201887d10361e4c09fd00106460cb4815829702ae3dba017c06d00d6052c2fd85f90bee00bc013813f13b2043406d82811ede123c0ab902b06460c9c8008221103a21fc200903f085a069436647938bf617dc110822305020c2c06c80271e3d1e2639c84cf12ae17f4b8744698b9611a229cc7370ca61d82024c49b026a17141fe8048826f135cb5381370a71143e5f695db18210fe60da97fc87b70cc43ce83af0d8a2e0c5e282610e660f6c37485af291604d442f981b293a08643c48c0f0e7a18f431283f91812143c2f58a528f130ebc5e2821d08e90f6e16282612d3e23f2198c3310f122fda198c79317f61e945fc800707b60e141988d1503da566a1edcbcf0f262fec1d8828304c61e945fc844717e61a7438c86e90e6a0ebc5de82c50d8a3daca468bf10b1e0f6c28847a58f2606045fd44df89be00ca3c9c4bb001e1e6c5fb47898f36))))) (q (q (q (ReplayFast.packedGroup 6 0x15f200ec0d3231e3fb465c807b09ca1a64278801d0162042c0a880bd01c603741e9841d00ae13fc28d8d2b02721f843f2886f10f25fac1ff8459091e401a02bc0d300f632e427880bd1fda1a6407180dd083a0f4c0b689e30466139400e80b10096015c39a80e51ec634fc2bc81c081cb116454883bd1ec9038e21b851f02461bc206ed2fd032a448206dc4ad0c8a139c25040d389d601ea068c2b702fa05e461240bda5ee065488f40b1a186065491c40af88761c7204cc40f194101ee47a807b077e33e469781a12155025e42887d506f501ee8e5806d21b101c615180d080db048405781b319f20efc47a406b83ee18c2034c5ef0be249c202fc4ab28ce184202dc10128ce132202cc35932b60c02027c45f183100f60f9999a8077148c2ca402f82d201da00ec6fb2b2d005e23e843101fa0a2c0dc400b803a40ec0358f6f007a411402f8017009e3f1c01d904b00163c9c100805b1f4d002e01e904500d63dbc01d904b002e013c7e3810100be002c7c3810700d2012c01785fb0bf217dc0da83f90f061f4c049809510ea3d444fd805901b500ee00b804f1f8e04040058f8700d63dbc0838069003a40ec218804b005e3c242fd85f908f21324363803b0056009c04983f70f421aa43e9812506f602ac2ef82db2d9900ee00e903b0862005c0278fc708f20404264848f007a411402f800b1f0e01ac7b7810700d2012c78485fb0bf217dc2438f2700da40fc203887710fa1e8c41d803b1ea212ac06c82950a6a0a0480b851101da02c4159406d8946026482840178bf217ec0058f8700d63dbc0838069009600f4822805f00821f843d18093003a40ec2fb806d091e005c81f84a320a20264c148f2680db17e42fd800b1f0e01ac7b7810700d2012c3d187d5003a40ec21889b91e4e0fe404a904b1ea211e4c10403d80da00f47a8801d207610c4784861080db00f47a880f7017a40fc0388f2700163e1c0358f6f020e01a400e903b0862012c2fd85f90bee123c25590510a12101c43b887d10fe1e8c40d87e9012e26d47d38fc71a3a05c414082a300ee6594800403d8bf217ec0058f8700d63dbc0838069009601c479380950f461f843e587a1017a40fc017803d00da23acba289e907f60c2c140861d0466086c80082292a8600a47f2807b047e046480b406d809e07b47e3403d8bf217ec0058f8700d63dbc0838069009601c479380950f4621dc07280bd207e007481d85f7007a101c036804f09fe414c7e3830d0cce5f1205ec0711e4e002c7c3806b1ede041c034801d2076012c2fd85f907ae5e3482880992f4a13fc05e8f51012a0754a6340bd81a6007481d83d700e23c9cbc6905101325e9427f84ed2096002c7c380f72b5e116405e81d10f6a3e9a069c0711e4e007481d83d72f1a414404c8f0901c603b407295af202e3d4423680dd0ba502f60358f6f00163e1c47587e10bc61f047e397c330163e9a04cc00b1f0e01ac7b7810700d2012c24784a71ea2039404a81d5007901c600e89bf207501b62fc85f708421002035c01d207613c4822801d207613cc82598310bda3f1a02fc4ff003a40ec005805f1f0d01a600e903b006e26fc793405f8a06141482881f9207d016e0058f87009600bc2fd819f021600e42fc878301323d4409287d310ea024c2fb975d20a2638cbf08059891e101c81f403d8bf617e4069403b803a40ec0498095090e3c9a00ec5f90bea00ec00e86cf2089007601d85f90bea0fa421b803d1f8e05c40808077046600747b78425083a0164829903f102a1984bcf8809205604347f2403d807a013e005804f1f0d00f600e8f6f00da10dc01e800b1f0e012c01785f500b640ac0b985c3154a405c3a5875d01de414c212901a80b700747b7806d0076002c7c385f90bea0fa4314972f153e109481f830b061e13fc82994032001007601d85f90bea00748aa9052803b00ec2fc85f507d210ec0b685fb0bea01bc20e903f05b2405c00e8fc700b2040440a80772f3e20247f2820b04120b6c13983cb1e4d013e0e181c903963e9c7a8926120a100760b683d1003900ee01e800b1f0e21c4436886f10361f243ff804f1f8e016c20d806f00d2108c212841d208a414c81f805f202e00ec7b7806b01ee03f47a88f27039227a4bd78281050a123c80092c7006218c201dc00b1f0e012c2fd85f9020e00ec3d081c9012627ec7a8406b80163e1c2fd85f702da134c38e902b337e400202fc05b084a414c2119045009e3f1c43487dd00163e1c01782d902da040c7b7405b809e3f1c43687df10d200f40058f8700b6411405e81151ede05b403880e301de01ac02f901720023e9c2e1825b205501c608a8f6f007a21a402d904500163e1c025802f1e1201c40a29017048608dc122823d205640048298fe50eba29dc17e9929064a19ea0a2c00b1f0e012c0178869007a01c4119805b208a04547b7813f82da160a08cc5c3205504560278fc710d21f740058f87005e040e036964080f73c241218237048a08f4815900120a63f94bbf81f105da0bc403d848c817b002c7c3804b005e070c0e48fa71ea20a6480b80ef00e2090c11b8245047a40ac80090531fca07c418e82a32a75017e07594e31e4d016e02785f11f8d013e438881b009e01660058f870bee108c212841d208a414c81f81710202084c330979f200240ac11a8fe4809f) (q (ReplayFast.packedGroup 6 0x3c1a683b101e20ebc02998df0e6a517c2e7807b02ca06442578889057e453495d81d9015e5374596875f305e5b7c1dd858f14a66174482856b09de22444799585179902be31f8203034a54e4468813511265614725405382ca0eac02980af031e02e471f84470756398c1d78df5001e0d341d880f129ba06942c79164817302bc1d5800f00a60d3439a945f0b420ebc22380b9032e37dc0e18719283e37ca0d2c63f0ca667020cbc0b908820eac0078053069a16240c780af076203c422387350ec218fc32981d90bee1aec41f88cb0f52285c78640b98756003c029834d00f605941d78def01721034acd959f0a7e14445e5858d138d02e60b283ab00a6063c678800f069a111c72087190bea0ebc6f783b101e201ec39a945f0b42065c6d381a50ece14fc2a580b8834b18fc32995d703b222f445d883e832f566cacf853f017302e4288418f815e0eac0078053069a05941d7844706720d740c781971b4e10346788e410b0a222a0cbc73528be16842c481a5333e065c47e86f9115253aa0d2c73528be16842238daf03861c6ca0f8e58832f1cd4a2f85a10b12111c77d8719333e507c482943d08c60f840cb81c31b55065e174888b02425d7c67a418f9c7e23147318dad19ee163c445405387560434007805302770e1468a8292815f0eac08683851a2a003c149405380a6003c0b289c280a70eac00780af0276014c0e18ed480a704ec057807b02ca1cd4a2f85a1075605fc0c7938b10c622c42b081c300a5063e1d583b1001e070c6be413b80f6059439a945f0b420ebc1d8818f02fe04ec9ea846b2afa35220c7c0af02ca0ebc1d58447076220140e18e151da235e41628719312104ee35184410da102be00783b1088e0ebc39a945f0b42059403d813b031e1be41628197015e28a46a94197831e0b14375800f0762111c1d7873528be16840b2807b02761a8c3c0941f11fa35349df8973177d063e03d81650e6a517c2d083af088e0ec44b080af100a063c6bf8719026633020c7c96104c641cca46885f0e322b9471040af875e0ec40078d831c4a04d439a945f0b42003c131994d07b202bc42f82190a1a4aec0c78eee827704ec7048d712aee3a6209dc13b1a926394702413b827635b46b58719031d04ee09a826307b2537c0578f711d2901ee0b2873528be16841d783ab088e0ec40078197034a04ec0d3807b058a070c0dc81ab190630cc0da8c7c83871cd4a2f81910ba20c820dccc95192e30dc0dac719311106ae007844707561cd4a2f85a102ca065c09d81a700f60ec41d781a503563104650994d099a527ca7541ab801e0ec422383ab0e6a517c1d78165032e06942d0813b034e01ec16281ab0e32326c49b85be83571a8ca46941f04c630e203dcc6718ea31b403d8c6f1eae31aa0d3c00f0762111c1d5873528be0ebc0d285cf31be12bc15f914d2576069c0788c6703b231a4635870b10c9069e3b881a7035631fc6198c7d18f21cc410e8263329a1a743d541ab8ee21a8c0d586e50e32329461d8eff191506ae35195c5291a22341318c3d186a240461b41a79952320c6208c8f1df21a7c21f866c82770594007813b0dd106962d0873518c630bc62b8c5518be098c2c787190d46294ca4688fd0df20afc45494eb095e31720cbc3ab021a003c1c28d151889059639a86c5021a65a433386650c56131c03a8dd8821b0ef415e83c505760f04086415d8ae20a340a741378eee04da0adc74704f1056666f905a82ab03dc2ad411f86ee047a0a7d4ad0d7905160028db6816702cc172413d870e1bd209cc6750ac502fe0ce80be825f1de426a412581da197a05cc76f0171047e1c0811e82331c24325410d821a413a08bc4bb17f50456442865b228904362a8855300ed040e3c3879b196503be0778102820f0b9c3cc8a0281df1dec077839507163382081cced1bfa0e1c6d140ef8a5e3652075c79913d503966d987991b69038ea38876681bb31cc0078c7481a7228467c40bd85a211da058c4b5096d02be399981a813305040a384db022e183a03dc73f28be1cfc3ba85d100f6186463940579eb6015c217407b8f3a065c63a40578eea132c18c8a6e807f3ed43b987790eee00743bc87770eea1e641244005acee001200ecc210131001603d84eb0162001415194f4800b02c400e807b197200fc17d92a105fe4a4411f8fb50c8603dc253800506160a8c06c802904626014cc34005a44612ac95a84a7255a142407b848f21b24a24075814f00ae0014957842102da02bc95b40b1803a01ec65c803f05f64a8417f929105b64a247da86432446053c94a830f01624abc05e84ab094e4ad469592ad0a1204f4bb587e6817b3ed421b86108163488c94a830f047e436494480eb029e012c01b805729ea0a044fa88130f4e106c05e4057a1b24a2407580d3244500fe00e90d9251203ac65c807b1f6a190c9118057004e545c09792a1011a05b495780b1007e4a5418780d3017b3ed4308403f80f6007465c8057004e545c95080b1025e05b4957808b25123ed43219223007e0a8c06f403f80524364075848f007e08a418580bc81a7123c05ec98d094e4ab2058c239047e4a544bf929080af5f6c00e92890bd24ad200ec0d319720eec0698cb90162010c02b801d0ec502c6069801d06d9015e069801d19720db438080430f221ce42ed85d70966) (ReplayFast.packedGroup 6 0x2e1c4c0968d181a294c03f95990349071625f807d0b3a160419880311ed22fbc2db88b1120e5a345298c0c838701f45ec879d00622f520dcd6010dd101f63cc81b90b3a2f5c5c2859d0f161ab47d0810d23de304425f8bed2d1a302c35085971806169c3bc858106be089c1418bf90d9201f426541b98f16165c2ce8799170a300c1308fa10d5a5a3460580b9021a1a844f384bf23de1cb45f68c113266291c489418d8f1206320d2c1c3176606940dc879b1769070e0dc8799176906e60c08bb3006215220dac4490caa154c95941ab8c7a60fc31b41a78ace01e20d2c00f096d065e130813d0f6209fa0c7c755096d0346a1d80d081730eb4057c3a7001e02bc05c801f074904ce13987cc815f0d4c29c83a701e202bcbca8031001e1d2c0c782c30506065c38d85930f3204cc665419781e236145168a311b16364c6648c410d6e1ca42da94d91131063e018800f1a861e646a240afab3e02ba0b2c16501d25fd20b2d18b01da423205cd5bd06a604340f683ce803f06441ae80b902ca1cec00f416586ba043405c83cf00620a041dc80e3b0620f7205cc281073a02e4471813a8173567c1ce80310502194c1dc80af86ba064439d82c7015e222419b401f858e007cacc40af8e760d5203dc031001e02e4018807b001e0594057818f01c62f9a0c7d573050200c40868191097e1ab4af991ef045e063c5e48bef182616cc067821d231240dc2ec83bf07861ce426b9187230a17f438291351769063e3cc810d0d5a47bc25f800f178e30445f690f317090596018807b05020ee41408031021a03bc0b28bc9176a2f9c356818f23de18fc32d8c13107e303446588bf2bae2e1a0b2c00f02ca038c01885b5050218bc48993ab001e063c31f883f13cd063e08684bf0062131426394f500ea1ecc3b3854b2af240dc1e34165831e003c0b2418f821a003c32986c332d2038e3cc8be480f700c4007807b01730e9c057407b81720a0400780e3031e16d435f8799178e30440d287372576244c4888a4d0432507444894d5176601ec160850f28fe2fe20c7c10d0062003c6098c1917921cdcc7792bb149a30348a68bb50bea1c6404084af05822fec1f18c0481c700c4086800f0bee038cbd686c7032e30645f7818f170d065e35d85b50e52226448988912b0a065a071c6bb0062043405c8281001e279c10e80e30b6a06944898911283a2244a6a807b032e130426180750ece51c41e783b9073a152c3cc8bf907d62eca0cbc79917d9038e35d861f006202e45ec8c0d01c650cc0cb80810f7d065e0078031183213042618075170e1d9c12f947108b603bc5da40e38062003c0418c19021a223c481958514a62fbc1c284c1098601d407183ce817300c4007863f0ca602e44f381970d7620fca198911170e06962da93c8832f304c0b2c799182104ee01883b881df04340f340b98ca6196c31f8031001e279c05780b90b663b5c2d785b51db611a45fd40b9801e02bc05c8c190f1e304205cc58f01721e6460940b98d7620fc4659433117e1ea4488958f27922ed4606984d07a902be0f78bd880f7033ca14405395ce1ba2018c77d075e1cd4a2f83b10322059403d80530b9e637c01880b90a2204ec0578d491ade04d41fe88890a7a48d40f28282815f04ec0b283af0756014cc6f80b90a2200c4057807b021a003c0cb83851a2a03bc66882c509363a920cbc07b0276033c057826302ca0ebc02998df01721444018873528be1684223800f032e382470387190d3a0694a4682bf095d06961d780b902ca003c8d68bb8832f65341ec813510c6525c7528e9d0ff6242452985ef03b504ee0b283af0762014cc6f80b90a2200c4057873528be173c03d8d671c0204ec1ec8e82817302e409d8031015e0ebc1d8805331be1cd4a2f85cf00f6065c05c8031015e1cd4a2f80530b9e0ebc22383b1001e069c0d28d771aea1b2c6a541a79d7e38343658ec8834b02bc03d883d017204ec02998df0e6a517c2e78447001e06941ec8eb30d963aba0d2c0b90e6a517c02985cf075e2eea0cbccbd1a26338c1ec8d18827702bc39a945f00a6173c1d5810d001e0e1468a8fa507160e1c68d40b9815e01ec1d8810d001e02e42fa869f032e0e1468a813b0c0e33241c38d42832f065c018c3af0762014cc6f873528be173c0b286c50ca662a495d842b082213240188964832f01ec05780b90d3e17d409d843f0762014cc6f800f032e35f46c586b91202224cc808cc8832f01ec05780b90d3e17d409d843f0762014cc6f87190b1e1e0448288fd11224efc0cb91a9120232fa0cbc0af00f60ebc1d88d4f2b460a0a05cc4470172032a09dc43f0ee2098cac286c128e902e6057800f0762111c1d7807b017204ec41e858f0cd60a0c0c7c43f2b0a1b0450b888c827738ac6c2995f329902e60578447021a003c1c28d1501960e3c1c38dde815f0ebc1d583b100a6637c39a945f0b9e01ec0b285a1088e043400780f1069a02e405786a31bee3964726858f026a5614067888f111a225428688830f521ff4c17902901964ee43c081dd028e09d44d040af81720eac007810d027602ba05cc3ab076203c41d7805331be1cd4a2f85cf00f605946f78e3b0a2202e432981a503b22344469821d07fa224c3d79778817337bc2888733026a03c471d80cf0d821684678825f093267343fc40af8756))) (q (ReplayFast.packedGroup 6 0xefc85e4011801e1d2c0b78163217605a40b8814b010a02341a388510faa21bc0a1876709ee05c40b190c102d2425400490b10296049c08280110096167c36d86d502b9012e22c847900e642fa020c16302de05c48608169001242c42f585e521864314a29856b07ba50ec0448039809e167a004c16300120efc033816900821ba2004c3bf00ce05dc0b78169001228f43744009878a0efc00480670dd20674883824302e205dc0b49205021205bc0a585e50eaa4474bd8830b061e43fc01c82db104e022437b93e08073025c1a3400982d2058c84a810b1e1e05bc85081712152019c01c814b011602341e2909f0dd201bc12185e5215a093c83e80e900124274bd8830b009621543f283471ee65ddc16d84ff214e0224c0693ea8097012c0a587cf2eaa581c852848f08f240a2020d095033a42f201cc16302e200e486085eb218500e6033816902e202fc064808d0bd600e427f85052242128c0919028807305a42f590ab00723cd4038909102de444c085804b0192019c0bb814b00821f943e7811b20521f8c36283c52216011412180092eaa5d4cc639103223e0a0420f842708f64484035912c82371f943e7848f2c0e03a41e2910a8193019c0bb81690192232437440c980ce05a40b885e5017d01c6033816302d201c40f586e880e3019c0b4817100e202fe89290a9033e1ba2038c08d02e205dc0388163017e14d454384a70c2102fe033808d02e205a40bb80bf0a0645fc038857b0192324c2ac81450dd102fe03888c9224e42b442984ff0a0a425c89140718956093cc1187750fc501be3aa90a080cf058c0b7816902e2052c03380c9039e425486090bb077e42f44a687db10ae0b7c0bb875502360d1c491830b048608e485a8b0f14ae42da033c17102c6019c860806f0bca4312037c16300ce41fc789808d049d019e0b781d103e20f140338f2500be422a033c17100ce423c1df807080cf05dc0b181690296019c83e8b0f077e090c0f7908c80cf05a41df80671e1e017a033c16f02d2052c03781f300ce07bc05f406f817e01bc0ce82df0a8a12920f9c04b017e067416f8547034a090c11c83092ba22ae487e40bf9e56017a038c16302de05a40b88085011644248549119017e0c2c0388fea83e307c41e2910c83e305bc88a8169215a05c4893814b04860efc88e81ef8eaa31c44a641eba186067c84a41e9875208a20eed321263a0b8c9aa4125a6724d34895936d0d1234748d34037806e04920e6cdbb1c0a0cfc74b41b1a11644dc0d9919083274d5c92b81d5232104fe75a81b11d85035ec368acd225e072c120409b878e0312023c3bd0051008e3ba80228053026c01482bb078a04fc023409b878a04340538029078a0db2014c09b0a760434014809b0ef6001c155839f29de64dc0b0879b194631dc64280d71859058664080dd03f6327a04dc10d000e0314014c029013615c415c83c5021a029c0b0418583ca65440814161a95a1b7c36c85d30896265c0a7409b805214641e2810d014e062ca1d83ab0b3e12fc098809b012360f4a56810f2c4e02442e94029878a04340538029078e0614b8781610c8665bc0f58693098a2dea0c2c3c5021a029c01483bd01b2001c369986123064e2409840d988c2104c21981930e9100a61e2810d014e0ae415e80d928de00a40138451014a1b1c2268b7b0bfe248205bc55729fa029c02b409580863d0a034c1cd012a030c933806903ba1464861406980d2025605b9253030a02520f3d83127de1eca0eec1b3035a46dcc189238839b030c03dc3a91a3901a637480c306d2001c1e083a9039a0a0c034969100f63e82034c3c524725b1403441cda4ba499c8db956b05be06920c2d26704e209d492190c32cee45441d483a70506550c0ee40b78186494c933809504ea430cc00923904e2490c8dd88d90f650256933915124a60da40618185012a48e40f4833903ce48e48a886e9039a0e9c1d483ab16e60a0c5c38285050e1cb418a94d72791025607498312f7646dc86181b3012a1a2405b924b0f8e219c1cd82db05c65b3c92141e981860614933925d03d260c4bdd91b72ad6430c16f81b3034907a63d980c283cf499c0d6964721850776142924a83b70efc06941c983da13f20dcd0bd222e141488c407d8f3a00c45c1405780ae013c3bb84bf29de01f4a7e85db0cb23e82090c4cb05ee255a03ed3890d8a0eac03e85ff0762265a03ec6ad0d8a0eac0a7405780ae53bc601405780ae1e6460240578302300c018807c809f16742cb804f1806015c03ec79d1801015e2cb804f00fa00c4602404f8372015c0278121038b0ea400f8282824316747d0404f838a069438d80570ede01f42ce85810372013c47e88a902422fec26688e50cea5ab41d38bc8824301f40dc858100ae07140d28b8712f21674027879d182e240c420871b0ef2132c15f82d507ea3034331820507c20bac090975e838b167403e8c1903730eac02bc07d0b3a160402b8c1903720cc42df85a3099a2f5c5c2826129420ebc5e341b98b3a015c03e8c19037212c45f641b9899e167402b8bd7170a098403e8c190b02110c0dc83af0dd265b45e341b9970a2f5c149852703722f1a0e1d485293e57020dcc6e9290a527c2ae4057838616040dc850b097e071439c854b03921dd402b97f0839307142a58739038601f42ce85811ed2) (q (ReplayFast.packedGroup 6 0x339404a402580aa1e6c007d96f001e00a4012943b0a76227cc9b8bd9034a2e1c1c28581180a0b0c130844103861ba2007c00f004a1164b30400f804a227c007996f0112011c355802928760fcc124818b1c724214031813100821b1c261808b0dc6140412a803b09de33cc2f490c924f246f405a8a6480c73f4c95840418262070426184c100ee153401dc5e9250d00a60078181004a0ebc014858b0aae50ec02a996f0efe115c29d80890e460e140c583bf0082034484280670272018c60e8c230e2e00ea033cc1f19ea271c67040418b161a9c05a804132d6220445493bf29fe0a6c6354029830200a4012943b113e0ebc03385991bea339c05a838d32de366c0cb8c5c80d70ec4258986707e23474cd689ee80cf64dc0378067004a0ec4aa6805532de14ec1c2806a80df003c3b54067801e1dac0149937287633dc1d880f100aa55340ec9841119622fcc74996f1b5900a6cb7889f03020094a1d83af005216646fa8c5d107a339a014c00f01120ec4aa683af00524f341c28599004a50ec02a88c500d636b40ec80f1067e564431f806680d701ac4d78c4b18723d3c64e406b99ae34947a78cc080530094a1d85991cc6326c4d780ca804b50ec012806f29de00a2033c047076d00a60c0996f005239049e686af18ce003ca1280891c7e062c0f285a902f60932014d96f00aa14ec0438dbd18fa032c09e885f29aa01ac3c2867d075e019c01484650a2101aecb7853b010e31f400785991d26062c044806a810f0e1402a800f0d5e50941d78089031655341d88087012201ac6238c7f1e9e30ca048ce95039a642c6b540879c0a315c035c17d0b5201aa037c02529de3a84c7f94ef0ef61c4c007808900de0fcc74d406fa9de1dec3898c8503ca01bc0bc8dc3071250ec2ab85a9031601ce12692a880df0094a1d8e731c9201bc2cd8e6a80df63fca1d855717b2062c63b8249001e02242c385a90b3a4ad2012d43b001e00940378e490b3665bc7358bd90b0e0924044859d18ee062c2d492b480df65bc0c094ef1b4e015400783af011210346f7954d07620cfc0ec89bb01e10096a1d806f0302181402a800f0ee665bc35586c5075e011c3bf86e3087253bc1d885110112150caa6853b0cd25e241df868f010e022c67484c90132009411d97c118ae311c19f925a80df53bc3bd871332de32146e182c30712015468886a131e604f2031c1e5264d0156a77943b326e003c02a8b8317aa2f8c0c08c17180211042d3853b074612dc421822510c2525c4588063122e53fc604862f066224cc60740639f7a650caeb99530505015600783f32876003c3bd805532de12dc04480b1017a01bc1d8806319fa399c02080dc80c7003c161937b06e2218c45887f300e64e1c0318c9e80e7003c69389f90f7501be0c580bd337a4aa40b0806b83ca0932033c12928b501560078e971c8a34341c6826132de161c0be84b70586558c6408863038616a44588671088601542af8e8509621bbc4558ea880b3160477a85910b265ae446f402f8f3a3bca014c02f1c5a015c715800f005100be5e080571c5600bc70b800f0efd015e3ce87991c5200c4716402f805e38ac02b87991c59015e0178e2b00621e74714402f801e00ba01dc2c32a5500be5e08e2932de367438b943b1bee1c9404486772a9e3882014c79b1c51006e2c6847080070ea429d83ab00ae00ec00182c9074e03e4017946900520c0c183835b06b20f0c0c18059070659c434b8211034e006c32e98ee80b33474a5d856b00cd00a6c1883a900b253d4164802f28d2015c1d380f90a760eac01d80030bb6060cb988fa1005201ac2ed80731ae5016626184c100b204b403b405985920162017c53b0756015c001802f098612fc260806f00c260c4ab5406186b60d6403b402f875253d402b83ab0bae0e9c07c853b00760b240308383013604041e283c333aa55ac180843904aa00ba030c057075614ec00182c900b201841ad83c30c5601ba030c0570756175c29d80032ad660c43d9809100c10166ab9805880c3167c1b64057875600ec02b810101ee130c1d083a900c23e846c88073830a0312030c0a71f41015e03982c900ae59fc02c405780e60b2402b8383074e53940018077086210ac26085350bb215aca9f405780e60b24135806100ae197410883c880c30b24346868500e65d340308101078602cc03b4061859209f43a1868d0ef21b74164868504d65d3429d838104da00eccea83cf2f1202fc18380611e9102fe17e88f31f4102ce346868506020954371409781da0ad2039c35b025a0f72038d261014627ec29a403b80760d84ab5816901dd00ee1ae803a80df167c0c1403b80760404077403b800612743b340038592000c9d484370592000c1818173060e094c03b80fd0202278c3bc8555093e00ec3b2853b00cf019c7d0406b818a3b0c56b8ac704ea298a033cc890189000e21b82c90ef205b4035806709de01bc03b862b020203f42618bdd09e204ac24f85150eca18ccb5b80030706137429d83a91baa01c49de80b3041a5c04c9540718262270c895936d260e06b409240038d2e09b4135800280df0b24c18805880d7015c2c14067b06203ba02bc2570811013e02b8be680971ce404084cb0a9619440b58d86808316a429b95e72a9500461e2816f02c642ec85c824302d24254020801105be) (ReplayFast.packedGroup 6 0x21849d5886502e65e3c0d541f984ca09a413e406b8dd2080c0fc86c5319607ec01881d9014e150caa683f102e601ac20c899903d507e60fc873d2cfe40a4035c5cf00d507e6018812531a207e2101c6c53196080c01897c48407080ca2f82538062029a101c7350e7a029c035812503f307ac10181f9022d080e21f86c502fa1dc435483af076207c40f980070d8263bc37181730c7e1e7c353811a83f31ba434f85f5087e07e40be80c5075e0ec40f881f30d82096c32b41f9875603120f5c1f903d61e6464841eb83f21e740188c8c83bb283c8308350831f0cc40ee818f017209d20c7c1dd04ea06b40c781dd17920b145c3826104e2003c059828322ba303438c8f05009f013c007418f83ba06b43cd87990b5a09d4101818f038601fc08680b901061c0c39b826d22ba069c085862f29b2243c0d2939b30560e149d498311a29077637481ad02760ebc0dd82c507620a0c13181eb039a08440ee890c83d706b4141826303760b14374877101ba067c2e286c1019e0124c288e6d034e08640bb86252712042c2b28196827711d402b81ac80ff01fc04181ad03d60cc4acf813b034907ae018800f017206ec08685ad02760694acc8a4d0c7e194c0e181a70c5e244c48793ab2736275cc15819f070a130ca388d148277457408586b50385020e05c813a80ff06b403f8057050501fe03f83312b3e457401880810c7e1e641498c0c80ff00c408681ad0f3226040f58c0d0d3a1c6402b82830d920a340d28253052a65a45c38be7010601fc3c04295835a1e6401881eb181a1c64146863f052706940d698f1170d0a36018835d149a0a345c38a09009f163c2c2804e851b00c43298c130c7e24149d589d71bb21b845f741eb806202e45e4810d035a457432d98ef05061d845268c130672094cc8541ad835a2f540f5803117b106b63ce81ac83d71e640d641dd90c61fec458885f293a2804b7b85ed03af04d42d781d682e307740f58d7b0f3205c20f5c1dd00ae39741d5823482e30ec4770416d859a0b2c17a83d70c4105860b6817103b2058402481ea84b316bc0f2825885170434bd64123851639243cc81228093087435d804885170a2c0188e4485171e740914287ad6a042210fc21f09164aa213ec77709be003201cc26901590096012803884f3009482f4051804a014213ac0251f4108ae012822a84e30094d1340e5804a0392083c025020d09b601289e682070094081426b804a2dea0ccc025033109760128fac84b700946e84257804a097212ac02505250566012815884a700947cf4251804a237a062c025018909360128aac849700946d44247804a3642120c0251ef508fe0128dea847b009466f4239804a2c4a11bc025103d08d6012869a846300945314227804a2482111c025138508860128bac8437009449e4083804a020a109c025266508460129884841b00947c0420b804a26c2104c0251359080e0128976840300946a141fb804a325a0fcc025191d07de0128dca83e7009462041f1804a318a0f7c025182907ae0128eca83bb009476f41d9804a32c20e6c0251805070e0128b84837700945e341b5804a2fe20d6c02517ad069e0128c10833f00945f64197804a2f920c7c02512f506160128ca08303009465a417d804a31d20b9c025195d05c60128f0082db009471a4161804a363a0aec0251e0d054e0128d92829b009473f4145804a3b3a0a1c025074904f60128da2827300946f6412b804a3142094c0251b9d049e0128cdc824b00946414123804a391a08ec0251991046e0128c2a822f0094654410b804a302a084c0250b3d00ce16b8032820b06dc3938b1e81f303e4932814d240503e60a991b880b3009402c40f783ba0b7205ecc53072a30b200ec025049200743cb80bc81e30094244403fa95a00fa077c005105903a601285b50b5e3b8a06dc025022d03462fa871481971a9c34340c981b60a9a03cc2ef14dd00b60168493029e09a413280788117059c04540af8b9662ba03ec839068d01b60b3867e80af01f406480b30d8a02bc3ce83690196164c0368c61008e25cc0bc8861292e4eac4848a5300ae1aa4c7786e31c5e18fc06899bb1c450346c6580dd1c36275c707406d8196164c03e80c901661b143ce994d10c2525c9d5890914a601b465380470d5263bc37195a9195901b603e80cb0b266534a4b890914a6218c3f982c5019202cc3ce826306d21dec7b581e502f24f4c0dd81bd01a201b406e80071d823ac4c7783d91d8d0376c6885cf0e7a01aa036c18b1d72248403640d18962637c75c40cb80fa032405980af0f3a0da45e283db0dd20b14c6f8f6b180101f60598391071e01f2064c031016502fe0f68766816702bcd1540b18b2e06d2057c3af01621e743cc826305021dec05780c51de666f42c28e6529bd02c61d7879d0f320a043bd80af018a02c47548fa1107a34e2058c77b075e0a043cc80b1015e031405986090d3616bc3ce8c170f3a1e641c881e5097e633476640b38f3a1e64131877b1bd60e2c50d86a31d5212fc76686f31f4102c63cc879d0b2602e41d78c168137011c36397ac813317dccfc4091840a21cc4208f96811755e439d8690810f132c2eb402d805a009c08e8078801f003c60c406f975e4cec0c7934080cf120cc2a4063af42574c07c40558a2e1b5a020c3532a4100ee177848c8053)))) (q (q (ReplayFast.packedGroup 6 0xa7c02e80bb061e01ac0044057a38244c414291be805f1ddc9c48d2d2f3a050c0c080910016036401785b3049500be00580d921f2071c1ba401b82861fb40058091005e1e6400d859303ca026c1e1957332fa015c044856b0172188c1dc956d22ba525c107890901ee294c6f040578122002c0f285930036026ccbe9573078a0f0c3f6802f268a4d5c90380b50486055c3ce8057056220dca3b8347041e1fc2017c01b0122164c00581e5005e050c058809a816b6004107860c816365f404883c30fda164c3cc810701ca001c05c83b922ba600410a8d0101ee15ac306409ba5de15ac976402f828602442c9800b03ca4a0495483c52ae6022494b879901ca02e41dc915d1a02085c50f8273251d006e00d802f01361e64735409b80621e74733402f803600bc1d8879d00ae00c46c0402f8122006c00587990b26376c0179837292e242452999951dd65a3474d402f8f3200bc00dc01b0122002c2d481e50f3a026c1cb8031096d026e2ab818b001602440bd8031011201ca00dc7990136041c04d8db501220904005817b0b523bf4091858d2d1a39cc52988fd1152006c25f8e5481370244120858d001616a40bf409180a60244075809100a60972048c091035a063c00584b107620a0c09d81cd092e067a048c18f31be01fe13a8053831e1ce403f40198f32067a005c00b042602e4062400b80160834018800b8016014c63282210dd200640058c2d0d4a02f40628c5305821c6c2c999b7120a240ca1e8823012232147ff80b5013632ac13f867908cd024600c871b09a202c42cb80911955088600c800b194616140298c5318ca0b0438d8c2d2b1e24147de85bb1932031439c854b2086314c65586732bad087e07085d880a7002c10980c5003e310c63283a918ee0b1400c800b003e310c8ae8cab0e321a741d48c77185a09840294213806208361d580190f3a31cc02b83b1187d082e68e84bc83f70ce429c401980160062019c2d5006505fe0bf81fa8413001ccea4203816255020fdd3d506de19bcc4a41f388be003a0b5c75b02d507c6a7e87390b7a1d7a0f5c007079d07660038d14821b1bf43b140b3836a04d40dd4047848e02cc0834007808e04340038274835757441ee83b88333063c1d38146832b0b241804189b20655d43b0400b8f1603143cc800a830b0efc20a4183acee087c47984eb070a59dc0c28cb90146043c0c381891a3a45fc1da8577294a13940c1418589d60e140c080a3021e061c418800327dd06068bf826b08fe03220bec23d0b6a08aa0b9c8f3031d04ae7ed8fb9032a3ce2045d59f01165722092cd5100ae37ea08dc431304d045e012836c803b00747dc40f18062176a068c0310bad02ee90e830f252502be2dc8494813f040421e4099a292491c1429250811b498407340198032060203ac3c3042e196c05f406b832a066c965983123d901a63bc8777032252b400e8faa802f5184034400b823602640468019030202e40f8872d013e07cc35f825f002e2264489800b2706086495d80f0802f00641dc81810b4216b42d8820d082a07ec0f58dd30e724e8c25f80508017023416d800b04561ba2005d3ab283a046c046809f03e6097c00c81810d7e02e40f88191021a026416d876d001601ac08b865b31de1aa43b4803502e603c49dd80172d9e18e414881eb21fe124413b942c80d7026400588231f7a046c046809f03e6097c00c81810d7e01ac08684370eda1a849ca827f1182117409284c700ea51c41e7409f817207c4160811b0412082c14083a922ba05f4110811704c260acc7882050d42218442f8fbd104621049ca8ffb31a61f0c2128245067a543a04cc08d00d6152c16d80990752050a04cc0b903e20b0400c818103f616b439583bb0eda07cc35f88990dd2244c488890f2756535429c8173033203c431c809b062e141c51c8116811b04ac046801f03e502361d681f10502084c1ae806b00320604374854b03f616b400c818102366434a4b89170c5e14e40b9406b9eb602641a581f10ece0d7409582c10032060419c81730dd202bc0fd85ad0c5e2444a6a809f01e201ac0468147017613042ed40bb88560ea41dd817d07122002057c08101331994035c06b2b7a07c2035c01903023d6c0b9806b0ece18fc55f80990c5e244c48793ab273620fc10986e9321a046a04cc1fb003216b40c0406b861600640c08f5b02e60ce41ae836502560b04035863f2b2207cc04c80af122253541ab40af86ca00640c08f5b02e61adc39488990b420644300820d015e292204cc01903023d6c0b986b70132236c37082788133243c9cd83a902365a4c0be406b810207ec03a8f5b02e600640c084c7098616b409291a103d500661d78019076207ca032c64f0c4a550cbfb4019813207ec0f883ab02fa0b14035818500ca175401881d90032045c06884bf024900663548019000e63ba00cc03103b20eac0be81f104c60a04032806b013217540fd818502e603c435d80bb0556614c3a98018817712fc9dd81250c7e53fc47799f0813301ac0c283ab02fa01942e881eb075e07c41d881f304c61ba48d5837280cb5fc40ec83ab02fa01ac0c296a12a9a0ebc1d881fb02e607c40f98065058a07ac25f812501321d343a7959080d70eac03594fd0b9a07ec2e781eb0d8a4e240bb85970bfe05f41d783b103e202ec0f994270f22) (q (ReplayFast.packedGroup 6 0x25402a804d0c8601c4005874509ee55bc51a83af038102c6013807f012a0154026864300e20db40c792290211017602a809500fe190c038964f021211e48ba4055804e005404a807f02ce102c02a83330d21009e026809500fe190c03883ab00ba07041d38147029255e4042802701823f3408b405d874e133c1d5804d012a01fc321807100ba102c01280b102620a1c7e640b180e2089c02ec3ab009a025403f864300e2002c0c6805d0e8a23d48c18130809b013404a40af87860efc195407f80e21de43838015013e002c774800b0eea1de4038807f2c3604c40958fb9035a09243cc821080ff002c3ba8779015e3f6c0f2807e815f1dd4038800b1dae12fc01fc109044600fa04fd67f03da04b427c80b109ed025604f8095002a01c4057967f03da04b40b780bd060502be1df809f801601c404f83c70d5a02bc0629677097e064413a81310255031600583c70d5a0322057c7750191027e084809e812b002c04a83c7075201c4a7a84bf044e027e1118d2a812b07b41d38095077e57fc1c19831099e471c08f409587561de4038800b015e027c1e38183004a025204fc3ab015e027c03881c103da040400383c32ae659c41d580712fca0f7410780bd0706047caac860d046213dc47483ed021102f6a358d87016311e408440af873a01c41d581c10ef2002c1d483bf078e59dc04a802502123f3425f80de813f0ab403883ab03821de400583bf078e59dc04a802509d23f3204ac0710382002c695874501b609b42f78b1c80e366ac227917f00e1020e1d3801480e3112400590292cfe0f1c041819909ae01c4a0681a3028101c62249029001659fc1e3808303321ddc32182d3081601c2041c7770c861124814967f0d061a5c34586171f9a23d42b68083028e02bc1d985270029020e22487772052020c0ff860081071a0c34b868b0eee185c22490292cfe190c4798095089240a434586830eee657421b98270a3a5efcbc985230346102a038c77700161124814967f078e190c345819903e2516c13a406f800e1eca033c5a1302e07040578e43089e1d9c0869817020212fc363980d2fca13e41f29423002a082c133851280bb0eac13a405580aa102a017c3ab0029006e32d80fe80330e140f581df02b216d400d81a5050600bc0678018805f464c16f913c803708e400d801d803a0e5c1c9811c803b32dc1cc8200803716d40679193227a0b7c0ce8799300e1cb409e401584aa00bc1df8091078600540418089003a5b04a339573078a65f40ef87ed0316002c00d83b9048e011c1858059089e12fc7ba809f15be5ef407c816500ba0574167863102b603a4849405d8b6a1e6c9a29357016a1f3202cc047020e091c02e81030b6a633200dd4670316037408094fd0991005601783bf2ae60074cbe83c30fda062c1d883ad04aa083c02c80151b4a1e6409e4015805e0ec400e818b078665f41df82550fda55cc107801500b203948ae8177001655f4a4b8909003616d42f08de114a604e200dc00b005e077c00e8177031609541d883c332fa0efc3f69573041e0164072957d10c61fec0eb9497122e0f1400d81390252049cace80b50b9607da02cc0670fe217940f691ea802b00bc00e8255075a0ec40ef817700160934058957d10c61fec0eb8015076208d200ac0b1005e00740c583ad07620934048808906861fb4ab9820f3002095414083bf28ce0f14cbe83c303be620c0bb84d700b207b4037961120de64743db848f097e08b4a1b917507ee18140388165056a20dc41987d710161f2400a40b18762041a00ad57d058a218cb8b87f3002a06f4b0e81b080bb01740a940678ad607b481e405d828a1f440a6402f828600740c58091005e01741a793ef03d50176b23801c805f001c0a1801d0fda062ca568091001607acc3c93ef00ba019c0f280b133aa00bc12a90d31d86404c11883b11a3902c600e814303d661e4a56800b04aa3b0c034c6db0191019e00e814303d661e4005836304aa3b0c3da852b0c5901760c594ad0e0215bc082402f80ce52eccb1401d803a01a401780b1017a050c02e40bd89020422058c01d012202c40a188f280d3168403440b181220074b87800b016203bc2f08068816302c400e80690b4200bc11340b1803a02c403480df0b4200bc1d8813081630074b8782550016050c0ee409b8172010a034c14300d101ae3ac869880d3007412a8091001601ac7e592ef00d223ccb8781dd00e7093c14497da80d3002c048801d04aa01ac97780891f9659dc03481dc80d702440f2800a80d307ac1a985752d51017600e82550122002c65c81b72e1e59dc0ee401d84aa0efc02e800b003a074c0ea804d2439007612a83bf00ba0074005916103a201348a4405d80ba077c12a8073003a0174048825500160efc8cb81cf24d25c3c0b197d923a9007602e809100d601a404d87750eee0072034c06900ba026c34987750eee09ac25f8130813701a402e818080d703cca38805d01220f0c12a87672cee12740b483bf240a17948ea406983da01a412a80910e0e1c0438281c9137e076a034d67f02d213da02ec0910112020c1df809101120f0c02e81ed00bf1b6c3b3405d812202248ae957307620954034821707861b241409467078a002c762805f03da59fc36e8adf0652052c0b480d302ca481486e8a3d24161edc18889df2a1e) (ReplayFast.packedGroup 6 0xf0c00c819500220024cbe802680130044013800930020ea4b6083a706860efc1e18019032a004400383ab001e08fc118860d040e0e4cb0781d51652064a00cd8310022009c1d483a72a8600241d58231049a091c1df83c3035608fc00c8011077e0f0c00383a9074e4ed40c28d5f0686003c1c981932126026418781d5230d0066ab9983d041d004600780090786038c0444009878602fc00c802707862afc01283bf0032006c06185810b420e9c1d496712a761d2c1e18007075607b4afa85db14de51a46af91e7097e130c00797bb00a259fc25197e50e3e00245878329034206cc02b801c8013052c0078a3d1672473c0088009003900465bf91fd240a05948f480112bca107c900911703364a8a008c1b9026a04ca004c14b001e077c0ac82372bda24543d685f30a8200dc00880090a0a4352012c3bf00360a3c00c83ab2bf6603c2ed84c32fc9006e1e183ab157e175a00cc37f0ef2132c01683d532fa0ea41d380252ae608a4a33800f2d820d0c3a583bf0786001c1d581ed00ce1d9c01a80b53002182c84c88e9003600640c98165268a424c3f882ae806b07b401683d506fe0efc1d58779002e16942eb402daae600941df83c307520eac01681ab041d0096012802d94d265f2012c3a9074e0dfc1df802503fa55ccc22822f0e6e12ba012d573077e0ea41e183ab035601d200bc56b010d003e007804b04e9003e00580170096003c01a810b007206d42e3872b0122070c0e280b9034a06ec05982c1004a067cc98891312223ef4a6a95d7062e0c4c31f821906724aec3b380f1034e55e420b8e76804b02440e281a5002e02e40dd82c10072002c025800f036a171c0128737034e18bc48894d500750096012803501220714268877903ea005c01a810b007202443bc804b001e06d40e281a5017206ec44481c3040a002c05985c7248a0ea401682830312069c10e923e807300e40124035804a024401a865b0092180c16482d521a6450a024c0490d8e0a2a024c0170096003c0da8769004a067c34085db32622be448981a711222404a7e8196804b005c02981ef0016012c00781cd0b82070c0278283009200942ec8f55034e18bc48980cb00a900960248017004a014c0f7818d0121012600b81cd0096003c11288b1036a01244a88055897e065a029c04b0e9609d2024c017039a067c221800b0096003c2e081b50bba0124b5d404f87520242025c04b0756063a025c017009612c40cf404b8016012c1d581ac8097005c00681cd0762125c14140178f32005a024c177004d005e00b813b0756005e13a80170092304a00bc017180a161405c8bc900a607140d282c1000e63bc6068b8703f6222a024c017180a161402997e700a6071400b8c05170e07cc352825f120a291c8c08bef097e2f9a00bc275007209d402981c5034a02e45e4801717f6012431f865318260ea400580f5050501265fd8049095e002c5fd80b91792014c0e281a50582160439b8c13075207cc141890329aa56d2024c053001602e45e4870305aa450c3af836306ca10dc03b83a903d2130c14192bb17de01246094017802e1ddc32c8274802f09d40278bfb01722f240c7800b026a005c1c2804a802f005c061404b831e02e45e48bfb0eee1344811872f026a0de4933403bab6a5f9a01cc4d70eee196439c8abf0a96165c09b805308d2012a017c3c70fda063c47884e5021e0daa016c4a315f100ae0c5802680530f34390400d80160ec4006879129fa1cf439f83ab0e6a1d043818015031e0374013951328c200a401583bb20525e6c3e2817102c20964092402b801a1c0c39a873d075600543c8802700521d0439f946107620374a8986c50eea07ac1ad800b07e2063c00a94fd09a26154bcd813f047615c4015830709f21854b21811a8057002c76183410a261d4412b4029877e0f0cc188302801b1dd4268802b091a1aa43628039002a11bc29382cb004600a4017800d04de0fbc01683df0b9a247a017c02b0d5213443ba86c5088e00e400a846f004600bc24680a91cb62cac1b3805d031d00e6268848d0d5217f409782d506fa023c22a8492805f0334101402b805e13442fe846f005600e401d8e5b16565ecc2bf9389031e0154277806280ab17f40c784f903da094a01dc02b00761344a2f856b03da13d201dc4d10bfa00ec237803928be1dd42e6818f0682029c2898760807700ac268805509f500e6015877509a212342fe803b05e613ec01c80558ad6517a01cc3c316563c0c0b9402b8eea1344246846f0bfa00e4214805500565ecc2bf84f309da063c032803b0786029c0b9864101f63452032c4d10afe396c031ca2300bb016c053402b89a21dd424680390bfa00acc41968a80ab1734b5384ed301100ae3ba84d1091a00e42fe86c50f2a632c02a802b07ee063ca338b2d014d01562688775091a0b342fe8186809b090c03e403982da05d42d5402989a21cf436287750c4a1aa432780650d6663b424683ef00520464006846f03f202ac15280ac80531cf431d4027817a02c4013801500fe025402e8055009a190c03880c1014a00e43488063128e00a201cc109002a133c51285950c660a1c239816d00720ee2052c071017a0424058805d00aa009c00a804d012a01fc32196771f9a070409884cf144a1654299848502da029414e40c180ba517a05ec0b100fe))) (q (ReplayFast.packedGroup 5 0x5cb23802080133b0c06b817d003a06a419d917b2306033c11c400580f6000601b8031004e00a400483bb157e18d40128001127e017a000c0090016001401683bf11ea160401b83bb0a72000455f8027005200c40c880330ad2001c4968cf304862c0c289891f02aa1d9c56e80e715d213b430d885d283633bc97c81cf333252da016c037004e064407e80c70dba4e24270402383b20062004c005004623cc0138029001256541e183030e1200b401d805b2ae603843548884805b00c40164023804e00a40049595007257dcbdd86ad0142008c01dc025077212fc37385d88073009c00481d9014d002600280150012006c926400980160054002800911e500a600286950d1a00a401c86dd11e500e601c8377002900e634686950dba0b6c01480370e961a3434a8005004a001cacf801f06ba0824145892d19e600f4182870300f201b4581804d1b2e039a014c037000a00e41df80288073006c00a4029aae600a408a4037804e010c01d8088806717642228108800b001401384e93062029c01b8191006601cc002802709d260c4053803706ba13bc0968abf0ece1b842ed403783221cd42778763091a0bcc0884033800a009cc1880a70e960094acb800b000e267c01983bb14f23c0c073803705b6007c02684ef0a4900de0c8801509de0ddc3b385130db615a410f4033814e064427481eb09de05ac31680810bb500363a58018800b00347d18004801b003401c8027014e064432c400d8eea0034b508659014d0036006802701a2029a002c005097e60c401387e30eea009c3f180a7001a19642ea4005804e00dc002821b001a5ecc730845508a660c465c80a70242132c0198014800b0094acb800b01de00141e283bf1a06011400483c323a6005401f81ed12cd00fe0af82db00321d5400f804c8077000c00c40399cc2009a01ac0152b3656843b39817021e00940c58cfb0fda0d041b58d8d0bb612a41544025810600d401298312ba500d6012834903d500961df809b074e00541a4803500160e9c00a8027031618243f69883295a1cecae486ed011609f42b780a3013a00ba00dc00900150066005802d004a0934083801b003226bc11840378eee00fa00dc00b005a041c0bc802507721b2400d824d002a1ab425f84c7098a01840f580af2ae65f94181870905960b3436e814f0462221401387e3147a0e344c99459017500d600d81ea805b00ac0539831002a00ac053804307860034181870f013d00ae006802a804b0ebc1188107071a002c0f283ad008e016425f883d04a1006e1df8043004e55a400682310016041c41e80b7003309443cc878c8023452c9684009877e) (q (ReplayFast.packedGroup 4 0x44c67d991f01ce001c56b8019002a0d74acf925f007e08ec277802e800f000c012991f000200140878cfb06820ee4c9c801502261b240a786a92802039c14081870126565cc4187ed031652b400580a728a615cc1ae81d92b3e193413d85db006a06fc39b848f00d62aac1168add0466001c41282b510661f2406a8e6f21060784a87400781ce001cc4090e3168a06bc8b6922d02a22cfa003cadd012e20cc3e480d51cde543c0f0914102a245ba002c005014e1d2c000800328a6005416d8025323e0d7400f959f28c2176c58184bf30aa02345e9804d23350016000964700060054011802500060ee4140991f000a005416d800b07762c0c003925f15ae039c00c874b0099001e002802500060eec1dc86c90502647c00a82db0002620ca56800b01460a84151917f092619343da806913f6123c0068b03000e1c448ee804d0c4d001e59d8a5b174e2c0c00381e30396431c004950f009a108492c4009974e00445a28c48800f296c5d38b0325f2001c00892c90fd64b6c00992d4800f2ceca878ac301da0d1c85990e921e24384427850910690016012800129ca0214a308003002a153c00c400380020de4001800b004a0014044806f000e079c1d499292a42549c0044005800a00041bc800306fe52b4005806f000e079c1d480410012) (ReplayFast.packedGroup 1 0x78001000a0eac001400580360006002800104a600aa000c001000b0054534801880030004012800b0006062c002810f2b2e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39366 : (runProg 6 (evenMask 217) (s39366,get4 s39366 0) p39366).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4121 := (m.poolC true [21, 22] [1] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4147 := (m.poolC true [21, 38] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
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
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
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
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5960 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5964 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5980 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5988 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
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
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h48 h64 h78 h79 h86 h95 h96 h104 h106 h112 h120 h122
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s39366 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3471,Z6409,(R u1 Z4 1)⟩,⟨Z869,(R Z4186 u86 86),Z7130,Z869⟩,⟨Z1788,(R Z4880 u78 78),Z1788,Z1788⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5443,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u68 Z166 68),Z3671,Z6715,(R u68 Z166 68)⟩,⟨Z1129,Z4352,Z7297,Z1129⟩,⟨(R u104 Z1965 104),(R Z4999 u79 79),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u117 Z2739 117),Z5654,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z3875,Z6813,(R u104 (R u68 Z378 68) 104)⟩,⟨(R Z1336 u122 122),Z4612,Z7479,(R Z1336 u122 122)⟩,⟨Z2194,(R Z5114 u86 86),Z2194,Z2194⟩,⟨(R u121 Z2937 121),Z5866,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z625,(R Z4047 u78 78),Z6947,Z625⟩,⟨(R u95 Z1487 95),(R (R Z4763 u78 78) u86 86),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2348,Z5289,Z2348,Z2348⟩,⟨Z3183,Z6184,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3530,Z6478,(R u65 Z25 65)⟩,⟨Z940,Z4232,Z7181,Z940⟩,⟨(R u4 Z1828 4),(R (R Z4909 u79 79) u86 86),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2623,Z5482,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z208 65),Z3727,Z6737,(R u65 Z208 65)⟩,⟨(R u95 Z1169 95),Z4390,Z7349,(R u95 Z1169 95)⟩,⟨(R u104 Z2007 104),(R Z5034 u79 79),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u53 Z2760 53),Z5697,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z440,(R Z3902 u86 86),Z6865,Z440⟩,⟨(R u95 Z1374 95),Z4674,Z7527,(R u95 Z1374 95)⟩,⟨Z2224,(R Z5163 u86 86),Z2224,Z2224⟩,⟨(R u57 Z3000 57),Z5982,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z660,(R Z4092 u79 79),Z7020,Z660⟩,⟨Z1533,(R Z4784 u78 78),Z1533,Z1533⟩,⟨Z2401,Z5324,Z2401,Z2401⟩,⟨Z3317,Z6242,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3566,Z6542,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z986 4),Z4260,Z7205,(R u4 Z986 4)⟩,⟨(R u53 Z1879 53),(R Z4935 u79 79),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2668,Z5526,Z2668,Z2668⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3778,Z6759,(R (R Z275 u78 78) u86 86)⟩,⟨(R u57 Z1239 57),Z4480,Z7401,(R u57 Z1239 57)⟩,⟨(R u120 (R u104 Z2062 104) 120),(R Z5065 u86 86),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u53 Z2822 53),Z5740,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z540 u79 79),(R Z3987 u78 78),Z6902,(R Z540 u79 79)⟩,⟨(R Z1415 u32 32),Z4706,Z7647,(R Z1415 u32 32)⟩,⟨(R u48 Z2247 48),Z5205,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u121 Z3038 121),Z6040,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z678,(R Z4126 u86 86),Z7056,Z678⟩,⟨(R u96 (R u95 Z1637 95) 96),(R Z4807 u78 78),(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨Z2417,Z5360,Z2417,Z2417⟩,⟨Z3373,Z6300,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3594,Z6622,(R u4 Z150 4)⟩,⟨(R u53 Z1032 53),Z4305,Z7249,(R u53 Z1032 53)⟩,⟨Z1942,(R Z4963 u79 79),Z1942,Z1942⟩,⟨Z2706,Z5558,Z2706,Z2706⟩⟩,⟨⟨(R Z333 u79 79),Z3803,Z6780,(R Z333 u79 79)⟩,⟨Z1302,Z4512,Z7440,Z1302⟩,⟨(R u106 Z2163 106),(R Z5088 u86 86),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u120 (R u104 Z2904 104) 120),Z5815,(R u120 (R u104 Z2904 104) 120),(R u120 (R u104 Z2904 104) 120)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4018 u78 78),Z6922,(R u68 Z574 68)⟩,⟨Z1436,(R (R Z4742 u78 78) u79 79),Z7730,Z1436⟩,⟨Z2319,Z5232,Z2319,Z2319⟩,⟨(R (R Z3100 u122 122) u128 128),Z6092,(R (R Z3100 u122 122) u128 128),(R (R Z3100 u122 122) u128 128)⟩⟩,⟨⟨Z759,(R Z4158 u86 86),Z7079,Z759⟩,⟨Z1712,(R Z4844 u78 78),Z1712,Z1712⟩,⟨(R u64 (R u48 Z2457 48) 64),Z5407,(R u64 (R u48 Z2457 48) 64),(R u64 (R u48 Z2457 48) 64)⟩,⟨Z3424,Z6354,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3489,Z6422,(R u1 Z12 1)⟩,⟨Z887,Z4194,Z7145,Z887⟩,⟨Z1797,(R Z4891 u78 78),Z1797,Z1797⟩,⟨Z2581,Z5452,Z2581,Z2581⟩⟩,⟨⟨(R u68 Z170 68),Z3677,Z6719,(R u68 Z170 68)⟩,⟨(R Z1150 u31 31),Z4362,Z7303,(R Z1150 u31 31)⟩,⟨Z1969,(R Z5004 u79 79),Z1969,Z1969⟩,⟨(R u117 Z2743 117),Z5674,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3879,Z6824,(R u1 Z392 1)⟩,⟨(R Z1340 u122 122),Z4620,Z7486,(R Z1340 u122 122)⟩,⟨Z2207,(R Z5132 u86 86),Z2207,Z2207⟩,⟨(R u121 Z2941 121),Z5914,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z4052 u79 79) u86 86),Z6968,(R (R Z647 u78 78) u79 79)⟩,⟨Z1506,(R Z4768 u78 78),Z1506,Z1506⟩,⟨Z2356,Z5304,Z2356,Z2356⟩,⟨(R (R Z3207 u122 122) u128 128),Z6194,(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3538,Z6486,(R u65 Z29 65)⟩,⟨Z964,Z4242,Z7188,Z964⟩,⟨(R u68 Z1848 68),(R (R Z4918 u79 79) u86 86),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2639,Z5496,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z218 65),Z3733,Z6743,(R u65 Z218 65)⟩,⟨Z1178,Z4400,Z7359,Z1178⟩,⟨(R u104 Z2011 104),(R Z5045 u79 79),(R u104 Z2011 104),(R u104 Z2011 104)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z5706,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R Z466 u42 42),Z3954,Z6876,(R Z466 u42 42)⟩,⟨(R u95 Z1378 95),Z4685,Z7567,(R u95 Z1378 95)⟩,⟨Z2230,(R Z5170 u86 86),Z2230,Z2230⟩,⟨(R u57 Z3010 57),Z5990,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z664,(R Z4104 u79 79),Z7034,Z664⟩,⟨(R u96 (R u95 Z1581 95) 96),(R Z4790 u78 78),(R u96 (R u95 Z1581 95) 96),(R u96 (R u95 Z1581 95) 96)⟩,⟨(R u48 Z2405 48),Z5329,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3331,Z6254,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3577,Z6552,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z999 68),Z4270,Z7220,(R u68 Z999 68)⟩,⟨(R u117 Z1905 117),(R Z4943 u79 79),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2690,Z5531,Z2690,Z2690⟩⟩,⟨⟨Z281,Z3784,Z6764,Z281⟩,⟨(R u121 Z1268 121),Z4490,Z7411,(R u121 Z1268 121)⟩,⟨(R (R u104 Z2078 104) u112 112),(R Z5071 u86 86),(R (R u104 Z2078 104) u112 112),(R (R u104 Z2078 104) u112 112)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z5745,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R Z545 u79 79),(R Z3992 u78 78),Z6907,(R Z545 u79 79)⟩,⟨(R u96 Z1421 96),Z4726,Z7665,(R u96 Z1421 96)⟩,⟨(R u106 Z2270 106),Z5210,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3050,Z6050,Z3050,Z3050⟩⟩,⟨⟨Z710,(R Z4132 u86 86),Z7063,Z710⟩,⟨(R u96 Z1644 96),(R Z4812 u78 78),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2421,Z5370,Z2421,Z2421⟩,⟨Z3382,Z6310,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3613,Z6644,(R u4 Z154 4)⟩,⟨(R u117 Z1065 117),Z4310,Z7254,(R u117 Z1065 117)⟩,⟨Z1949,(R Z4968 u79 79),Z1949,Z1949⟩,⟨Z2716,Z5564,Z2716,Z2716⟩⟩,⟨⟨(R u4 Z340 4),Z3823,Z6786,(R u4 Z340 4)⟩,⟨Z1311,Z4533,Z7446,Z1311⟩,⟨(R u106 Z2169 106),(R Z5096 u86 86),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 Z2917 57),Z5826,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4027 u78 78),Z6929,(R u68 Z583 68)⟩,⟨Z1447,(R (R Z4748 u78 78) u79 79),Z7760,Z1447⟩,⟨Z2323,Z5249,Z2323,Z2323⟩,⟨Z3105,Z6114,Z3105,Z3105⟩⟩,⟨⟨(R Z779 u32 32),(R Z4166 u86 86),Z7085,(R Z779 u32 32)⟩,⟨(R Z1736 u42 42),(R Z4850 u78 78),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u64 (R u48 Z2464 48) 64),Z5415,(R u64 (R u48 Z2464 48) 64),(R u64 (R u48 Z2464 48) 64)⟩,⟨Z3430,Z6364,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3496,Z6440,(R u1 Z16 1)⟩,⟨(R Z913 u86 86),Z4200,Z7167,(R Z913 u86 86)⟩,⟨Z1813,(R Z4896 u78 78),Z1813,Z1813⟩,⟨Z2598,Z5462,Z2598,Z2598⟩⟩,⟨⟨(R u68 Z174 68),Z3684,Z6727,(R u68 Z174 68)⟩,⟨(R Z1155 u31 31),Z4373,Z7316,(R Z1155 u31 31)⟩,⟨Z1990,(R Z5011 u79 79),Z1990,Z1990⟩,⟨(R u117 Z2748 117),Z5679,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3883,Z6834,(R u65 Z421 65)⟩,⟨(R Z1363 u31 31),Z4632,Z7499,(R Z1363 u31 31)⟩,⟨Z2215,(R Z5137 u86 86),Z2215,Z2215⟩,⟨(R (R u121 Z2945 121) u122 122),Z5962,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4064 u79 79),Z6982,(R Z651 u79 79)⟩,⟨Z1510,(R Z4773 u78 78),Z1510,Z1510⟩,⟨(R u48 Z2363 48),Z5311,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u95 Z3256 95),Z6214,(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3543,Z6514,(R u65 Z33 65)⟩,⟨Z969,Z4247,Z7192,Z969⟩,⟨(R u104 (R u68 Z1857 68) 104),(R Z4923 u79 79),(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨Z2649,Z5501,Z2649,Z2649⟩⟩,⟨⟨Z238,Z3739,Z6748,Z238⟩,⟨(R (R Z1204 u32 32) u56 56),Z4412,Z7389,(R (R Z1204 u32 32) u56 56)⟩,⟨Z2016,(R Z5054 u79 79),Z2016,Z2016⟩,⟨(R u117 Z2785 117),Z5722,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z493,(R (R Z3976 u78 78) u79 79),Z6885,Z493⟩,⟨(R u95 Z1385 95),Z4690,Z7589,(R u95 Z1385 95)⟩,⟨Z2235,(R Z5184 u86 86),Z2235,Z2235⟩,⟨(R u57 Z3014 57),Z6010,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z668,(R Z4115 u79 79),Z7043,Z668⟩,⟨(R u96 (R u95 Z1588 95) 96),(R Z4796 u78 78),(R u96 (R u95 Z1588 95) 96),(R u96 (R u95 Z1588 95) 96)⟩,⟨(R u48 Z2409 48),Z5337,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3341,Z6274,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3582,Z6557,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1008 68),Z4281,Z7228,(R u68 Z1008 68)⟩,⟨(R u117 Z1913 117),(R Z4950 u79 79),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2694,Z5539,Z2694,Z2694⟩⟩,⟨⟨Z302,Z3791,Z6768,Z302⟩,⟨(R u121 Z1276 121),Z4496,Z7423,(R u121 Z1276 121)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5076 u86 86),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u117 Z2846 117),Z5790,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4001 u78 78),Z6913,(R u4 Z554 4)⟩,⟨(R u96 Z1426 96),Z4732,Z7690,(R u96 Z1426 96)⟩,⟨(R u106 Z2282 106),Z5219,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u64 Z3069 64),Z6061,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z718,(R Z4141 u86 86),Z7068,Z718⟩,⟨Z1659,(R Z4818 u78 78),Z1659,Z1659⟩,⟨Z2444,Z5389,Z2444,Z2444⟩,⟨Z3388,Z6330,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3639,Z6678,(R u4 Z158 4)⟩,⟨Z1087,Z4316,Z7283,Z1087⟩,⟨(R u104 Z1954 104),(R Z4974 u79 79),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u53 Z2728 53),Z5575,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3837,Z6791,(R u68 Z361 68)⟩,⟨Z1316,Z4546,Z7451,Z1316⟩,⟨(R u106 Z2177 106),(R Z5103 u86 86),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2922 57),Z5835,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4032 u78 78),Z6936,(R u68 Z590 68)⟩,⟨Z1472,(R (R Z4752 u78 78) u86 86),Z7824,Z1472⟩,⟨Z2330,Z5256,Z2330,Z2330⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6130,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4171 u86 86),Z7107,(R u65 Z840 65)⟩,⟨(R u106 Z1749 106),(R Z4868 u78 78),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u64 (R u48 Z2473 48) 64),Z5420,(R u64 (R u48 Z2473 48) 64),(R u64 (R u48 Z2473 48) 64)⟩,⟨Z3455,Z6384,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3503,Z6454,(R u65 Z21 65)⟩,⟨Z917,Z4220,Z7176,Z917⟩,⟨Z1817,(R Z4903 u78 78),Z1817,Z1817⟩,⟨(R Z2608 u122 122),Z5476,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u1 Z186 1),Z3719,Z6733,(R u1 Z186 1)⟩,⟨Z1161,Z4385,Z7339,Z1161⟩,⟨(R Z2002 u40 40),(R Z5028 u79 79),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u117 Z2752 117),Z5685,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3889,Z6843,(R u65 Z428 65)⟩,⟨(R u95 Z1368 95),Z4644,Z7509,(R u95 Z1368 95)⟩,⟨Z2220,(R Z5143 u86 86),Z2220,Z2220⟩,⟨(R u57 Z2951 57),Z5970,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z656,(R Z4078 u79 79),Z6999,Z656⟩,⟨Z1520,(R Z4779 u78 78),Z1520,Z1520⟩,⟨(R u106 Z2380 106),Z5318,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u64 (R u48 Z3267 48) 64),Z6226,(R u64 (R u48 Z3267 48) 64),(R u64 (R u48 Z3267 48) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3548,Z6526,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z978 4),Z4254,Z7198,(R u4 Z978 4)⟩,⟨(R u104 (R u68 Z1863 68) 104),(R Z4929 u79 79),(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨Z2662,Z5508,Z2662,Z2662⟩⟩,⟨⟨Z250,Z3762,Z6752,Z250⟩,⟨(R u120 (R u96 Z1217 96) 120),Z4417,Z7395,(R u120 (R u96 Z1217 96) 120)⟩,⟨Z2022,(R Z5058 u86 86),Z2022,Z2022⟩,⟨(R u53 Z2818 53),Z5729,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z515,(R (R Z3980 u78 78) u86 86),Z6891,Z515⟩,⟨Z1394,Z4701,Z7627,Z1394⟩,⟨Z2239,(R Z5191 u86 86),Z2239,Z2239⟩,⟨(R u121 Z3028 121),Z6020,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z672,(R Z4121 u86 86),Z7050,Z672⟩,⟨(R u95 (R Z1605 u79 79) 95),(R Z4801 u78 78),(R u95 (R Z1605 u79 79) 95),(R u95 (R Z1605 u79 79) 95)⟩,⟨Z2413,Z5354,Z2413,Z2413⟩,⟨Z3355,Z6284,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3587,Z6610,(R u4 Z144 4)⟩,⟨(R u68 Z1015 68),Z4290,Z7241,(R u68 Z1015 68)⟩,⟨Z1924,(R Z4955 u79 79),Z1924,Z1924⟩,⟨Z2701,Z5553,Z2701,Z2701⟩⟩,⟨⟨(R Z328 u79 79),Z3797,Z6775,(R Z328 u79 79)⟩,⟨Z1282,Z4506,Z7431,Z1282⟩,⟨(R u121 Z2123 121),(R Z5083 u86 86),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u120 (R u104 Z2895 104) 120),Z5802,(R u120 (R u104 Z2895 104) 120),(R u120 (R u104 Z2895 104) 120)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4008 u78 78),Z6918,(R u4 Z561 4)⟩,⟨(R u96 Z1431 96),(R (R Z4736 u78 78) u79 79),Z7695,(R u96 Z1431 96)⟩,⟨Z2299,Z5226,Z2299,Z2299⟩,⟨Z3086,Z6074,Z3086,Z3086⟩⟩,⟨⟨(R Z729 u31 31),(R Z4147 u86 86),Z7072,(R Z729 u31 31)⟩,⟨(R u65 Z1692 65),(R Z4825 u78 78),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2451 u79 79) u112 112),Z5395,(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,⟨Z3417,Z6338,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3645,Z6694,(R u68 Z162 68)⟩,⟨Z1093,Z4346,Z7293,Z1093⟩,⟨(R u104 Z1961 104),(R Z4991 u79 79),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u53 Z2735 53),Z5580,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3866,Z6798,(R u68 Z371 68)⟩,⟨Z1322,Z4590,Z7466,Z1322⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z5109 u86 86),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u57 Z2928 57),Z5855,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z602,(R Z4042 u78 78),Z6942,Z602⟩,⟨(R u95 Z1476 95),(R (R Z4757 u78 78) u86 86),Z7849,(R u95 Z1476 95)⟩,⟨Z2344,Z5277,Z2344,Z2344⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6162,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4181 u86 86),Z7118,(R u65 Z851 65)⟩,⟨Z1765,(R Z4874 u78 78),Z1765,Z1765⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5426,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3464,Z6402,Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3472,Z6410,(R u1 Z5 1)⟩,⟨Z879,(R Z4187 u86 86),Z7132,Z879⟩,⟨Z1789,(R Z4881 u78 78),Z1789,Z1789⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5445,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u68 Z167 68),Z3672,Z6716,(R u68 Z167 68)⟩,⟨Z1132,Z4358,Z7299,Z1132⟩,⟨(R u104 Z1966 104),(R Z5000 u79 79),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u117 Z2740 117),Z5658,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z3876,Z6814,(R u104 (R u68 Z379 68) 104)⟩,⟨(R Z1337 u122 122),Z4613,Z7480,(R Z1337 u122 122)⟩,⟨Z2196,(R Z5127 u86 86),Z2196,Z2196⟩,⟨(R u121 Z2938 121),Z5867,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z644,(R Z4048 u78 78),Z6949,Z644⟩,⟨Z1498,(R (R Z4765 u78 78) u86 86),Z1498,Z1498⟩,⟨(R u48 Z2350 48),Z5290,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3204,Z6189,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3531,Z6480,(R u65 Z26 65)⟩,⟨Z941,Z4233,Z7184,Z941⟩,⟨(R u4 Z1833 4),(R (R Z4912 u79 79) u86 86),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2634,Z5485,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z212 65),Z3729,Z6738,(R u65 Z212 65)⟩,⟨(R u95 Z1172 95),Z4392,Z7355,(R u95 Z1172 95)⟩,⟨(R u104 Z2008 104),(R Z5035 u79 79),(R u104 Z2008 104),(R u104 Z2008 104)⟩,⟨(R u53 Z2761 53),Z5699,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z461,Z3910,Z6866,Z461⟩,⟨Z1375,Z4676,Z7528,Z1375⟩,⟨Z2225,(R Z5166 u86 86),Z2225,Z2225⟩,⟨(R u57 Z3001 57),Z5986,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z661,(R Z4098 u79 79),Z7027,Z661⟩,⟨(R u96 Z1539 96),(R Z4785 u78 78),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u48 Z2402 48),Z5325,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3319,Z6246,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3568,Z6544,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z987 4),Z4265,Z7211,(R u4 Z987 4)⟩,⟨(R u53 Z1885 53),(R Z4936 u79 79),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2669,Z5527,Z2669,Z2669⟩⟩,⟨⟨(R Z277 u86 86),Z3780,Z6760,(R Z277 u86 86)⟩,⟨(R u57 Z1242 57),Z4481,Z7404,(R u57 Z1242 57)⟩,⟨(R u120 (R u104 Z2066 104) 120),(R Z5067 u86 86),(R u120 (R u104 Z2066 104) 120),(R u120 (R u104 Z2066 104) 120)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z5741,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R Z541 u79 79),(R Z3988 u78 78),Z6904,(R Z541 u79 79)⟩,⟨(R Z1417 u32 32),Z4708,Z7648,(R Z1417 u32 32)⟩,⟨(R u48 Z2248 48),Z5206,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u121 Z3039 121),Z6042,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z706,(R Z4127 u86 86),Z7057,Z706⟩,⟨(R u96 (R u95 Z1638 95) 96),(R Z4808 u78 78),(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨Z2418,Z5362,Z2418,Z2418⟩,⟨Z3375,Z6302,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3595,Z6634,(R u4 Z151 4)⟩,⟨(R u53 Z1038 53),Z4306,Z7250,(R u53 Z1038 53)⟩,⟨(R Z1945 u40 40),(R Z4964 u79 79),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2707,Z5560,Z2707,Z2707⟩⟩,⟨⟨Z334,Z3806,Z6781,Z334⟩,⟨Z1305,Z4520,Z7441,Z1305⟩,⟨(R u106 Z2164 106),(R Z5091 u86 86),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R (R u120 Z2907 120) u128 128),Z5816,(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4020 u78 78),Z6924,(R u68 Z577 68)⟩,⟨(R u96 Z1438 96),(R (R Z4743 u78 78) u79 79),Z7746,(R u96 Z1438 96)⟩,⟨Z2320,Z5233,Z2320,Z2320⟩,⟨(R (R Z3101 u122 122) u128 128),Z6094,(R (R Z3101 u122 122) u128 128),(R (R Z3101 u122 122) u128 128)⟩⟩,⟨⟨Z760,(R Z4159 u86 86),Z7080,Z760⟩,⟨Z1724,(R Z4846 u78 78),Z1724,Z1724⟩,⟨(R u48 Z2458 48),Z5409,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3425,Z6358,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3491,Z6430,(R u1 Z13 1)⟩,⟨Z888,Z4196,Z7148,Z888⟩,⟨Z1799,(R Z4892 u78 78),Z1799,Z1799⟩,⟨Z2582,Z5453,Z2582,Z2582⟩⟩,⟨⟨(R u68 Z171 68),Z3679,Z6720,(R u68 Z171 68)⟩,⟨(R Z1151 u31 31),Z4364,Z7304,(R Z1151 u31 31)⟩,⟨Z1970,(R Z5006 u79 79),Z1970,Z1970⟩,⟨(R u117 Z2744 117),Z5675,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3880,Z6825,(R u1 Z398 1)⟩,⟨Z1341,Z4626,Z7490,Z1341⟩,⟨Z2210,(R Z5133 u86 86),Z2210,Z2210⟩,⟨(R u121 Z2942 121),Z5954,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z4056 u79 79),Z6972,(R (R Z648 u78 78) u79 79)⟩,⟨Z1507,(R Z4769 u78 78),Z1507,Z1507⟩,⟨Z2357,Z5305,Z2357,Z2357⟩,⟨Z3211,Z6196,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3539,Z6493,(R u65 Z30 65)⟩,⟨Z966,Z4244,Z7189,Z966⟩,⟨(R u104 (R u68 Z1851 68) 104),(R (R Z4919 u79 79) u86 86),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨Z2645,Z5497,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z219 65),Z3735,Z6744,(R u65 Z219 65)⟩,⟨Z1182,Z4402,Z7373,Z1182⟩,⟨(R u104 Z2012 104),(R Z5046 u79 79),(R u104 Z2012 104),(R u104 Z2012 104)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z5707,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u106 Z476 106),Z3966,Z6878,(R u106 Z476 106)⟩,⟨(R u95 Z1379 95),Z4686,Z7576,(R u95 Z1379 95)⟩,⟨Z2232,(R Z5178 u86 86),Z2232,Z2232⟩,⟨(R u57 Z3011 57),Z5992,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z665,(R Z4112 u79 79),Z7037,Z665⟩,⟨(R u96 (R u95 Z1583 95) 96),(R Z4791 u78 78),(R u96 (R u95 Z1583 95) 96),(R u96 (R u95 Z1583 95) 96)⟩,⟨(R u48 Z2406 48),Z5331,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3335,Z6256,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3578,Z6553,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1002 68),Z4272,Z7223,(R u68 Z1002 68)⟩,⟨(R u117 Z1907 117),(R Z4944 u79 79),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2691 u56 56),Z5533,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨Z289,Z3786,Z6765,Z289⟩,⟨(R u121 Z1270 121),Z4492,Z7413,(R u121 Z1270 121)⟩,⟨Z2083,(R Z5072 u86 86),Z2083,Z2083⟩,⟨(R u117 Z2843 117),Z5750,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z546,(R Z3993 u78 78),Z6909,Z546⟩,⟨Z1422,Z4728,Z7671,Z1422⟩,⟨(R u106 Z2271 106),Z5211,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3052,Z6052,Z3052,Z3052⟩⟩,⟨⟨Z712,(R Z4133 u86 86),Z7064,Z712⟩,⟨(R u96 Z1646 96),(R Z4814 u78 78),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2438,Z5371,Z2438,Z2438⟩,⟨Z3384,Z6312,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3620,Z6646,(R u4 Z155 4)⟩,⟨(R u117 Z1067 117),Z4311,Z7255,(R u117 Z1067 117)⟩,⟨(R Z1950 u40 40),(R Z4970 u79 79),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u53 Z2722 53),Z5565,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3830,Z6788,(R u4 Z345 4)⟩,⟨Z1313,Z4536,Z7448,Z1313⟩,⟨(R u106 Z2171 106),(R Z5099 u86 86),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z2918 57),Z5827,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4028 u78 78),Z6933,(R u68 Z586 68)⟩,⟨(R Z1469 u31 31),(R (R Z4749 u78 78) u79 79),Z7761,(R Z1469 u31 31)⟩,⟨Z2325,Z5250,Z2325,Z2325⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6118,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),(R Z4167 u86 86),Z7091,(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨(R Z1738 u42 42),(R Z4854 u78 78),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u64 (R u48 Z2466 48) 64),Z5416,(R u64 (R u48 Z2466 48) 64),(R u64 (R u48 Z2466 48) 64)⟩,⟨Z3441,Z6370,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3498,Z6442,(R u1 Z17 1)⟩,⟨Z914,Z4206,Z7173,Z914⟩,⟨Z1814,(R Z4897 u78 78),Z1814,Z1814⟩,⟨Z2602,Z5463,Z2602,Z2602⟩⟩,⟨⟨Z175,Z3686,Z6728,Z175⟩,⟨Z1156,Z4374,Z7322,Z1156⟩,⟨Z1995,(R Z5021 u79 79),Z1995,Z1995⟩,⟨(R u117 Z2749 117),Z5681,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3884,Z6835,(R u65 Z422 65)⟩,⟨(R Z1364 u31 31),Z4638,Z7501,(R Z1364 u31 31)⟩,⟨Z2216,(R Z5139 u86 86),Z2216,Z2216⟩,⟨(R u57 Z2947 57),Z5964,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z653,(R Z4066 u79 79),Z6989,Z653⟩,⟨Z1517,(R Z4775 u78 78),Z1517,Z1517⟩,⟨(R u48 Z2364 48),Z5312,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u95 Z3257 95),Z6218,(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3545,Z6518,(R u65 Z34 65)⟩,⟨Z970,Z4248,Z7194,Z970⟩,⟨(R u68 Z1859 68),(R Z4925 u79 79),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2659,Z5502,Z2659,Z2659⟩⟩,⟨⟨Z242,Z3741,Z6749,Z242⟩,⟨(R (R Z1206 u32 32) u56 56),Z4413,Z7390,(R (R Z1206 u32 32) u56 56)⟩,⟨Z2018,(R Z5055 u79 79),Z2018,Z2018⟩,⟨(R u117 Z2787 117),Z5723,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z499,(R (R Z3977 u78 78) u86 86),Z6886,Z499⟩,⟨(R u95 Z1386 95),Z4692,Z7593,(R u95 Z1386 95)⟩,⟨Z2236,(R Z5185 u86 86),Z2236,Z2236⟩,⟨(R u57 Z3015 57),Z6014,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z669,(R Z4116 u79 79),Z7045,Z669⟩,⟨(R u95 Z1592 95),(R Z4797 u78 78),(R u95 Z1592 95),(R u95 Z1592 95)⟩,⟨(R u48 Z2410 48),Z5338,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3351,Z6278,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3583,Z6561,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1010 68),Z4282,Z7234,(R u68 Z1010 68)⟩,⟨(R u117 Z1914 117),(R Z4951 u79 79),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 Z2697 120),Z5540,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨Z303,Z3792,Z6769,Z303⟩,⟨(R u121 Z1277 121),Z4502,Z7424,(R u121 Z1277 121)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5077 u86 86),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u117 Z2848 117),Z5793,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4002 u78 78),Z6914,(R u4 Z555 4)⟩,⟨(R u96 Z1427 96),(R (R (R Z4733 u78 78) u79 79) u86 86),Z7692,(R u96 Z1427 96)⟩,⟨(R u106 Z2284 106),Z5220,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u64 Z3070 64),Z6062,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z720,(R Z4142 u86 86),Z7069,Z720⟩,⟨(R u1 Z1663 1),(R Z4821 u78 78),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2448 u112 112),Z5391,(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3412,Z6332,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3641,Z6680,(R u68 Z159 68)⟩,⟨Z1088,Z4322,Z7284,Z1088⟩,⟨Z1955,(R Z4976 u79 79),Z1955,Z1955⟩,⟨(R u53 Z2729 53),Z5576,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3840,Z6793,(R u68 Z365 68)⟩,⟨Z1317,Z4548,Z7461,Z1317⟩,⟨(R u106 Z2180 106),(R Z5104 u86 86),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z2925 57),Z5836,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4038 u78 78),Z6938,(R u68 Z592 68)⟩,⟨(R Z1473 u31 31),(R (R Z4753 u78 78) u86 86),Z7843,(R Z1473 u31 31)⟩,⟨Z2334,Z5259,Z2334,Z2334⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6138,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4172 u86 86),Z7108,(R u65 Z843 65)⟩,⟨(R u106 Z1752 106),(R Z4870 u78 78),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u48 (R Z2476 u40 40) 48),Z5422,(R u48 (R Z2476 u40 40) 48),(R u48 (R Z2476 u40 40) 48)⟩,⟨Z3456,Z6386,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,Z6456,(R u65 Z22 65)⟩,⟨Z922,Z4222,Z7177,Z922⟩,⟨Z1818,(R (R Z4904 u79 79) u86 86),Z1818,Z1818⟩,⟨Z2609,Z5478,Z2609,Z2609⟩⟩,⟨⟨(R u65 Z202 65),Z3721,Z6734,(R u65 Z202 65)⟩,⟨(R u95 Z1163 95),Z4386,Z7340,(R u95 Z1163 95)⟩,⟨Z2003,(R Z5030 u79 79),Z2003,Z2003⟩,⟨Z2753,Z5686,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z430 65),Z3890,Z6844,(R u65 Z430 65)⟩,⟨Z1370,Z4646,Z7512,Z1370⟩,⟨Z2221,(R Z5146 u86 86),Z2221,Z2221⟩,⟨(R u57 Z2953 57),Z5974,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z657,(R Z4080 u79 79),Z7009,Z657⟩,⟨(R Z1521 u32 32),(R Z4781 u78 78),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2382,Z5319,Z2382,Z2382⟩,⟨(R u64 (R u48 Z3270 48) 64),Z6234,(R u64 (R u48 Z3270 48) 64),(R u64 (R u48 Z3270 48) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3550,Z6537,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z980 4),Z4256,Z7199,(R u4 Z980 4)⟩,⟨(R u68 Z1864 68),(R Z4931 u79 79),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2663,Z5521,Z2663,Z2663⟩⟩,⟨⟨Z251,Z3763,Z6753,Z251⟩,⟨(R u120 (R u96 Z1226 96) 120),Z4418,Z7398,(R u120 (R u96 Z1226 96) 120)⟩,⟨Z2023,(R Z5059 u86 86),Z2023,Z2023⟩,⟨(R u53 Z2819 53),Z5730,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z517,(R Z3982 u78 78),Z6897,Z517⟩,⟨Z1396,Z4702,Z7633,Z1396⟩,⟨Z2240,(R Z5192 u86 86),Z2240,Z2240⟩,⟨(R u121 Z3029 121),Z6022,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨Z675,(R Z4122 u86 86),Z7051,Z675⟩,⟨(R u96 (R u95 Z1633 95) 96),(R Z4802 u78 78),(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨Z2414,Z5355,Z2414,Z2414⟩,⟨Z3357,Z6294,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3589,Z6614,(R u4 Z145 4)⟩,⟨(R u68 Z1016 68),Z4293,Z7243,(R u68 Z1016 68)⟩,⟨Z1929,(R Z4957 u79 79),Z1929,Z1929⟩,⟨(R u120 Z2703 120),Z5554,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R Z329 u79 79),Z3799,Z6776,(R Z329 u79 79)⟩,⟨Z1288,Z4508,Z7432,Z1288⟩,⟨(R u121 Z2125 121),(R Z5085 u86 86),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u120 (R u104 Z2897 104) 120),Z5806,(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4014 u78 78),Z6919,(R u4 Z563 4)⟩,⟨(R u96 Z1432 96),(R (R Z4737 u78 78) u79 79),Z7713,(R u96 Z1432 96)⟩,⟨Z2306,Z5227,Z2306,Z2306⟩,⟨Z3087,Z6082,Z3087,Z3087⟩⟩,⟨⟨(R Z730 u31 31),(R Z4154 u86 86),Z7075,(R Z730 u31 31)⟩,⟨(R u65 Z1698 65),(R Z4840 u78 78),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2452 u79 79) u112 112),Z5396,(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,⟨Z3418,Z6340,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3647,Z6702,(R u68 Z163 68)⟩,⟨Z1098,Z4348,Z7294,Z1098⟩,⟨(R u104 Z1962 104),(R Z4993 u79 79),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u53 Z2736 53),Z5584,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3868,Z6803,(R u68 Z372 68)⟩,⟨Z1326,Z4598,Z7469,Z1326⟩,⟨(R (R u106 Z2187 106) u122 122),(R Z5110 u86 86),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R u57 Z2929 57),Z5856,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z603,(R Z4043 u78 78),Z6943,Z603⟩,⟨Z1479,(R (R Z4759 u78 78) u86 86),Z1479,Z1479⟩,⟨Z2345,Z5282,Z2345,Z2345⟩,⟨Z3158,Z6170,Z3158,Z3158⟩⟩,⟨⟨(R u65 Z854 65),(R Z4182 u86 86),Z7123,(R u65 Z854 65)⟩,⟨Z1770,(R Z4875 u78 78),Z1770,Z1770⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5428,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3465,Z6404,Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3473,Z6412,(R u1 Z7 1)⟩,⟨Z882,(R Z4188 u86 86),Z7133,Z882⟩,⟨Z1790,(R Z4882 u78 78),Z1790,Z1790⟩,⟨Z2560,Z5446,Z2560,Z2560⟩⟩,⟨⟨(R u68 Z168 68),Z3674,Z6717,(R u68 Z168 68)⟩,⟨Z1135,Z4360,Z7300,Z1135⟩,⟨Z1967,(R Z5001 u79 79),Z1967,Z1967⟩,⟨(R u117 Z2741 117),Z5660,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z387,Z3877,Z6818,Z387⟩,⟨(R Z1338 u122 122),Z4614,Z7481,(R Z1338 u122 122)⟩,⟨Z2198,(R Z5129 u86 86),Z2198,Z2198⟩,⟨(R u121 Z2939 121),Z5868,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z645,(R (R Z4049 u79 79) u86 86),Z6960,Z645⟩,⟨Z1500,(R (R Z4766 u78 78) u86 86),Z1500,Z1500⟩,⟨(R u48 Z2351 48),Z5301,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R (R Z3205 u122 122) u128 128),Z6190,(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3533,Z6482,(R u65 Z27 65)⟩,⟨Z950,Z4234,Z7185,Z950⟩,⟨(R u4 Z1834 4),(R (R Z4913 u79 79) u86 86),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2635,Z5486,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z213 65),Z3730,Z6740,(R u65 Z213 65)⟩,⟨Z1174,Z4397,Z7357,Z1174⟩,⟨(R u104 Z2009 104),(R Z5042 u79 79),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u53 Z2762 53),Z5700,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z462 u42 42),Z3915,Z6874,(R Z462 u42 42)⟩,⟨Z1376,Z4682,Z7542,Z1376⟩,⟨Z2226,(R Z5167 u86 86),Z2226,Z2226⟩,⟨(R u57 Z3002 57),Z5988,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z662,(R Z4100 u79 79),Z7028,Z662⟩,⟨(R (R Z1551 u78 78) u86 86),(R Z4787 u78 78),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨(R u48 Z2403 48),Z5326,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3323,Z6250,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3574,Z6549,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z989 4),Z4266,Z7212,(R u4 Z989 4)⟩,⟨(R u117 Z1900 117),(R Z4938 u79 79),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2675,Z5529,Z2675,Z2675⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z3782,Z6761,(R (R Z279 u78 78) u86 86)⟩,⟨(R u57 Z1248 57),Z4482,Z7406,(R u57 Z1248 57)⟩,⟨(R u120 (R u104 Z2068 104) 120),(R Z5068 u86 86),(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u120 (R u117 Z2834 117) 120),Z5742,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z543,(R Z3989 u78 78),Z6905,Z543⟩,⟨(R Z1419 u32 32),Z4722,Z7649,(R Z1419 u32 32)⟩,⟨(R u48 Z2259 48),Z5207,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u121 Z3040 121),Z6044,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z707,(R Z4128 u86 86),Z7058,Z707⟩,⟨(R u96 (R u95 Z1640 95) 96),(R Z4810 u78 78),(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨Z2419,Z5364,Z2419,Z2419⟩,⟨Z3376,Z6306,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3596,Z6638,(R u4 Z152 4)⟩,⟨(R u117 Z1062 117),Z4308,Z7252,(R u117 Z1062 117)⟩,⟨(R Z1946 u40 40),(R Z4965 u79 79),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u120 Z2709 120),Z5561,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u4 Z335 4),Z3808,Z6782,(R u4 Z335 4)⟩,⟨Z1309,Z4524,Z7442,Z1309⟩,⟨(R u106 Z2166 106),(R Z5093 u86 86),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2914 57),Z5823,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4025 u78 78),Z6925,(R u68 Z580 68)⟩,⟨(R u96 Z1439 96),(R (R Z4745 u78 78) u79 79),Z7749,(R u96 Z1439 96)⟩,⟨Z2321,Z5234,Z2321,Z2321⟩,⟨(R Z3102 u122 122),Z6106,(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨(R u48 Z762 48),(R Z4160 u86 86),Z7082,(R u48 Z762 48)⟩,⟨(R Z1734 u42 42),(R Z4847 u78 78),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u64 (R u48 Z2460 48) 64),Z5410,(R u64 (R u48 Z2460 48) 64),(R u64 (R u48 Z2460 48) 64)⟩,⟨Z3427,Z6361,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3493,Z6434,(R u1 Z14 1)⟩,⟨Z899,Z4197,Z7150,Z899⟩,⟨Z1803,(R Z4893 u78 78),Z1803,Z1803⟩,⟨Z2583,Z5459,Z2583,Z2583⟩⟩,⟨⟨(R u68 Z172 68),Z3682,Z6721,(R u68 Z172 68)⟩,⟨(R Z1153 u31 31),Z4366,Z7305,(R Z1153 u31 31)⟩,⟨Z1975,(R Z5009 u79 79),Z1975,Z1975⟩,⟨(R u117 Z2745 117),Z5677,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3881,Z6826,(R u65 Z415 65)⟩,⟨Z1344,Z4628,Z7491,Z1344⟩,⟨Z2212,(R Z5135 u86 86),Z2212,Z2212⟩,⟨(R u121 Z2943 121),Z5958,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4058 u79 79),Z6978,(R (R Z649 u78 78) u79 79)⟩,⟨Z1508,(R Z4770 u78 78),Z1508,Z1508⟩,⟨Z2358,Z5306,Z2358,Z2358⟩,⟨(R u64 Z3216 64),Z6202,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3540,Z6494,(R u65 Z31 65)⟩,⟨Z967,Z4245,Z7190,Z967⟩,⟨(R u68 Z1853 68),(R (R Z4920 u79 79) u86 86),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2647,Z5498,Z2647,Z2647⟩⟩,⟨⟨Z225,Z3737,Z6745,Z225⟩,⟨Z1185,Z4404,Z7379,Z1185⟩,⟨(R u104 Z2013 104),(R Z5048 u79 79),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z5717,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u106 Z482 106),Z3967,Z6879,(R u106 Z482 106)⟩,⟨Z1381,Z4688,Z7578,Z1381⟩,⟨Z2233,(R Z5181 u86 86),Z2233,Z2233⟩,⟨(R u57 Z3012 57),Z5998,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z666,(R Z4113 u79 79),Z7038,Z666⟩,⟨(R u96 (R u95 Z1584 95) 96),(R Z4793 u78 78),(R u96 (R u95 Z1584 95) 96),(R u96 (R u95 Z1584 95) 96)⟩,⟨(R u48 Z2407 48),Z5332,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3337,Z6262,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3579,Z6554,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1004 68),Z4278,Z7224,(R u68 Z1004 68)⟩,⟨(R u117 Z1909 117),(R Z4946 u79 79),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2692 u56 56),Z5536,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨Z291,Z3787,Z6766,Z291⟩,⟨(R u121 Z1271 121),Z4493,Z7419,(R u121 Z1271 121)⟩,⟨(R u57 Z2095 57),(R Z5073 u86 86),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2844 117),Z5751,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z548 4),(R Z3994 u78 78),Z6910,(R u4 Z548 4)⟩,⟨Z1424,Z4729,Z7682,Z1424⟩,⟨(R u106 Z2272 106),Z5214,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u64 Z3063 64),Z6054,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z714,(R Z4134 u86 86),Z7065,Z714⟩,⟨(R u96 Z1649 96),(R Z4815 u78 78),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2439,Z5387,Z2439,Z2439⟩,⟨Z3385,Z6318,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3632,Z6674,(R u4 Z156 4)⟩,⟨(R u117 Z1069 117),Z4312,Z7274,(R u117 Z1069 117)⟩,⟨(R u104 Z1951 104),(R Z4971 u79 79),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u53 Z2724 53),Z5572,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3833,Z6789,(R u4 Z346 4)⟩,⟨Z1314,Z4544,Z7449,Z1314⟩,⟨(R u106 Z2173 106),(R Z5100 u86 86),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z2920 57),Z5829,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4029 u78 78),Z6934,(R u68 Z587 68)⟩,⟨(R Z1470 u31 31),(R (R Z4750 u78 78) u79 79),Z7763,(R Z1470 u31 31)⟩,⟨Z2326,Z5252,Z2326,Z2326⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6126,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z811,(R Z4169 u86 86),Z7097,Z811⟩,⟨(R u106 Z1743 106),(R Z4857 u78 78),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u48 Z2467 48),Z5417,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3451,Z6374,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3500,Z6450,(R u1 Z18 1)⟩,⟨(R Z915 u86 86),Z4212,Z7174,(R Z915 u86 86)⟩,⟨Z1815,(R Z4901 u78 78),Z1815,Z1815⟩,⟨Z2605,Z5473,Z2605,Z2605⟩⟩,⟨⟨(R u1 Z176 1),Z3688,Z6731,(R u1 Z176 1)⟩,⟨Z1158,Z4376,Z7328,Z1158⟩,⟨(R Z1998 u40 40),(R Z5023 u79 79),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u117 Z2750 117),Z5682,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3885,Z6836,(R u65 Z424 65)⟩,⟨(R Z1366 u31 31),Z4640,Z7502,(R Z1366 u31 31)⟩,⟨Z2217,(R Z5140 u86 86),Z2217,Z2217⟩,⟨(R u57 Z2948 57),Z5965,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z654,(R Z4068 u79 79),Z6997,Z654⟩,⟨Z1518,(R Z4776 u78 78),Z1518,Z1518⟩,⟨Z2368,Z5313,Z2368,Z2368⟩,⟨(R Z3258 u128 128),Z6222,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3546,Z6522,Z35⟩,⟨(R u4 Z973 4),Z4250,Z7195,(R u4 Z973 4)⟩,⟨(R u68 Z1860 68),(R Z4926 u79 79),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2660,Z5506,Z2660,Z2660⟩⟩,⟨⟨Z248,Z3756,Z6750,Z248⟩,⟨(R (R Z1207 u32 32) u56 56),Z4414,Z7392,(R (R Z1207 u32 32) u56 56)⟩,⟨Z2020,(R Z5056 u79 79),Z2020,Z2020⟩,⟨Z2806,Z5724,Z2806,Z2806⟩⟩,⟨⟨Z512,(R (R Z3978 u78 78) u86 86),Z6888,Z512⟩,⟨Z1387,Z4697,Z7594,Z1387⟩,⟨Z2237,(R Z5186 u86 86),Z2237,Z2237⟩,⟨(R u121 Z3026 121),Z6016,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z670,(R Z4118 u79 79),Z7046,Z670⟩,⟨(R u95 Z1594 95),(R Z4798 u78 78),(R u95 Z1594 95),(R u95 Z1594 95)⟩,⟨(R u48 Z2411 48),Z5339,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3352,Z6280,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3585,Z6562,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1012 68),Z4284,Z7235,(R u68 Z1012 68)⟩,⟨(R u117 Z1917 117),(R Z4952 u79 79),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u120 Z2698 120),Z5541,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨Z304,Z3793,Z6772,Z304⟩,⟨(R u121 Z1279 121),Z4504,Z7427,(R u121 Z1279 121)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5079 u86 86),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u120 (R u104 Z2891 104) 120),Z5794,(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4004 u78 78),Z6915,(R u4 Z557 4)⟩,⟨Z1429,(R (R Z4734 u78 78) u79 79),Z7693,Z1429⟩,⟨(R Z2293 u112 112),Z5223,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R u64 Z3071 64),Z6064,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z723,(R Z4144 u86 86),Z7070,Z723⟩,⟨(R u1 Z1668 1),(R Z4823 u78 78),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2449 u79 79) u112 112),Z5392,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,⟨Z3413,Z6334,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3642,Z6682,(R u68 Z160 68)⟩,⟨Z1090,Z4334,Z7287,Z1090⟩,⟨Z1957,(R Z4977 u79 79),Z1957,Z1957⟩,⟨(R u53 Z2731 53),Z5578,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3854,Z6795,(R u68 Z366 68)⟩,⟨Z1319,Z4550,Z7463,Z1319⟩,⟨(R (R u106 Z2183 106) u122 122),(R Z5106 u86 86),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u57 Z2926 57),Z5837,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z595,(R Z4040 u78 78),Z6939,Z595⟩,⟨(R u95 Z1474 95),(R (R Z4754 u78 78) u86 86),Z7844,(R u95 Z1474 95)⟩,⟨Z2336,Z5262,Z2336,Z2336⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6154,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4178 u86 86),Z7114,(R u65 Z845 65)⟩,⟨(R u106 Z1755 106),(R Z4871 u78 78),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5423,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3458,Z6390,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3506,Z6462,(R u65 Z23 65)⟩,⟨Z935,Z4224,Z7178,Z935⟩,⟨(R u4 Z1822 4),(R (R Z4905 u79 79) u86 86),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2611 u122 122),Z5479,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u65 Z206 65),Z3722,Z6735,(R u65 Z206 65)⟩,⟨Z1165,Z4388,Z7343,Z1165⟩,⟨(R u104 Z2004 104),(R Z5031 u79 79),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u53 Z2758 53),Z5693,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3891,Z6845,(R u65 Z431 65)⟩,⟨(R u95 Z1372 95),Z4648,Z7518,(R u95 Z1372 95)⟩,⟨Z2222,(R Z5157 u86 86),Z2222,Z2222⟩,⟨(R u57 Z2955 57),Z5978,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z658,(R Z4088 u79 79),Z7014,Z658⟩,⟨(R u96 Z1527 96),(R Z4782 u78 78),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u106 Z2391 106),Z5321,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u64 (R u48 Z3276 48) 64),Z6236,(R u64 (R u48 Z3276 48) 64),(R u64 (R u48 Z3276 48) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3551,Z6538,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z982 4),Z4257,Z7200,(R u4 Z982 4)⟩,⟨Z1871,(R Z4932 u79 79),Z1871,Z1871⟩,⟨Z2665,Z5523,Z2665,Z2665⟩⟩,⟨⟨Z253,Z3775,Z6754,Z253⟩,⟨(R u120 (R u96 Z1228 96) 120),Z4420,Z7399,(R u120 (R u96 Z1228 96) 120)⟩,⟨Z2029,(R Z5062 u86 86),Z2029,Z2029⟩,⟨(R u53 Z2820 53),Z5731,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z518,(R Z3984 u78 78),Z6898,Z518⟩,⟨Z1397,Z4704,Z7639,Z1397⟩,⟨Z2241,Z5194,Z2241,Z2241⟩,⟨(R u121 Z3036 121),Z6034,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z676,(R Z4124 u86 86),Z7053,Z676⟩,⟨(R u96 (R u95 Z1634 95) 96),(R Z4804 u78 78),(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨Z2415,Z5357,Z2415,Z2415⟩,⟨Z3359,Z6296,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3591,Z6618,(R u4 Z147 4)⟩,⟨Z1023,Z4294,Z7244,Z1023⟩,⟨Z1931,(R Z4958 u79 79),Z1931,Z1931⟩,⟨(R u120 Z2704 120),Z5556,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨Z330,Z3800,Z6777,Z330⟩,⟨Z1299,Z4509,Z7434,Z1299⟩,⟨(R u121 Z2126 121),(R Z5086 u86 86),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u120 Z2898 120),Z5809,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4016 u78 78),Z6920,(R u4 Z564 4)⟩,⟨(R u96 Z1433 96),(R (R Z4739 u78 78) u79 79),Z7723,(R u96 Z1433 96)⟩,⟨Z2316,Z5229,Z2316,Z2316⟩,⟨Z3098,Z6086,Z3098,Z3098⟩⟩,⟨⟨(R Z731 u31 31),(R Z4156 u86 86),Z7077,(R Z731 u31 31)⟩,⟨(R u65 Z1700 65),(R Z4841 u78 78),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2453 u79 79),Z5405,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3420,Z6342,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3649,Z6713,(R u68 Z164 68)⟩,⟨Z1100,Z4349,Z7295,Z1100⟩,⟨(R u104 Z1963 104),(R Z4996 u79 79),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u117 Z2737 117),Z5585,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z3873,Z6806,(R u104 (R u68 Z373 68) 104)⟩,⟨Z1328,Z4600,Z7470,Z1328⟩,⟨(R (R u106 Z2188 106) u122 122),(R Z5112 u86 86),(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨(R u121 Z2935 121),Z5861,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z609,(R Z4044 u78 78),Z6944,Z609⟩,⟨(R u95 Z1484 95),(R (R Z4760 u78 78) u86 86),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨Z2346,Z5283,Z2346,Z2346⟩,⟨(R u64 Z3171 64),Z6174,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z859,(R Z4184 u86 86),Z7124,Z859⟩,⟨Z1782,(R Z4877 u78 78),Z1782,Z1782⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5429,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3467,Z6406,Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3488,Z6418,(R u1 Z9 1)⟩,⟨Z885,Z4190,Z7134,Z885⟩,⟨Z1791,(R Z4889 u78 78),Z1791,Z1791⟩,⟨Z2576,Z5448,Z2576,Z2576⟩⟩,⟨⟨(R u68 Z169 68),Z3675,Z6718,(R u68 Z169 68)⟩,⟨Z1139,Z4361,Z7302,Z1139⟩,⟨Z1968,(R Z5003 u79 79),Z1968,Z1968⟩,⟨(R u117 Z2742 117),Z5672,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3878,Z6819,(R u1 Z389 1)⟩,⟨(R Z1339 u122 122),Z4618,Z7483,(R Z1339 u122 122)⟩,⟨Z2204,(R Z5130 u86 86),Z2204,Z2204⟩,⟨(R u121 Z2940 121),Z5872,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4050 u79 79) u86 86),Z6961,(R (R Z646 u78 78) u79 79)⟩,⟨Z1505,(R (R Z4767 u78 78) u86 86),Z1505,Z1505⟩,⟨(R u48 Z2352 48),Z5302,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R (R Z3206 u122 122) u128 128),Z6193,(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3534,Z6484,(R u65 Z28 65)⟩,⟨Z961,Z4236,Z7186,Z961⟩,⟨(R u4 Z1838 4),(R (R Z4915 u79 79) u86 86),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2636,Z5494,Z2636,Z2636⟩⟩,⟨⟨(R u65 Z214 65),Z3732,Z6741,(R u65 Z214 65)⟩,⟨(R u95 Z1175 95),Z4398,Z7358,(R u95 Z1175 95)⟩,⟨(R u104 Z2010 104),(R Z5044 u79 79),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u53 Z2763 53),Z5705,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z464 u42 42),Z3926,Z6875,(R Z464 u42 42)⟩,⟨Z1377,Z4684,Z7561,Z1377⟩,⟨Z2228,(R Z5169 u86 86),Z2228,Z2228⟩,⟨(R u57 Z3003 57),Z5989,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z663,(R Z4101 u79 79),Z7031,Z663⟩,⟨(R u96 (R u95 Z1580 95) 96),(R Z4788 u78 78),(R u96 (R u95 Z1580 95) 96),(R u96 (R u95 Z1580 95) 96)⟩,⟨(R u48 Z2404 48),Z5328,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3327,Z6253,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z88,Z3575,Z6550,Z88⟩,⟨(R u4 Z990 4),Z4268,Z7217,(R u4 Z990 4)⟩,⟨(R u117 Z1903 117),(R Z4940 u79 79),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2689 u56 56),Z5530,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z3783,Z6762,(R (R Z280 u78 78) u86 86)⟩,⟨(R u121 Z1265 121),Z4483,Z7408,(R u121 Z1265 121)⟩,⟨(R u120 (R u104 Z2072 104) 120),(R Z5070 u86 86),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u120 (R u117 Z2835 117) 120),Z5744,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R Z544 u79 79),(R Z3990 u78 78),Z6906,(R Z544 u79 79)⟩,⟨(R Z1420 u32 32),Z4724,Z7660,(R Z1420 u32 32)⟩,⟨(R Z2266 u42 42),Z5208,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z3041 121),Z6046,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z709,(R Z4130 u86 86),Z7061,Z709⟩,⟨(R u96 Z1643 96),(R Z4811 u78 78),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2420,Z5365,Z2420,Z2420⟩,⟨Z3378,Z6309,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3603,Z6642,(R u4 Z153 4)⟩,⟨(R u117 Z1064 117),Z4309,Z7253,(R u117 Z1064 117)⟩,⟨(R Z1948 u40 40),(R Z4967 u79 79),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u120 Z2710 120),Z5563,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R u4 Z339 4),Z3809,Z6783,(R u4 Z339 4)⟩,⟨Z1310,Z4530,Z7445,Z1310⟩,⟨(R u106 Z2167 106),(R Z5094 u86 86),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z2916 57),Z5825,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4026 u78 78),Z6928,(R u68 Z581 68)⟩,⟨Z1444,(R (R Z4746 u78 78) u79 79),Z7751,Z1444⟩,⟨Z2322,Z5247,Z2322,Z2322⟩,⟨(R (R Z3104 u122 122) u128 128),Z6110,(R (R Z3104 u122 122) u128 128),(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨(R u48 Z771 48),(R Z4165 u86 86),Z7083,(R u48 Z771 48)⟩,⟨Z1735,(R Z4848 u78 78),Z1735,Z1735⟩,⟨(R u48 Z2461 48),Z5411,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3428,Z6362,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3495,Z6438,(R u1 Z15 1)⟩,⟨(R Z911 u86 86),Z4198,Z7164,(R Z911 u86 86)⟩,⟨Z1808,(R Z4895 u78 78),Z1808,Z1808⟩,⟨Z2585,Z5461,Z2585,Z2585⟩⟩,⟨⟨(R u68 Z173 68),Z3683,Z6726,(R u68 Z173 68)⟩,⟨(R Z1154 u31 31),Z4368,Z7310,(R Z1154 u31 31)⟩,⟨Z1977,(R Z5010 u79 79),Z1977,Z1977⟩,⟨(R u117 Z2747 117),Z5678,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3882,Z6829,(R u65 Z418 65)⟩,⟨Z1349,Z4629,Z7494,Z1349⟩,⟨Z2214,(R Z5136 u86 86),Z2214,Z2214⟩,⟨(R u121 Z2944 121),Z5960,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4060 u79 79),Z6979,(R Z650 u78 78)⟩,⟨Z1509,(R Z4772 u78 78),Z1509,Z1509⟩,⟨(R u48 Z2362 48),Z5310,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R Z3237 u31 31),Z6206,(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3542,Z6502,(R u65 Z32 65)⟩,⟨Z968,Z4246,Z7191,Z968⟩,⟨(R u68 Z1854 68),(R Z4922 u79 79),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2648,Z5500,Z2648,Z2648⟩⟩,⟨⟨Z228,Z3738,Z6746,Z228⟩,⟨(R Z1203 u32 32),Z4410,Z7388,(R Z1203 u32 32)⟩,⟨Z2014,(R Z5049 u79 79),Z2014,Z2014⟩,⟨(R u117 Z2784 117),Z5719,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z3974 u78 78) u79 79),Z6884,(R Z487 u78 78)⟩,⟨(R u95 Z1384 95),Z4689,Z7586,(R u95 Z1384 95)⟩,⟨Z2234,(R Z5182 u86 86),Z2234,Z2234⟩,⟨(R u57 Z3013 57),Z6002,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z667,(R Z4114 u79 79),Z7042,Z667⟩,⟨(R u96 (R u95 Z1586 95) 96),(R Z4794 u78 78),(R u96 (R u95 Z1586 95) 96),(R u96 (R u95 Z1586 95) 96)⟩,⟨(R u48 Z2408 48),Z5334,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3339,Z6273,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3581,Z6556,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1006 68),Z4280,Z7225,(R u68 Z1006 68)⟩,⟨(R u117 Z1911 117),(R Z4949 u79 79),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u120 Z2693 120),Z5537,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨Z301,Z3789,Z6767,Z301⟩,⟨(R u121 Z1274 121),Z4494,Z7421,(R u121 Z1274 121)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5074 u86 86),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u117 Z2845 117),Z5752,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z551 4),(R Z3996 u78 78),Z6912,(R u4 Z551 4)⟩,⟨(R u96 Z1425 96),Z4730,Z7689,(R u96 Z1425 96)⟩,⟨Z2278,Z5217,Z2278,Z2278⟩,⟨(R u64 Z3065 64),Z6058,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z716,(R Z4136 u86 86),Z7066,Z716⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z4817 u78 78),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2441,Z5388,Z2441,Z2441⟩,⟨Z3386,Z6322,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3633,Z6676,(R u4 Z157 4)⟩,⟨(R Z1070 u86 86),Z4314,Z7275,(R Z1070 u86 86)⟩,⟨(R u104 Z1952 104),(R Z4973 u79 79),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u53 Z2725 53),Z5574,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3835,Z6790,(R u4 Z351 4)⟩,⟨Z1315,Z4545,Z7450,Z1315⟩,⟨(R u106 Z2175 106),(R Z5101 u86 86),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z2921 57),Z5830,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4030 u78 78),Z6935,(R u68 Z589 68)⟩,⟨(R Z1471 u31 31),(R (R Z4751 u78 78) u86 86),Z7812,(R Z1471 u31 31)⟩,⟨Z2328,Z5253,Z2328,Z2328⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6129,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4170 u86 86),Z7099,(R u1 Z814 1)⟩,⟨(R u106 Z1746 106),(R Z4858 u78 78),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u64 (R u48 Z2470 48) 64),Z5419,(R u64 (R u48 Z2470 48) 64),(R u64 (R u48 Z2470 48) 64)⟩,⟨Z3454,Z6382,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3501,Z6453,(R u65 Z20 65)⟩,⟨(R Z916 u86 86),Z4218,Z7175,(R Z916 u86 86)⟩,⟨Z1816,(R Z4902 u78 78),Z1816,Z1816⟩,⟨(R Z2607 u122 122),Z5475,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u1 Z180 1),Z3718,Z6732,(R u1 Z180 1)⟩,⟨(R u95 Z1160 95),Z4380,Z7333,(R u95 Z1160 95)⟩,⟨(R Z2001 u40 40),(R Z5027 u79 79),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u117 Z2751 117),Z5684,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3886,Z6841,(R u65 Z427 65)⟩,⟨(R Z1367 u31 31),Z4642,Z7508,(R Z1367 u31 31)⟩,⟨Z2219,(R Z5142 u86 86),Z2219,Z2219⟩,⟨(R u57 Z2950 57),Z5966,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z655,(R Z4073 u79 79),Z6998,Z655⟩,⟨Z1519,(R Z4778 u78 78),Z1519,Z1519⟩,⟨(R u106 Z2379 106),Z5315,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u64 Z3265 64),Z6224,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3547,Z6524,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z976 4),Z4252,Z7197,(R u4 Z976 4)⟩,⟨(R u104 (R u68 Z1862 68) 104),(R Z4928 u79 79),(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨Z2661,Z5507,Z2661,Z2661⟩⟩,⟨⟨Z249,Z3761,Z6751,Z249⟩,⟨(R (R Z1208 u32 32) u56 56),Z4416,Z7393,(R (R Z1208 u32 32) u56 56)⟩,⟨Z2021,(R Z5057 u86 86),Z2021,Z2021⟩,⟨(R u53 Z2817 53),Z5726,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z514,(R (R Z3979 u78 78) u86 86),Z6890,Z514⟩,⟨Z1391,Z4700,Z7595,Z1391⟩,⟨Z2238,(R Z5190 u86 86),Z2238,Z2238⟩,⟨(R u121 Z3027 121),Z6018,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z671,(R Z4120 u79 79),Z7049,Z671⟩,⟨(R u95 Z1597 95),(R Z4799 u78 78),(R u95 Z1597 95),(R u95 Z1597 95)⟩,⟨Z2412,Z5352,Z2412,Z2412⟩,⟨Z3353,Z6282,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3586,Z6602,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1013 68),Z4289,Z7238,(R u68 Z1013 68)⟩,⟨Z1919,(R Z4954 u79 79),Z1919,Z1919⟩,⟨(R u120 Z2699 120),Z5551,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨Z323,Z3794,Z6774,Z323⟩,⟨(R u121 Z1280 121),Z4505,Z7430,(R u121 Z1280 121)⟩,⟨(R u121 Z2121 121),(R Z5080 u86 86),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u120 Z2892 120),Z5795,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4006 u78 78),Z6917,(R u4 Z560 4)⟩,⟨Z1430,(R (R Z4735 u78 78) u79 79),Z7694,Z1430⟩,⟨Z2295,Z5224,Z2295,Z2295⟩,⟨Z3072,Z6070,Z3072,Z3072⟩⟩,⟨⟨(R Z728 u31 31),(R Z4146 u86 86),Z7071,(R Z728 u31 31)⟩,⟨(R u65 Z1689 65),(R Z4824 u78 78),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2450 u79 79) u112 112),Z5394,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3415,Z6336,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3644,Z6690,(R u68 Z161 68)⟩,⟨Z1092,Z4338,Z7290,Z1092⟩,⟨Z1959,(R Z4978 u79 79),Z1959,Z1959⟩,⟨(R u53 Z2732 53),Z5579,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z3861,Z6796,(R u104 (R u68 Z367 68) 104)⟩,⟨Z1320,Z4552,Z7464,Z1320⟩,⟨(R (R u106 Z2185 106) u122 122),(R Z5107 u86 86),(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨(R u57 Z2927 57),Z5854,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z599,(R Z4041 u78 78),Z6941,Z599⟩,⟨(R u95 Z1475 95),(R (R Z4756 u78 78) u86 86),Z7846,(R u95 Z1475 95)⟩,⟨Z2342,Z5266,Z2342,Z2342⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6158,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4180 u86 86),Z7115,(R u65 Z849 65)⟩,⟨Z1761,(R Z4873 u78 78),Z1761,Z1761⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5425,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3462,Z6394,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3527,Z6474,(R u65 Z24 65)⟩,⟨Z938,Z4230,Z7180,Z938⟩,⟨(R u4 Z1827 4),(R (R Z4907 u79 79) u86 86),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2613,Z5480,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z207 65),Z3724,Z6736,(R u65 Z207 65)⟩,⟨(R u95 Z1166 95),Z4389,Z7348,(R u95 Z1166 95)⟩,⟨(R u104 Z2005 104),(R Z5033 u79 79),(R u104 Z2005 104),(R u104 Z2005 104)⟩,⟨(R u53 Z2759 53),Z5696,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z436,Z3892,Z6859,Z436⟩,⟨(R u95 Z1373 95),Z4673,Z7526,(R u95 Z1373 95)⟩,⟨Z2223,(R Z5159 u86 86),Z2223,Z2223⟩,⟨Z2999,Z5980,Z2999,Z2999⟩⟩,⟨⟨Z659,(R Z4090 u79 79),Z7019,Z659⟩,⟨(R u96 Z1530 96),(R Z4783 u78 78),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R (R Z2398 u78 78) u112 112),Z5322,(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨(R u64 (R (R Z3286 u32 32) u56 56) 64),Z6238,(R u64 (R (R Z3286 u32 32) u56 56) 64),(R u64 (R (R Z3286 u32 32) u56 56) 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3563,Z6541,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z984 4),Z4258,Z7202,(R u4 Z984 4)⟩,⟨(R u53 Z1874 53),(R Z4934 u79 79),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2666,Z5524,Z2666,Z2666⟩⟩,⟨⟨Z254,Z3776,Z6756,Z254⟩,⟨Z1235,Z4470,Z7400,Z1235⟩,⟨(R u120 (R u104 Z2059 104) 120),(R Z5064 u86 86),(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u53 Z2821 53),Z5738,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z535,(R Z3986 u78 78),Z6901,Z535⟩,⟨Z1398,Z4705,Z7641,Z1398⟩,⟨Z2242,Z5203,Z2242,Z2242⟩,⟨(R u121 Z3037 121),Z6038,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z677,(R Z4125 u86 86),Z7055,Z677⟩,⟨(R u96 (R u95 Z1635 95) 96),(R Z4805 u78 78),(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨Z2416,Z5358,Z2416,Z2416⟩,⟨Z3372,Z6298,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3593,Z6620,(R u4 Z149 4)⟩,⟨(R u53 Z1027 53),Z4302,Z7245,(R u53 Z1027 53)⟩,⟨Z1933,(R Z4960 u79 79),Z1933,Z1933⟩,⟨(R u120 Z2705 120),Z5557,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R Z332 u79 79),Z3801,Z6779,(R Z332 u79 79)⟩,⟨Z1300,Z4510,Z7439,Z1300⟩,⟨(R u121 Z2128 121),(R Z5087 u86 86),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u120 (R u104 Z2901 104) 120),Z5814,(R u120 (R u104 Z2901 104) 120),(R u120 (R u104 Z2901 104) 120)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4017 u78 78),Z6921,(R u4 Z566 4)⟩,⟨Z1435,(R (R Z4740 u78 78) u79 79),Z7724,Z1435⟩,⟨Z2318,Z5230,Z2318,Z2318⟩,⟨(R (R Z3099 u122 122) u128 128),Z6090,(R (R Z3099 u122 122) u128 128),(R (R Z3099 u122 122) u128 128)⟩⟩,⟨⟨Z758,(R Z4157 u86 86),Z7078,Z758⟩,⟨Z1706,(R Z4843 u78 78),Z1706,Z1706⟩,⟨(R u48 Z2455 48),Z5406,(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3422,Z6350,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3651,Z6714,(R u68 Z165 68)⟩,⟨Z1101,Z4350,Z7296,Z1101⟩,⟨(R u104 Z1964 104),(R Z4997 u79 79),(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u117 Z2738 117),Z5586,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3874,Z6808,(R u68 Z377 68)⟩,⟨Z1331,Z4604,Z7472,Z1331⟩,⟨Z2189,(R Z5113 u86 86),Z2189,Z2189⟩,⟨(R u121 Z2936 121),Z5862,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z615,(R Z4046 u78 78),Z6946,Z615⟩,⟨(R u95 Z1485 95),(R (R Z4762 u78 78) u86 86),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2347,Z5286,Z2347,Z2347⟩,⟨(R u64 Z3174 64),Z6182,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z864,(R Z4185 u86 86),Z7125,Z864⟩,⟨Z1787,(R Z4878 u78 78),Z1787,Z1787⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5430,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3470,Z6408,Z3470,Z3470⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39366 ok39366)
