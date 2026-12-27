import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s34010 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3416479) (lf 7969840217733447778360) (lf 90117)) (node (lf 55528894275619) (lf 13825515598) (lf 55528894275619) (lf 55528894275619)) (node (lf 1144019871287656606) (lf 105565599039546) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1794139) (lf 1022435873675477028) (lf 1794139) (lf 1794139))) (node (node (lf 1646737) (lf 3375413) (lf 1646737) (lf 1646737)) (node (lf 12550758539) (lf 927841589400289334) (lf 12550758539) (lf 12550758539)) (node (lf 8486466157489704943750) (lf 117661569302606) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 14899970264) (lf 972885278296047684) (lf 14899970264) (lf 14899970264))) (node (node (lf 14161191059) (lf 3162463) (lf 14161191059) (lf 14161191059)) (node (lf 99517816152213) (lf 8043699245025388494892) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232238784583) (lf 1022435872064864268) (lf 52232238784583) (lf 52232238784583)) (node (lf 614443) (lf 7231862345302922264590) (lf 614443) (lf 614443))) (node (node (lf 1270064576834265098) (lf 139648581017726) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 34638710399003) (lf 100067638165556) (lf 34638710399003) (lf 34638710399003)) (node (lf 102762974726248130400632852) (lf 1022424877619511318) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007219) (lf 7010591495007622332442) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1335431) (lf 3326221) (lf 8191345261806441168952) (lf 1335431)) (node (lf 8412490009117514285188) (lf 1144031962022789206) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953559225) (lf 9371909862027747311674) (lf 12953559225) (lf 12953559225)) (node (lf 9224362949183415074970) (lf 1022438072832983078) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 13624270987) (lf 3473723) (lf 13624270987) (lf 13624270987)) (node (lf 15906218149) (lf 12886196288) (lf 15906218149) (lf 15906218149)) (node (lf 14027399365) (lf 139652204838996) (lf 14027399365) (lf 14027399365)) (node (lf 107598678076773038304280612) (lf 1022435876628267088) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 12147925139) (lf 3260777) (lf 12147925139) (lf 12147925139)) (node (lf 34638441930775) (lf 837768490630152238) (lf 34638441930775) (lf 34638441930775)) (node (lf 122609439662223) (lf 1022420479036063758) (lf 122609439662223) (lf 122609439662223)) (node (lf 9224444023323630321834) (lf 8117459183229922230286) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 120409073868939) (lf 1105966) (lf 120409073868939) (lf 120409073868939)) (node (lf 9224218816401005428890) (lf 7822338320538517733428) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 134704470204565) (lf 828747000475746330) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852564565) (lf 972878680487821344) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1613957) (lf 3293463) (lf 1613957) (lf 1613957)) (node (lf 8486322021408760414342) (lf 17046683655) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926090784102505085681668) (lf 9371873836529263165504) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1826911) (lf 1044936275599843384) (lf 1826911) (lf 1826911))) (node (node (lf 43433863553039) (lf 3260743) (lf 43433863553039) (lf 43433863553039)) (node (lf 12953428113) (lf 14228373588) (lf 12953428113) (lf 12953428113)) (node (lf 13893197963) (lf 137998239555598) (lf 13893197963) (lf 13893197963)) (node (lf 108203214782563847118798918) (lf 6789068428839538032652) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 118208171532435) (lf 3449251) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015642742935) (lf 12482723886) (lf 105015642742935) (lf 105015642742935)) (node (lf 14027448521) (lf 738671709393289236) (lf 14027448521) (lf 14027448521)) (node (lf 7449927727) (lf 6789149498030877360148) (lf 7449927727) (lf 7449927727))) (node (node (lf 120958896734348) (lf 12214902838) (lf 120958896734348) (lf 120958896734348)) (node (lf 103916399665325) (lf 7084387493895012302902) (lf 103916399665325) (lf 103916399665325)) (node (lf 119311441748167) (lf 90166597550112) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114783927) (lf 990906273405468704) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 598033) (lf 3260709) (lf 598033) (lf 598033)) (node (lf 15637749925) (lf 116558836432942) (lf 15637749925) (lf 15637749925)) (node (lf 8412670172896167501956) (lf 113263388508236) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 17114587295) (lf 1022439173821022268) (lf 17114587295) (lf 17114587295))) (node (node (lf 5435957261) (lf 3408215) (lf 5435957261) (lf 5435957261)) (node (lf 12282388627) (lf 1144008871808188460) (lf 12282388627) (lf 12282388627)) (node (lf 114912724082885) (lf 738667311346778124) (lf 114912724082885) (lf 114912724082885)) (node (lf 1621353597059530792) (lf 8560117989505461846028) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 3825475609) (lf 3539327) (lf 3825475609) (lf 3825475609)) (node (lf 11511056563710483300376) (lf 14362001454) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 14295916739) (lf 1022438071625023508) (lf 14295916739) (lf 14295916739)) (node (lf 1908945) (lf 6789095455934860443670) (lf 1908945) (lf 1908945))) (node (node (lf 1297071879269580816) (lf 963875882433953856) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 69823216705591) (lf 7822347328837284118582) (lf 69823216705591) (lf 69823216705591)) (node (lf 9076770979996205891734) (lf 120952923586592) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 14093884494345342271550) (lf 8117450188125295378468) (lf 14093884494345342271550) (lf 14093884494345342271550))))) (node (node (node (node (lf 155655) (lf 3547567) (lf 7305766438277950718008) (lf 155655)) (node (lf 88253503491431971867082756) (lf 14228168788) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362592317) (lf 8043699252721969889338) (lf 4362592317) (lf 4362592317)) (node (lf 52232909905947) (lf 1044959919126413348) (lf 52232909905947) (lf 52232909905947))) (node (node (lf 7379454317793767374980) (lf 3424567) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 24741897609229) (lf 12215107638) (lf 24741897609229) (lf 24741897609229)) (node (lf 5973286983) (lf 126457662455886) (lf 5973286983) (lf 5973286983)) (node (lf 827491) (lf 999906876060319812) (lf 827491) (lf 827491))) (node (node (lf 12013756563) (lf 3375461) (lf 12013756563) (lf 12013756563)) (node (lf 134702591025317) (lf 9371873825534146887724) (lf 134702591025317) (lf 134702591025317)) (node (lf 52232104501263) (lf 666610816820346894) (lf 52232104501263) (lf 52232104501263)) (node (lf 2056429) (lf 7231952417295469838350) (lf 2056429) (lf 2056429))) (node (node (lf 14698143899) (lf 1144008872278605868) (lf 14698143899) (lf 14698143899)) (node (lf 11584834534455804051498) (lf 7822257255745224917044) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 121510599237843) (lf 972859989528608790) (lf 121510599237843) (lf 121510599237843)) (node (lf 2023603) (lf 828752495148040224) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1597579) (lf 3260687) (lf 8191237177614407335996) (lf 1597579)) (node (lf 1368103) (lf 1144034161046044762) (lf 1368103) (lf 1368103)) (node (lf 13356277955) (lf 125356808634426) (lf 13356277955) (lf 13356277955)) (node (lf 6241869909) (lf 846777891659677752) (lf 6241869909) (lf 6241869909))) (node (node (lf 1155085) (lf 3522881) (lf 1155085) (lf 1155085)) (node (lf 103915460010125) (lf 963882481047224396) (lf 103915460010125) (lf 103915460010125)) (node (lf 15638077641) (lf 126458199326806) (lf 15638077641) (lf 15638077641)) (node (lf 128108474179749) (lf 1022439175700070488) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 117110136316053) (lf 3391851) (lf 117110136316053) (lf 117110136316053)) (node (lf 93696104730989123407855638) (lf 12080021550) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8781650092566125297806) (lf 891790798189281294) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 893005) (lf 6789077440436839301140) (lf 893005) (lf 893005))) (node (node (lf 14832328853) (lf 837768495797583924) (lf 14832328853) (lf 14832328853)) (node (lf 35738222026797) (lf 9371873829932193398836) (lf 35738222026797) (lf 35738222026797)) (node (lf 9002984002601856041108) (lf 1022421579353014298) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443547829) (lf 999902477677985824) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 581639) (lf 3277083) (lf 581639) (lf 581639)) (node (lf 2751782949) (lf 837764099294576684) (lf 2751782949) (lf 2751782949)) (node (lf 125907571876035) (lf 9371900858127027437632) (lf 125907571876035) (lf 125907571876035)) (node (lf 69825364418639) (lf 882808887701962812) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 113810124972175) (lf 3457357) (lf 113810124972175) (lf 113810124972175)) (node (lf 1581201) (lf 1144031963700510806) (lf 1581201) (lf 1581201)) (node (lf 1679437) (lf 138001326563388) (lf 1679437) (lf 1679437)) (node (lf 131407277777063) (lf 6789077436038792790028) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7895918115861830975622) (lf 3391869) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653869361651925158) (lf 1144019866924613678) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1712333) (lf 828743701940862996) (lf 1712333) (lf 1712333)) (node (lf 1958119) (lf 7674674278363839266836) (lf 1958119) (lf 1958119))) (node (node (lf 105014032031887) (lf 864793392096739386) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953559221) (lf 7896044233139708969014) (lf 12953559221) (lf 12953559221)) (node (lf 122610110881943) (lf 101161713991712) (lf 122610110881943) (lf 122610110881943)) (node (lf 1144050110474928310) (lf 6789149506826970382372) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 79791760605869320014184452) (lf 3227943) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1400875) (lf 837768497341087796) (lf 1400875) (lf 1400875)) (node (lf 98531217785703672605851654) (lf 8486466156383682871372) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 122610245034143) (lf 1022424880303865918) (lf 122610245034143) (lf 122610245034143))) (node (node (lf 14026940559) (lf 3211609) (lf 14026940559) (lf 14026940559)) (node (lf 33538930286629) (lf 7822230229749414133804) (lf 33538930286629) (lf 33538930286629)) (node (lf 130306155323589) (lf 828739303894351884) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638257833) (lf 8117459182130410602508) (lf 15638257833) (lf 15638257833))) (node (node (lf 12416393367) (lf 100066162434102) (lf 12416393367) (lf 12416393367)) (node (lf 106115288719529) (lf 1144034160575987758) (lf 106115288719529) (lf 106115288719529)) (node (lf 14430134419) (lf 1044959918052671508) (lf 14430134419) (lf 14430134419)) (node (lf 958515) (lf 936831191234117654) (lf 958515) (lf 958515))) (node (node (lf 1297071879269580816) (lf 12886007872) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 106115691405471) (lf 8043735279319965663286) (lf 106115691405471) (lf 106115691405471)) (node (lf 12691760790363645214744) (lf 127550328954912) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1148555360443678910) (lf 7231952430489609371686) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 286739) (lf 3227913) (lf 8560145035292481929272) (lf 286739)) (node (lf 125905424130211) (lf 1144030862041055239) (lf 125905424130211) (lf 125905424130211)) (node (lf 35738222010401) (lf 113262180548666) (lf 35738222010401) (lf 35738222010401)) (node (lf 12765561280206010400794) (lf 1022420480646676518) (lf 12765561280206010400794) (lf 12765561280206010400794))) (node (node (lf 2885787659) (lf 3211577) (lf 2885787659) (lf 2885787659)) (node (lf 90673421238057828838834188) (lf 927843788423544890) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7047028805) (lf 9371909876321398472788) (lf 7047028805) (lf 7047028805)) (node (lf 1876195) (lf 972886377807675462) (lf 1876195) (lf 1876195))) (node (node (lf 46732801122323) (lf 3539301) (lf 46732801122323) (lf 46732801122323)) (node (lf 6936804533563976614036) (lf 9371909854331165917228) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122609573945547) (lf 78071969611790) (lf 122609573945547) (lf 122609573945547)) (node (lf 2056431) (lf 8191183109130111352846) (lf 2056431) (lf 2056431))) (node (node (lf 14698111115) (lf 100064484048942) (lf 14698111115) (lf 14698111115)) (node (lf 11584834533905444192282) (lf 102266661453876) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 117112149942421) (lf 1044917583902171158) (lf 117112149942421) (lf 117112149942421)) (node (lf 1859795) (lf 828753594659684384) (lf 1859795) (lf 1859795)))) (node (node (node (lf 7158066364012550996100) (lf 3227925) (lf 8191345265104976052286) (lf 7158066364012550996100)) (node (lf 88859811120682653817520134) (lf 1144039658604183652) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14161600707) (lf 7600977398250670227520) (lf 14161600707) (lf 14161600707)) (node (lf 14832853197) (lf 891813887933464632) (lf 14832853197) (lf 14832853197))) (node (node (lf 9887797121270329483268) (lf 3195205) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 34637770743847) (lf 13691502668) (lf 34637770743847) (lf 34637770743847)) (node (lf 6107537483) (lf 125358956118106) (lf 6107537483) (lf 6107537483)) (node (lf 9003074085041039229092) (lf 1022439175968505948) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 10256632912558071889926) (lf 3285391) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 105015777091735) (lf 963870381587218478) (lf 105015777091735) (lf 105015777091735)) (node (lf 44535523155985) (lf 990869989991612430) (lf 44535523155985) (lf 44535523155985)) (node (lf 1941709) (lf 846758097832902676) (lf 1941709) (lf 1941709))) (node (node (lf 12684796045) (lf 12080685108) (lf 12684796045) (lf 12684796045)) (node (lf 4094124077) (lf 117659824472116) (lf 4094124077) (lf 4094124077)) (node (lf 52232775721031) (lf 1022425977399590938) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800679) (lf 891820483057057824) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1630343) (lf 3277089) (lf 1630343) (lf 1630343)) (node (lf 7046766629) (lf 981879287370694700) (lf 7046766629) (lf 7046766629)) (node (lf 117111747322053) (lf 8486484164185122619456) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967070927) (lf 936852083230507068) (lf 14967070927) (lf 14967070927))) (node (node (lf 927820697673220230) (lf 3211601) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3959857203) (lf 1035953269224816740) (lf 3959857203) (lf 3959857203)) (node (lf 51132727140421) (lf 666609717308719116) (lf 51132727140421) (lf 51132727140421)) (node (lf 131407143297191) (lf 990868890009731084) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1253401) (lf 3506557) (lf 1253401) (lf 1253401)) (node (lf 9076653868811560468630) (lf 981897974504865838) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1712273) (lf 1022421578950361108) (lf 1712273) (lf 1712273)) (node (lf 16040911055) (lf 8117414150532183326740) (lf 16040911055) (lf 16040911055))) (node (node (lf 122606218043535) (lf 12483354682) (lf 122606218043535) (lf 122606218043535)) (node (lf 1564735) (lf 7527136373262611120182) (lf 1564735) (lf 1564735)) (node (lf 122609976631447) (lf 124807320944672) (lf 122609976631447) (lf 122609976631447)) (node (lf 958557) (lf 7010591500505180471332) (lf 958557) (lf 958557)))) (node (node (node (lf 1384583) (lf 3375405) (lf 1384583) (lf 1384583)) (node (lf 3959808043) (lf 954862087652933684) (lf 3959808043) (lf 3959808043)) (node (lf 127007486189767) (lf 8486529206778466173004) (lf 127007486189767) (lf 127007486189767)) (node (lf 140202699514015) (lf 1022435875420307518) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 1204243) (lf 3342681) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593337380) (lf 7527091331768779194412) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121509793800333) (lf 1022421578413490188) (lf 121509793800333) (lf 121509793800333)) (node (lf 893027) (lf 8117234003248553295886) (lf 893027) (lf 893027))) (node (node (lf 14564139161) (lf 112160790339660) (lf 14564139161) (lf 14564139161)) (node (lf 7084382990303170461848) (lf 15435874350) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1744981) (lf 124804636344342) (lf 1744981) (lf 1744981)) (node (lf 811091) (lf 6936714444521079078934) (lf 811091) (lf 811091))) (node (node (lf 87650737709102135901454371) (lf 954875280248963148) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 140200686117023) (lf 117659958689846) (lf 140200686117023) (lf 140200686117023)) (node (lf 14564384981) (lf 1022418281489170468) (lf 14564384981) (lf 14564384981)) (node (lf 1040449) (lf 8117414160427787976742) (lf 1040449) (lf 1040449))))) (node (node (node (node (lf 1335429) (lf 3178765) (lf 8117459206319666413624) (lf 1335429)) (node (lf 99517413531813) (lf 1035945571099918422) (lf 99517413531813) (lf 99517413531813)) (node (lf 11806208975238779568160) (lf 116560715481146) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 122610245001371) (lf 891803992328814630) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 11476770955) (lf 3326265) (lf 11476770955) (lf 11476770955)) (node (lf 95119232770189) (lf 918839887703670848) (lf 95119232770189) (lf 95119232770189)) (node (lf 13490512069) (lf 9371927890719907987540) (lf 13490512069) (lf 13490512069)) (node (lf 1876069) (lf 999907975571947590) (lf 1876069) (lf 1876069))) (node (node (lf 83418980840614172431630340) (lf 3539303) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857884217955877012) (lf 9371972904725949218860) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 114912858267791) (lf 747675610113163278) (lf 114912858267791) (lf 114912858267791)) (node (lf 1859755) (lf 8191201123528620867598) (lf 1859755) (lf 1859755))) (node (node (lf 102815008776331) (lf 113258757996590) (lf 102815008776331) (lf 102815008776331)) (node (lf 105015911211163) (lf 7822284277342989189172) (lf 105015911211163) (lf 105015911211163)) (node (lf 134704738771141) (lf 738675007928172570) (lf 134704738771141) (lf 134704738771141)) (node (lf 2007157) (lf 846777889042399264) (lf 2007157) (lf 2007157)))) (node (node (node (lf 565253) (lf 3162391) (lf 8117504248913009967172) (lf 565253)) (node (lf 127005875314855) (lf 1144040758115811430) (lf 127005875314855) (lf 127005875314855)) (node (lf 55530505150531) (lf 9371864829330008408128) (lf 55530505150531) (lf 55530505150531)) (node (lf 14832804045) (lf 1022435875017654328) (lf 14832804045) (lf 14832804045))) (node (node (lf 13758505101) (lf 3342661) (lf 13758505101) (lf 13758505101)) (node (lf 11142328850567594852366) (lf 13825720398) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14698520779) (lf 126459138850916) (lf 14698520779) (lf 14698520779)) (node (lf 65428391796839) (lf 6789041407241773760524) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 100615985504407) (lf 3424627) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802102669463) (lf 1144014369366392878) (lf 135802102669463) (lf 135802102669463)) (node (lf 1513254010252492816) (lf 693635713119502356) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 15906480301) (lf 6789140490831622602772) (lf 15906480301) (lf 15906480301))) (node (node (lf 103364428988556) (lf 1144013269854748679) (lf 103364428988556) (lf 103364428988556)) (node (lf 4094074925) (lf 9371972909123995729972) (lf 4094074925) (lf 4094074925)) (node (lf 65427317907527) (lf 1022438072027676698) (lf 65427317907527) (lf 65427317907527)) (node (lf 7986798647) (lf 936857579513495584) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 335877) (lf 3457315) (lf 335877) (lf 335877)) (node (lf 12416524455) (lf 100066161770542) (lf 12416524455) (lf 12416524455)) (node (lf 7822338331541218279556) (lf 9371972915721065496640) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 17114587351) (lf 990895278759051324) (lf 17114587351) (lf 17114587351))) (node (node (lf 1140973581) (lf 3375445) (lf 1140973581) (lf 1140973581)) (node (lf 12148170915) (lf 17046945918) (lf 12148170915) (lf 12148170915)) (node (lf 100344827939109294114947140) (lf 693631315072991244) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9076843046387410583718) (lf 7231952416195958210572) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 5972893719) (lf 3408255) (lf 5972893719) (lf 5972893719)) (node (lf 35737953542185) (lf 14227767342) (lf 35737953542185) (lf 35737953542185)) (node (lf 6107586627) (lf 1022425976996937748) (lf 6107586627) (lf 6107586627)) (node (lf 1958097) (lf 8560145015501272629268) (lf 1958097) (lf 1958097))) (node (node (lf 999886538786652302) (lf 1144016568994218042) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 35738356211759) (lf 9371810780636921724982) (lf 35738356211759) (lf 35738356211759)) (node (lf 135804116066455) (lf 124807857881120) (lf 135804116066455) (lf 135804116066455)) (node (lf 2089087) (lf 7674692301558441803812) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1384581) (lf 3359023) (lf 1384581) (lf 1384581)) (node (lf 11611234467) (lf 1144013272002838580) (lf 11611234467) (lf 11611234467)) (node (lf 7896134315035445444742) (lf 8043735292514105196622) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 14967054545) (lf 1044959920871243838) (lf 14967054545) (lf 14967054545))) (node (node (lf 1812127763) (lf 3473755) (lf 1812127763) (lf 1812127763)) (node (lf 101716973740197) (lf 102266124582956) (lf 101716973740197) (lf 101716973740197)) (node (lf 8707854109071898132620) (lf 891789698677653516) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 909387) (lf 855761998686978062) (lf 909387) (lf 909387))) (node (node (lf 50031738707979) (lf 119857371734106) (lf 50031738707979) (lf 50031738707979)) (node (lf 864792845495894168) (lf 7527091336166825705524) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 48933972254741) (lf 1022418280549646358) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023669) (lf 8117396137233185439766) (lf 2023669) (lf 2023669))) (node (node (lf 11476983971) (lf 13691314252) (lf 11476983971) (lf 11476983971)) (node (lf 140200551833759) (lf 125356540198966) (lf 140200551833759) (lf 140200551833759)) (node (lf 14564384921) (lf 882795693562429476) (lf 14564384921) (lf 14564384921)) (node (lf 3227907) (lf 7010609525898806263864) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 155653) (lf 3449251) (lf 8117414170323392626744) (lf 155653)) (node (lf 29140078370853) (lf 13825531982) (lf 29140078370853) (lf 29140078370853)) (node (lf 1144019321196298398) (lf 9371810782835944980538) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 52233044189267) (lf 1022438072698765348) (lf 52233044189267) (lf 52233044189267))) (node (node (lf 1384601) (lf 3424565) (lf 1384601) (lf 1384601)) (node (lf 837764100167843978) (lf 954863187164561462) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1646665) (lf 119860592590926) (lf 1646665) (lf 1646665)) (node (lf 14899970256) (lf 1022435875822960708) (lf 14899970256) (lf 14899970256))) (node (node (lf 10403111059) (lf 3244383) (lf 10403111059) (lf 10403111059)) (node (lf 103916265447589) (lf 112161729380396) (lf 103916265447589) (lf 103916265447589)) (node (lf 44535523106831) (lf 1022439170599796748) (lf 44535523106831) (lf 44535523106831)) (node (lf 13355938164704931299370) (lf 8117306060842591354894) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 10671579283) (lf 11543814188) (lf 10671579283) (lf 10671579283)) (node (lf 33539064487979) (lf 7084387492795500675124) (lf 33539064487979) (lf 33539064487979)) (node (lf 102762974708232082422267924) (lf 891795196235792406) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2056439) (lf 7674674281662374150170) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1597575) (lf 3162383) (lf 8560280143281303289912) (lf 1597575)) (node (lf 8412526037914533249156) (lf 1144031962157006934) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115624304824) (lf 119859250413626) (lf 106115624304824) (lf 106115624304824)) (node (lf 9224371956382669815962) (lf 1022439172344627238) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 11476885643) (lf 3506491) (lf 11476885643) (lf 11476885643)) (node (lf 12684992653) (lf 1144019869072605248) (lf 12684992653) (lf 12684992653)) (node (lf 14564270277) (lf 119861129461846) (lf 14564270277) (lf 14564270277)) (node (lf 107598678076771388835266596) (lf 1022439175163199568) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 14295408787) (lf 3309929) (lf 14295408787) (lf 14295408787)) (node (lf 31339772698647) (lf 864790088797028398) (lf 31339772698647) (lf 31339772698647)) (node (lf 8781650092566125297862) (lf 1022421578547707918) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 893029) (lf 8560181040999756775438) (lf 893029) (lf 893029))) (node (node (lf 8043618172539877081226) (lf 139646903238702) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9224227823600260169882) (lf 112162266251316) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9003002018649834406084) (lf 1022418280818081818) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7852564533) (lf 990893079265738784) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 122887) (lf 3326231) (lf 122887) (lf 122887)) (node (lf 1035927981128999046) (lf 17046757502) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 97926681079912863791333380) (lf 7896161332227578953792) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 52232909938767) (lf 1044959920468590648) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 9961448974183116652550) (lf 3293511) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1581229) (lf 1144030864188883028) (lf 1581229) (lf 1581229)) (node (lf 14698504387) (lf 137998642208788) (lf 14698504387) (lf 14698504387)) (node (lf 108203214782563847118798886) (lf 6936642381429482881036) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 118209782145171) (lf 3187075) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802505322647) (lf 1144016568389681198) (lf 135802505322647) (lf 135802505322647)) (node (lf 1712335) (lf 1022407285298987028) (lf 1712335) (lf 1712335)) (node (lf 8523735119) (lf 6936723450620822208532) (lf 8523735119) (lf 8523735119))) (node (node (lf 87421577519247) (lf 12214919222) (lf 87421577519247) (lf 87421577519247)) (node (lf 12685107381) (lf 7527109351664846848054) (lf 12685107381) (lf 12685107381)) (node (lf 119311441748119) (lf 124805575901216) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781975) (lf 1044949469739221024) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 335897) (lf 3309861) (lf 335897) (lf 335897)) (node (lf 1515689) (lf 1294382) (lf 1515689) (lf 1515689)) (node (lf 1630279) (lf 9371873843126332932172) (lf 1630279) (lf 1630279)) (node (lf 122610245099727) (lf 1044938474623098940) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 5436088337) (lf 3424599) (lf 5436088337) (lf 5436088337)) (node (lf 12550824099) (lf 6715425585324827770924) (lf 12550824099) (lf 12550824099)) (node (lf 114912724082829) (lf 1022407284762116108) (lf 114912724082829) (lf 114912724082829)) (node (lf 1621353596925313064) (lf 8191201122429109239820) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 5972959257) (lf 3309953) (lf 5972959257) (lf 5972959257)) (node (lf 106115288719541) (lf 1144031961552699438) (lf 106115288719541) (lf 106115288719541)) (node (lf 14295916691) (lf 999880487781253140) (lf 14295916691) (lf 14295916691)) (node (lf 130857723298000) (lf 747680004065984534) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 158331889188880) (lf 981890280809250880) (lf 158331889188880) (lf 158331889188880)) (node (lf 69823216705583) (lf 8043708257722201391158) (lf 69823216705583) (lf 69823216705583)) (node (lf 9076798002144061472918) (lf 124809334456352) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204310257855) (lf 7674737337554715590692) (lf 140204310257855) (lf 140204310257855))))) (node (node (node (node (lf 548871) (lf 3383707) (lf 7674701319752812838968) (lf 548871)) (node (lf 88255274378863047984037892) (lf 14228185172) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738356228129) (lf 112162668904506) (lf 35738356228129) (lf 35738356228129)) (node (lf 12765570287955625001034) (lf 828753597545512998) (lf 12765570287955625001034) (lf 12765570287955625001034))) (node (node (lf 1138699) (lf 3473719) (lf 1138699) (lf 1138699)) (node (lf 33538124849165) (lf 1144014371514466358) (lf 33538124849165) (lf 33538124849165)) (node (lf 7047028807) (lf 139651802185806) (lf 7047028807) (lf 7047028807)) (node (lf 843875) (lf 1022439174357893188) (lf 843875) (lf 843875))) (node (node (lf 14161240211) (lf 3424613) (lf 14161240211) (lf 14161240211)) (node (lf 134702591025301) (lf 116559775957036) (lf 134702591025301) (lf 134702591025301)) (node (lf 100949364644900102929465358) (lf 1022398488803180558) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941707) (lf 7305739393590442262542) (lf 1941707) (lf 1941707))) (node (node (lf 12550627475) (lf 1144008871808172039) (lf 12550627475) (lf 12550627475)) (node (lf 11584834534455804051482) (lf 7896044232040197341236) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 119311307530437) (lf 1022435872735952918) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056419) (lf 846766893925957664) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1335443) (lf 3326223) (lf 8191291220809935880252) (lf 1335443)) (node (lf 56628540203047) (lf 1035953267547095140) (lf 56628540203047) (lf 56628540203047)) (node (lf 13624713411) (lf 9371972912422530613306) (lf 13624713411) (lf 13624713411)) (node (lf 6241869901) (lf 1022420481854636088) (lf 6241869901) (lf 6241869901))) (node (node (lf 9887652990688889487364) (lf 3547567) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 130303739076749) (lf 981896879556739148) (lf 130303739076749) (lf 130303739076749)) (node (lf 15638143177) (lf 9371981935014948159574) (lf 15638143177) (lf 15638143177)) (node (lf 130307497435301) (lf 1044953867785887832) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 14295670933) (lf 3457387) (lf 14295670933) (lf 14295670933)) (node (lf 105015777091763) (lf 1144013269854748718) (lf 105015777091763) (lf 105015777091763)) (node (lf 8781650092566125265038) (lf 1022425976594284558) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 892973) (lf 7969669061156398088212) (lf 892973) (lf 892973))) (node (node (lf 12684845197) (lf 864790093561856052) (lf 12684845197) (lf 12684845197)) (node (lf 4362575931) (lf 8412670159695316156468) (lf 4362575931) (lf 4362575931)) (node (lf 9003002017000365523092) (lf 882790196004290586) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443416757) (lf 891817184522125344) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1171591) (lf 3178785) (lf 1171591) (lf 1171591)) (node (lf 3825541159) (lf 864785697058848812) (lf 3825541159) (lf 3825541159)) (node (lf 117111747289283) (lf 8043744292016778559552) (lf 117111747289283) (lf 117111747289283)) (node (lf 1576329145188302934) (lf 1022424880169648188) (lf 1576329145188302934) (lf 1576329145188302934))) (node (node (lf 113810124955787) (lf 3490125) (lf 113810124955787) (lf 113810124955787)) (node (lf 105564660367504) (lf 1035947771666677850) (lf 105564660367504) (lf 105564660367504)) (node (lf 51132458688581) (lf 138001460781118) (lf 51132458688581) (lf 51132458688581)) (node (lf 135805324288199) (lf 828739301008474124) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 7896026202252887867526) (lf 3416479) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651925142) (lf 13690830894) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14027432081) (lf 1022418280415428628) (lf 14027432081) (lf 14027432081)) (node (lf 2089199) (lf 8117396136133673811988) (lf 2089199) (lf 2089199))) (node (node (lf 122606218076303) (lf 918836587625283642) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953559213) (lf 8043618185729653817398) (lf 12953559213) (lf 12953559213)) (node (lf 135804250415303) (lf 124806918242336) (lf 135804250415303) (lf 135804250415303)) (node (lf 2089211) (lf 6936723459416915230756) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1106053) (lf 3260711) (lf 1106053) (lf 1106053)) (node (lf 3154485291) (lf 864790095105359924) (lf 3154485291) (lf 3154485291)) (node (lf 98531217821732469624815622) (lf 117661435084876) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 140202699579599) (lf 1130511271360757822) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 1187981) (lf 3227993) (lf 1187981) (lf 1187981)) (node (lf 33538930286613) (lf 98967589650476) (lf 33538930286613) (lf 33538930286613)) (node (lf 114912724033677) (lf 1022418279878557708) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638241481) (lf 8117504218126684389388) (lf 15638241481) (lf 15638241481))) (node (node (lf 14563877015) (lf 102265185673274) (lf 14563877015) (lf 14563877015)) (node (lf 106115288719513) (lf 1035953265466703918) (lf 106115288719513) (lf 106115288719513)) (node (lf 14698569923) (lf 693636812631130134) (lf 14698569923) (lf 14698569923)) (node (lf 974947) (lf 972859988789952534) (lf 974947) (lf 974947))) (node (node (lf 1297071879269580816) (lf 1144019867394883648) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 140200686117051) (lf 116560447045686) (lf 140200686117051) (lf 140200686117051)) (node (lf 12691760790363645214744) (lf 127558583386144) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1148555360443547838) (lf 8191183122324250886182) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260681) (lf 8191237175415384080440) (lf 77978150488493595035746308)) (node (lf 99517413499043) (lf 1144030862645379156) (lf 99517413499043) (lf 99517413499043)) (node (lf 4362575929) (lf 9371873833230728282170) (lf 4362575929) (lf 4362575929)) (node (lf 12765570287405265141786) (lf 1022421580158320678) (lf 12765570287405265141786) (lf 12765570287405265141786))) (node (node (lf 1812062219) (lf 3227961) (lf 1812062219) (lf 1812062219)) (node (lf 11611234469) (lf 954865386187817018) (lf 11611234469) (lf 11611234469)) (node (lf 5973352521) (lf 8412697198885266473044) (lf 5973352521) (lf 5973352521)) (node (lf 1892579) (lf 1022435875957178438) (lf 1892579) (lf 1892579))) (node (node (lf 46732801155093) (lf 3408231) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424759972) (lf 119858310889516) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 114912858300559) (lf 124804099473422) (lf 114912858300559) (lf 114912858300559)) (node (lf 1958091) (lf 8560117990604973473806) (lf 1958091) (lf 1958091))) (node (node (lf 14698373275) (lf 102263641554990) (lf 14698373275) (lf 14698373275)) (node (lf 105016045559963) (lf 9371783757939645825076) (lf 105016045559963) (lf 105016045559963)) (node (lf 121510599237829) (lf 1044959918186889238) (lf 121510599237829) (lf 121510599237829)) (node (lf 1859763) (lf 855775192826560544) (lf 1859763) (lf 1859763)))) (node (node (node (lf 106501) (lf 3277077) (lf 7674737355146901635140) (lf 106501)) (node (lf 88859811120685952419553286) (lf 15435874309) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14161633475) (lf 7822338327135587500096) (lf 14161633475) (lf 14161633475)) (node (lf 1810651) (lf 1022425979412856888) (lf 1810651) (lf 1810651))) (node (node (lf 11610988683) (lf 3227973) (lf 11610988683) (lf 11610988683)) (node (lf 34637770711055) (lf 1144026466142371916) (lf 34637770711055) (lf 34637770711055)) (node (lf 6107553867) (lf 126458467762266) (lf 6107553867) (lf 6107553867)) (node (lf 8707908163813707907236) (lf 1044959922884509788) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 10256777027746147745798) (lf 3482023) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 135802505339063) (lf 981884780365135918) (lf 135802505339063) (lf 135802505339063)) (node (lf 1513254010252525640) (lf 1044959917650018318) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 1941677) (lf 855765297221861396) (lf 1941677) (lf 1941677))) (node (node (lf 14832279693) (lf 12080701492) (lf 14832279693) (lf 14832279693)) (node (lf 35738221977645) (lf 119858847760436) (lf 35738221977645) (lf 35738221977645)) (node (lf 65427317923927) (lf 1022431474957811738) (lf 65427317923927) (lf 65427317923927)) (node (lf 8523800663) (lf 936856480001851424) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 139271) (lf 3293473) (lf 139271) (lf 139271)) (node (lf 7046897705) (lf 11544018988) (lf 7046897705) (lf 7046897705)) (node (lf 125907840344261) (lf 119859653066816) (lf 125907840344261) (lf 125907840344261)) (node (lf 17114587355) (lf 1022431477239513148) (lf 17114587355) (lf 17114587355))) (node (node (lf 927828394321764486) (lf 3244369) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 3959873587) (lf 15302115428) (lf 3959873587) (lf 3959873587)) (node (lf 44535388872717) (lf 1022398488668962828) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076870068535266394310) (lf 6936714439023520940044) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1677910037) (lf 3539325) (lf 1677910037) (lf 1677910037)) (node (lf 1515577) (lf 13825065006) (lf 1515577) (lf 1515577)) (node (lf 5839167571) (lf 882786897469407252) (lf 5839167571) (lf 5839167571)) (node (lf 17114718415) (lf 7305766418486741418004) (lf 17114718415) (lf 17114718415))) (node (node (lf 122608365592727) (lf 1144016568389681157) (lf 122608365592727) (lf 122608365592727)) (node (lf 35738356244535) (lf 8043645207327418089526) (lf 35738356244535) (lf 35738356244535)) (node (lf 118211661586583) (lf 107758783856672) (lf 118211661586583) (lf 118211661586583)) (node (lf 893021) (lf 7231952429390097743908) (lf 893021) (lf 893021)))) (node (node (node (lf 1646727) (lf 3440941) (lf 1646727) (lf 1646727)) (node (lf 3154468875) (lf 963869286907691060) (lf 3154468875) (lf 3154468875)) (node (lf 127008023060679) (lf 9371972922318135263308) (lf 127008023060679) (lf 127008023060679)) (node (lf 9371950412022486253726) (lf 1130524465500487742) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 1543675923) (lf 3359067) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593337364) (lf 100067101294636) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8707854109071898132676) (lf 1130507969470382092) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 893003) (lf 7305586271203111387150) (lf 893003) (lf 893003))) (node (node (lf 972878684850667668) (lf 113260301967438) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 864792845495992488) (lf 17046683694) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 46734814781461) (lf 1022407285433204758) (lf 46734814781461) (lf 46734814781461)) (node (lf 811059) (lf 6936804516513626652694) (lf 811059) (lf 811059))) (node (node (lf 11208532131) (lf 963882479503720524) (lf 11208532131) (lf 11208532131)) (node (lf 105015911309471) (lf 119858981978166) (lf 105015911309471) (lf 105015911309471)) (node (lf 119311441764553) (lf 846766896543399972) (lf 119311441764553) (lf 119311441764553)) (node (lf 25770836032) (lf 8191201136722760400934) (lf 25770836032) (lf 25770836032))))) (node (node (node (node (lf 1597573) (lf 3195149) (lf 8191246182614638837816) (lf 1597573)) (node (lf 125905692598437) (lf 14362001413) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115691421881) (lf 9371900854828492554298) (lf 106115691421881) (lf 106115691421881)) (node (lf 9224371956933029675210) (lf 1022425978204897318) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 13624254603) (lf 3359035) (lf 13624254603) (lf 13624254603)) (node (lf 103915460059277) (lf 927847086958428224) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027399367) (lf 125358553464916) (lf 14027399367) (lf 14027399367)) (node (lf 59930430971941) (lf 1022439174492110918) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 10182981059645083369476) (lf 3178857) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9002857885867424645268) (lf 126455380754476) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122609573945487) (lf 1022408384407977998) (lf 122609573945487) (lf 122609573945487)) (node (lf 2056395) (lf 7305793436785970806798) (lf 2056395) (lf 2056395))) (node (node (lf 120407194820747) (lf 376837) (lf 120407194820747) (lf 120407194820747)) (node (lf 9224227824150620029098) (lf 8412580087702768582708) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 119311307415701) (lf 1022407285701640218) (lf 119311307415701) (lf 119311307415701)) (node (lf 958565) (lf 855785088431357984) (lf 958565) (lf 958565)))) (node (node (node (lf 1155205) (lf 3211543) (lf 8560226106682844512324) (lf 1155205)) (node (lf 127005875298467) (lf 1144040758250029158) (lf 127005875298467) (lf 127005875298467)) (node (lf 46734412161093) (lf 7896134310629814681664) (lf 46734412161093) (lf 46734412161093)) (node (lf 1810645) (lf 1022438074040942648) (lf 1810645) (lf 1810645))) (node (node (lf 13758734477) (lf 3162439) (lf 13758734477) (lf 13758734477)) (node (lf 91277957943849737030778894) (lf 1144027565653999694) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 13758980235) (lf 9371981942711529554020) (lf 13758980235) (lf 13758980235)) (node (lf 61029942616103) (lf 7674485122781442850828) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 118208171548823) (lf 3473779) (lf 118208171548823) (lf 118208171548823)) (node (lf 105015642841255) (lf 864793387331960878) (lf 105015642841255) (lf 105015642841255)) (node (lf 1513254010118275088) (lf 1022401787740766228) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 1957999) (lf 7674584206371291693076) (lf 1957999) (lf 1957999))) (node (node (lf 120956615032972) (lf 1144013270459334708) (lf 120956615032972) (lf 120956615032972)) (node (lf 106115557187765) (lf 126455917625396) (lf 106115557187765) (lf 106115557187765)) (node (lf 52232641372183) (lf 1022439171539320858) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986667575) (lf 990900775847247904) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 598021) (lf 3178789) (lf 598021) (lf 598021)) (node (lf 15637749927) (lf 102265185058862) (lf 15637749927) (lf 15637749927)) (node (lf 8412634141899923931268) (lf 126456722931776) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14967038111) (lf 1022438074309378108) (lf 14967038111) (lf 14967038111))) (node (node (lf 2214731791) (lf 3424597) (lf 2214731791) (lf 2214731791)) (node (lf 12148170899) (lf 864785690750468140) (lf 12148170899) (lf 12148170899)) (node (lf 100344827939109294114947084) (lf 1022401787203895308) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9076870067985174806694) (lf 7305739392490930634764) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 2214797333) (lf 3441023) (lf 2214797333) (lf 2214797333)) (node (lf 94298575369917379513745432) (lf 1144030862041055278) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 6107586579) (lf 1022431474555158548) (lf 6107586579) (lf 6107586579)) (node (lf 15906709713) (lf 8117450179329202356244) (lf 15906709713) (lf 15906709713))) (node (node (lf 999903581552459926) (lf 918839886025949248) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 69823350956087) (lf 7600977392753112088630) (lf 69823350956087) (lf 69823350956087)) (node (lf 9076798002144061571270) (lf 124808529051680) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523800639) (lf 8117414159328276348964) (lf 8523800639) (lf 8523800639)))) (node (node (node (lf 1646725) (lf 3408175) (lf 1646725) (lf 1646725)) (node (lf 12550774955) (lf 837769596852715574) (lf 12550774955) (lf 12550774955)) (node (lf 8486430125394151096454) (lf 116562057658446) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 14832836817) (lf 891820485003231300) (lf 14832836817) (lf 14832836817))) (node (node (lf 10134659219) (lf 3490139) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740181) (lf 9371783753541599313964) (lf 101716973740181) (lf 101716973740181)) (node (lf 8707854107422429315212) (lf 1022425976460066828) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 909355) (lf 936826793187606542) (lf 909355) (lf 909355))) (node (node (lf 1270046982567772170) (lf 126454441500774) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 864792845361676440) (lf 7600878312461798129716) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 51132995510293) (lf 846759199962005526) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056437) (lf 8117504223624242528278) (lf 2056437) (lf 2056437))) (node (node (lf 12013854883) (lf 1144026464464650316) (lf 12013854883) (lf 12013854883)) (node (lf 864796144299327646) (lf 9371981917422762115126) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 14564368585) (lf 1022424878559035428) (lf 14564368585) (lf 14564368585)) (node (lf 3260675) (lf 7231970454783723536440) (lf 3260675) (lf 3260675)))))) (node (node (node (node (node (lf 286725) (lf 3482023) (lf 8191201146618365050936) (lf 286725)) (node (lf 55528894308389) (lf 963886877550231636) (lf 55528894308389) (lf 55528894308389)) (node (lf 1581121) (lf 7600977394952135344186) (lf 1581121) (lf 1581121)) (node (lf 52233044189211) (lf 1022439172210409508) (lf 52233044189211) (lf 52233044189211))) (node (node (lf 1646745) (lf 3473717) (lf 1646745) (lf 1646745)) (node (lf 1417261) (lf 963870386419318838) (lf 1417261) (lf 1417261)) (node (lf 4899528773) (lf 9371927887421373104206) (lf 4899528773) (lf 4899528773)) (node (lf 14899937488) (lf 990899676805562436) (lf 14899937488) (lf 14899937488))) (node (node (lf 12013723795) (lf 3318163) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447573) (lf 9371864818334892130348) (lf 103916265447573) (lf 103916265447573)) (node (lf 61029271347279) (lf 1044912086344032268) (lf 61029271347279) (lf 61029271347279)) (node (lf 1958125) (lf 6936804512115580141582) (lf 1958125) (lf 1958125))) (node (node (lf 10671579275) (lf 11543830572) (lf 10671579275) (lf 10671579275)) (node (lf 33539064422427) (lf 7527109350565335220276) (lf 33539064422427) (lf 33539064422427)) (node (lf 102762974726246480931749908) (lf 1022425977131155478) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023651) (lf 7969822186842263846938) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1204363) (lf 3211535) (lf 8117423179721670639676) (lf 1204363)) (node (lf 8412526040113556504708) (lf 14630821978) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4765294659) (lf 9371927876426256826426) (lf 4765294659) (lf 4765294659)) (node (lf 1810525) (lf 1044926379995193382) (lf 1810525) (lf 1810525))) (node (node (lf 13624369291) (lf 3522875) (lf 13624369291) (lf 13624369291)) (node (lf 15906349229) (lf 927853684028194892) (lf 15906349229) (lf 15906349229)) (node (lf 15638012101) (lf 8486529212276024311894) (lf 15638012101) (lf 15638012101)) (node (lf 130307766132933) (lf 1044959922079203408) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 12147957909) (lf 3342697) (lf 12147957909) (lf 12147957909)) (node (lf 34638307581975) (lf 963869282075574318) (lf 34638307581975) (lf 34638307581975)) (node (lf 8191291231262545068174) (lf 882783598934523918) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7315693645) (lf 8117504219226196017166) (lf 7315693645) (lf 7315693645))) (node (node (lf 10403094669) (lf 139647037456430) (lf 10403094669) (lf 10403094669)) (node (lf 1548349) (lf 9371864822732938641460) (lf 1548349) (lf 1548349)) (node (lf 8117540287063797563540) (lf 846761398985261082) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7852433461) (lf 999900278654697504) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 188423) (lf 3162395) (lf 188423) (lf 188423)) (node (lf 1035927981061849222) (lf 810742501530304556) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 97926681115941660810297348) (lf 8043735284817523802176) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 69825364451415) (lf 855787289937690684) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 9961593089371192508422) (lf 3342663) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1417361) (lf 981902377114878038) (lf 1417361) (lf 1417361)) (node (lf 14698504331) (lf 137999044861978) (lf 14698504331) (lf 14698504331)) (node (lf 108203214782563297027211302) (lf 7010429357724455305228) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 118209782210711) (lf 3219847) (lf 118209782210711) (lf 118209782210711)) (node (lf 135801968320663) (lf 981890277923356718) (lf 135801968320663) (lf 135801968320663)) (node (lf 14027448465) (lf 747678908648046612) (lf 14027448465) (lf 14027448465)) (node (lf 8523735087) (lf 6936804515414115024916) (lf 8523735087) (lf 8523735087))) (node (node (lf 105014032031895) (lf 1144014369970962486) (lf 105014032031895) (lf 105014032031895)) (node (lf 12685107373) (lf 7600896327959819272246) (lf 12685107373) (lf 12685107373)) (node (lf 122610110881991) (lf 91266109194272) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577781943) (lf 999920069864292384) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 598041) (lf 3162407) (lf 598041) (lf 598041)) (node (lf 1908905) (lf 139648580960302) (lf 1908905) (lf 1908905)) (node (lf 56630687948871) (lf 116561923440716) (lf 56630687948871) (lf 56630687948871)) (node (lf 140202699612375) (lf 1044959920737026108) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 9731956877) (lf 3473751) (lf 9731956877) (lf 9731956877)) (node (lf 12550824083) (lf 6862999537914772619308) (lf 12550824083) (lf 12550824083)) (node (lf 112713566560397) (lf 747674510601535500) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638257893) (lf 8117423153333391573004) (lf 15638257893) (lf 15638257893))) (node (node (lf 5973155865) (lf 10604306478) (lf 5973155865) (lf 5973155865)) (node (lf 101717107974313) (lf 1035947767908483118) (lf 101717107974313) (lf 101717107974313)) (node (lf 14698602707) (lf 1022439171136667668) (lf 14698602707) (lf 14698602707)) (node (lf 958563) (lf 828744798566613014) (lf 958563) (lf 958563))) (node (node (lf 158333969637400) (lf 981890280943468608) (lf 158333969637400) (lf 158333969637400)) (node (lf 69823216672815) (lf 113261912113206) (lf 69823216672815) (lf 69823216672815)) (node (lf 9076798001593970114710) (lf 122052435230752) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140203773386943) (lf 8560280132286187012132) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 155659) (lf 3178761) (lf 8117423177522647384120) (lf 155659)) (node (lf 88255274414891845003001860) (lf 1144030862041055237) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362592313) (lf 7822347331036307374138) (lf 4362592313) (lf 4362592313)) (node (lf 12765570287955625000986) (lf 1022418281623388198) (lf 12765570287955625000986) (lf 12765570287955625000986))) (node (node (lf 1006739467) (lf 3522871) (lf 1006739467) (lf 1006739467)) (node (lf 11068532865973856059428) (lf 864793393640243258) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 5436416069) (lf 8043744303011894837332) (lf 5436416069) (lf 5436416069)) (node (lf 811075) (lf 1044942872669610052) (lf 811075) (lf 811075))) (node (node (lf 7748434236364146507923) (lf 3457381) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103915996881045) (lf 9371900847131911159852) (lf 103915996881045) (lf 103915996881045)) (node (lf 100949364644899552838074382) (lf 675618016075104270) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1941675) (lf 7674674275065304383502) (lf 1941675) (lf 1941675))) (node (node (lf 14698111123) (lf 1144008872412823596) (lf 14698111123) (lf 14698111123)) (node (lf 11584834534455803985946) (lf 8043618184630142189620) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 119311307530389) (lf 1022438071759241238) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056403) (lf 855774093314916384) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1597587) (lf 3178773) (lf 8117450202418946539582) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 1035953267681312868) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14161584323) (lf 126456320278586) (lf 14161584323) (lf 14161584323)) (node (lf 6241820749) (lf 882806688678707256) (lf 6241820749) (lf 6241820749))) (node (node (lf 9887797105876965343236) (lf 3359043) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 130304812884109) (lf 1026932875830526028) (lf 130304812884109) (lf 130304812884109)) (node (lf 1663051) (lf 139652339056726) (lf 1663051) (lf 1663051)) (node (lf 134705543946405) (lf 1044959922616074328) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 7822230218758660702340) (lf 3506539) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101717107957911) (lf 837769590141796398) (lf 101717107957911) (lf 101717107957911)) (node (lf 8781650092016033906830) (lf 1022431474152505358) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7315497005) (lf 738671705165398036) (lf 7315497005) (lf 7315497005))) (node (node (lf 14832328845) (lf 918833289090400308) (lf 14832328845) (lf 14832328845)) (node (lf 33539064504365) (lf 116560312827956) (lf 33539064504365) (lf 33539064504365)) (node (lf 9003002018649834291348) (lf 1022424877887946778) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 134705476960436) (lf 936853181466918944) (lf 134705476960436) (lf 134705476960436)))) (node (node (node (lf 1237127) (lf 3211553) (lf 1237127) (lf 1237127)) (node (lf 7046766631) (lf 918828892587393068) (lf 7046766631) (lf 7046766631)) (node (lf 125907840311491) (lf 117660629778496) (lf 125907840311491) (lf 125907840311491)) (node (lf 1576329145188270158) (lf 891816086956720188) (lf 1576329145188270158) (lf 1576329145188270158))) (node (node (lf 711647915559436422) (lf 3408207) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1466419) (lf 14631026778) (lf 1466419) (lf 1466419)) (node (lf 42336231399437) (lf 138001863434308) (lf 42336231399437) (lf 42336231399437)) (node (lf 135805324288167) (lf 882782497342226444) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 7896026205551489900678) (lf 3441021) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076626847213796245654) (lf 1144026463994478638) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14027432081) (lf 846758100450377748) (lf 14027432081) (lf 14027432081)) (node (lf 1958095) (lf 8560117993903508357140) (lf 1958095) (lf 1958095))) (node (node (lf 122608365592731) (lf 927843786880041018) (lf 122608365592731) (lf 122608365592731)) (node (lf 12685058221) (lf 102266795671606) (lf 12685058221) (lf 12685058221)) (node (lf 119311441649815) (lf 103360737280032) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056411) (lf 8560036937906308562980) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1187975) (lf 3309863) (lf 1187975) (lf 1187975)) (node (lf 3959791659) (lf 918833290633904180) (lf 3959791659) (lf 3959791659)) (node (lf 98531217821735768226848774) (lf 119860458373196) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 122609976598687) (lf 1022425979815510078) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 14026940557) (lf 3277145) (lf 14026940557) (lf 14026940557)) (node (lf 31339638464533) (lf 9371756731943835041836) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510062301325) (lf 846753702403866636) (lf 121510062301325) (lf 121510062301325)) (node (lf 15638241449) (lf 6789068429939049660430) (lf 15638241449) (lf 15638241449))) (node (node (lf 12416393365) (lf 102265185689658) (lf 12416393365) (lf 12416393365)) (node (lf 106115288703145) (lf 15301640238) (lf 106115288703145) (lf 106115288703145)) (node (lf 14698569875) (lf 1022401787874983958) (lf 14698569875) (lf 14698569875)) (node (lf 974931) (lf 990874387567869974) (lf 974931) (lf 974931))) (node (node (lf 2617548835) (lf 1144019867529101376) (lf 2617548835) (lf 2617548835)) (node (lf 106115691372703) (lf 9371900852629469298742) (lf 106115691372703) (lf 106115691372703)) (node (lf 1549287205854838808) (lf 1022408385884373028) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 1148555359906676926) (lf 8560118003799113007142) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 1138821) (lf 3293449) (lf 8560172056890246201400) (lf 1138821)) (node (lf 125905692565667) (lf 981902375571374166) (lf 125905692565667) (lf 125905692565667)) (node (lf 4362575905) (lf 7896161328929044070458) (lf 4362575905) (lf 4362575905)) (node (lf 122610379350227) (lf 882796793074057254) (lf 122610379350227) (lf 122610379350227))) (node (node (lf 9597722763) (lf 3277113) (lf 9597722763) (lf 9597722763)) (node (lf 12684992683) (lf 12483543098) (lf 12684992683) (lf 12684992683)) (node (lf 7047094345) (lf 8486484175180238897236) (lf 7047094345) (lf 7047094345)) (node (lf 1859779) (lf 990900776317190214) (lf 1859779) (lf 1859779))) (node (node (lf 10182836929063844724740) (lf 3424615) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9002857885867424759956) (lf 9371927868729675431980) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609573945543) (lf 738668410858405902) (lf 122609573945543) (lf 122609573945543)) (node (lf 1958059) (lf 7231970431693979353102) (lf 1958059) (lf 1958059))) (node (node (lf 102815008776339) (lf 105562042269742) (lf 102815008776339) (lf 102815008776339)) (node (lf 103916399583387) (lf 7527136372163099492404) (lf 103916399583387) (lf 103916399583387)) (node (lf 134705007239381) (lf 84669039378458) (lf 134705007239381) (lf 134705007239381)) (node (lf 1728691) (lf 936839987327189024) (lf 1728691) (lf 1728691)))) (node (node (node (lf 172037) (lf 3293461) (lf 8117459212916736180292) (lf 172037)) (node (lf 88859811120685952352403462) (lf 15436128358) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8338874188302428700867) (lf 8043699256020504772672) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14832853205) (lf 1022431476971077688) (lf 14832853205) (lf 14832853205))) (node (node (lf 13758472331) (lf 3260741) (lf 13758472331) (lf 13758472331)) (node (lf 61027123585063) (lf 963883580558852174) (lf 61027123585063) (lf 61027123585063)) (node (lf 13893214411) (lf 9371981937213971415130) (lf 13893214411) (lf 13893214411)) (node (lf 9003074083391570215076) (lf 1044959923018727518) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 84023517546404981246148614) (lf 3359091) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107859607) (lf 1035927976698888238) (lf 101717107859607) (lf 101717107859607)) (node (lf 12396576851988690042896) (lf 675621314609987604) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 15906676941) (lf 972858889278324756) (lf 15906676941) (lf 15906676941))) (node (node (lf 14832607381) (lf 1144013269854748677) (lf 14832607381) (lf 14832607381)) (node (lf 4362575925) (lf 8486529193584326639668) (lf 4362575925) (lf 4362575925)) (node (lf 52232775720983) (lf 972862188551864346) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523800631) (lf 990899676335603744) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 335879) (lf 3326241) (lf 335879) (lf 335879)) (node (lf 11342766245) (lf 1144008873956327468) (lf 11342766245) (lf 11342766245)) (node (lf 125908377215173) (lf 9371927879724791709760) (lf 125908377215173) (lf 125908377215173)) (node (lf 14967070879) (lf 972880880249536572) (lf 14967070879) (lf 14967070879))) (node (node (lf 927828394254614662) (lf 3260753) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12282405043) (lf 15436333158) (lf 12282405043) (lf 12282405043)) (node (lf 51132727140365) (lf 675616916563476492) (lf 51132727140365) (lf 51132727140365)) (node (lf 9076870068535266394278) (lf 6936804511016068513804) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 2214797335) (lf 3359103) (lf 2214797335) (lf 2214797335)) (node (lf 35737953558581) (lf 1144027563506122798) (lf 35737953558581) (lf 35737953558581)) (node (lf 6107603027) (lf 1022424877485293588) (lf 6107603027) (lf 6107603027)) (node (lf 16040927441) (lf 7674701299961603538964) (lf 16040927441) (lf 16040927441))) (node (node (lf 122608365592719) (lf 1144016568860000314) (lf 122608365592719) (lf 122608365592719)) (node (lf 35738356244527) (lf 8412580088802280210486) (lf 35738356244527) (lf 35738356244527)) (node (lf 122609976533143) (lf 124807723647008) (lf 122609976533143) (lf 122609976533143)) (node (lf 761917) (lf 7674674287159932289060) (lf 761917) (lf 761917)))) (node (node (node (lf 1187973) (lf 3457325) (lf 1187973) (lf 1187973)) (node (lf 3959775267) (lf 1035926880945750068) (lf 3959775267) (lf 3959775267)) (node (lf 118211393151171) (lf 126457528238156) (lf 118211393151171) (lf 118211393151171)) (node (lf 14967087321) (lf 999903577525436478) (lf 14967087321) (lf 14967087321))) (node (node (lf 1812111379) (lf 3391835) (lf 1812111379) (lf 1812111379)) (node (lf 93091568025196665124454420) (lf 7084387488397454164012) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8117504253868195217548) (lf 882782499422896140) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 892971) (lf 8117261024846317568014) (lf 892971) (lf 892971))) (node (node (lf 1269787) (lf 116558836850772) (lf 1269787) (lf 1269787)) (node (lf 864792845495992472) (lf 6863008549512073887796) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 51133264076869) (lf 1022408384944848918) (lf 51133264076869) (lf 51133264076869)) (node (lf 679987) (lf 7010591492808599076886) (lf 679987) (lf 679987))) (node (node (lf 11476967587) (lf 981896878013235276) (lf 11476967587) (lf 11476967587)) (node (lf 140200551866551) (lf 9371927874227233570870) (lf 140200551866551) (lf 140200551866551)) (node (lf 119311441764505) (lf 1022420480512458788) (lf 119311441764505) (lf 119311441764505)) (node (lf 3162371) (lf 8117423167627042734118) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138823) (lf 3244301) (lf 8117504242315940200504) (lf 1138823)) (node (lf 125906229502117) (lf 14362386518) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575613) (lf 8043744288718243676218) (lf 12953575613) (lf 12953575613)) (node (lf 9224371956933029675162) (lf 1022431475763118118) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 10403045515) (lf 3391803) (lf 10403045515) (lf 10403045515)) (node (lf 12684992677) (lf 963875883977457728) (lf 12684992677) (lf 12684992677)) (node (lf 14564270279) (lf 126458065109076) (lf 14564270279) (lf 14564270279)) (node (lf 57731139018789) (lf 1044943972181237830) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 10182981059645284720644) (lf 3211625) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1499191) (lf 9371981911925203976236) (lf 1499191) (lf 1499191)) (node (lf 131405666967695) (lf 828740403405979662) (lf 131405666967695) (lf 131405666967695)) (node (lf 2056363) (lf 8117450176030667472910) (lf 2056363) (lf 2056363))) (node (node (lf 120409073901723) (lf 1089582) (lf 120409073901723) (lf 120409073901723)) (node (lf 9224227824150620029082) (lf 105565196386356) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 134704738771093) (lf 747682207182929946) (lf 134704738771093) (lf 134704738771093)) (node (lf 958549) (lf 891813885987192864) (lf 958549) (lf 958549)))) (node (node (node (lf 1220741) (lf 3227927) (lf 8560226107782356140102) (lf 1220741)) (node (lf 819747502366670982) (lf 17046683653) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 55530505183301) (lf 8043708263219759530048) (lf 55530505183301) (lf 55530505183301)) (node (lf 1810637) (lf 999900278990553144) (lf 1810637) (lf 1810637))) (node (node (lf 7527046280383705464964) (lf 3211591) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12953428137) (lf 963886879093735508) (lf 12953428137) (lf 12953428137)) (node (lf 13893198019) (lf 139653278580836) (lf 13893198019) (lf 13893198019)) (node (lf 65427989127239) (lf 8117206980551277395980) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 118209782161559) (lf 3539315) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015642841239) (lf 927843783054671918) (lf 105015642841239) (lf 105015642841239)) (node (lf 14027448525) (lf 81370504495124) (lf 14027448525) (lf 14027448525)) (node (lf 8523735143) (lf 8117306064141126238228) (lf 8523735143) (lf 8523735143))) (node (node (lf 120958896783508) (lf 837769595309211702) (lf 120958896783508) (lf 120958896783508)) (node (lf 106115557187757) (lf 9371981916323250487348) (lf 106115557187757) (lf 106115557187757)) (node (lf 103367511432038939215151174) (lf 1044919782925426714) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17114783975) (lf 999907975236206624) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 204817) (lf 3195173) (lf 204817) (lf 204817)) (node (lf 1384613) (lf 105563719991342) (lf 1384613) (lf 1384613)) (node (lf 8412670170696942895236) (lf 9371981922920320254016) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 17114587343) (lf 1130524465366270012) (lf 17114587343) (lf 17114587343))) (node (node (lf 5435957263) (lf 3473749) (lf 5435957263) (lf 5435957263)) (node (lf 12550856883) (lf 963864884029014060) (lf 12550856883) (lf 12550856883)) (node (lf 100344827939107644646129676) (lf 76972457984012) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1908841) (lf 8117396131735627300876) (lf 1908841) (lf 1908841))) (node (node (lf 3825410069) (lf 3473791) (lf 3825410069) (lf 3825410069)) (node (lf 11511025036863824265240) (lf 981902372551442478) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14430150867) (lf 972858890016981012) (lf 14430150867) (lf 14430150867)) (node (lf 1941737) (lf 7674737328758622568468) (lf 1941737) (lf 1941737))) (node (node (lf 999903581552459918) (lf 918839886160166976) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 69823350956079) (lf 7822338321638029361206) (lf 69823350956079) (lf 69823350956079)) (node (lf 8191327264458147414166) (lf 118753900298272) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8523735135) (lf 8117423166527531106340) (lf 8523735135) (lf 8523735135)))) (node (node (node (lf 1253521) (lf 3457327) (lf 1253521) (lf 1253521)) (node (lf 11611234443) (lf 864791194616987702) (lf 11611234443) (lf 11611234443)) (node (lf 8486466154191170060422) (lf 9371900865823608832078) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 122060556402896) (lf 1022425980218163268) (lf 122060556402896) (lf 122060556402896))) (node (node (lf 10403094675) (lf 3539291) (lf 10403094675) (lf 10403094675)) (node (lf 103915996995749) (lf 105564659515436) (lf 103915996995749) (lf 103915996995749)) (node (lf 8707854109071898083468) (lf 1022431474018287628) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811083) (lf 990869989521358862) (lf 811083) (lf 811083))) (node (node (lf 1270064574753816586) (lf 1294469) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1531963) (lf 7896026217641687826484) (lf 1531963) (lf 1531963)) (node (lf 102762974726248130400632900) (lf 1022420479572934678) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007267) (lf 8191345243114743496726) (lf 2007267) (lf 2007267))) (node (node (lf 8338730055520019054755) (lf 963883579015348302) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1144019871287689398) (lf 139650191573046) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 14564368537) (lf 1022425978070679588) (lf 14564368537) (lf 14564368537)) (node (lf 3293443) (lf 7305757431078695960632) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 90119) (lf 3514795) (lf 7231979461982978293816) (lf 90119)) (node (lf 55528894341157) (lf 1026937272333533268) (lf 55528894341157) (lf 55528894341157)) (node (lf 35738356260897) (lf 7896125300132025040954) (lf 35738356260897) (lf 35738356260897)) (node (lf 51133398278171) (lf 1044925280483565604) (lf 51133398278171) (lf 51133398278171))) (node (node (lf 1646761) (lf 3408183) (lf 1646761) (lf 1646761)) (node (lf 33538124898341) (lf 981884784928833590) (lf 33538124898341) (lf 33538124898341)) (node (lf 5436416071) (lf 125358150811726) (lf 5436416071) (lf 5436416071)) (node (lf 14765719760) (lf 1022438074846249028) (lf 14765719760) (lf 14765719760))) (node (node (lf 14161207443) (lf 3514795) (lf 14161207443) (lf 14161207443)) (node (lf 101716973625493) (lf 113261241024556) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232238784527) (lf 1044959917515800588) (lf 52232238784527) (lf 52232238784527)) (node (lf 1941731) (lf 7010591488410552565774) (lf 1941731) (lf 1941731))) (node (node (lf 12550660251) (lf 1144008871808172037) (lf 12550660251) (lf 12550660251)) (node (lf 32439015923739) (lf 7600896326860307644468) (lf 32439015923739) (lf 32439015923739)) (node (lf 102762974726248130400518164) (lf 1022431474689376278) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2023635) (lf 8117396139432208695322) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1335435) (lf 3244303) (lf 8191210156016643063868) (lf 1335435)) (node (lf 8412526040113757855876) (lf 14630838362) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 97322144410151951708749891) (lf 8486529196882861523002) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 51133398294605) (lf 1044959919260631078) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 7453250302387237781643) (lf 3350935) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15906218125) (lf 954875281792467020) (lf 15906218125) (lf 15906218125)) (node (lf 14564335817) (lf 125358687682646) (lf 14564335817) (lf 14564335817)) (node (lf 134705812644005) (lf 1022438076188426328) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 14295441557) (lf 3359083) (lf 14295441557) (lf 14295441557)) (node (lf 93696104730989123407855654) (lf 1026919677798285358) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8781587041621250719886) (lf 1022424877082640398) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7315693613) (lf 675621310113693716) (lf 7315693613) (lf 7315693613))) (node (node (lf 12684845205) (lf 819754097288069172) (lf 12684845205) (lf 12684845205)) (node (lf 35738222026805) (lf 113261777895476) (lf 35738222026805) (lf 35738222026805)) (node (lf 9003002018649834406036) (lf 1022420479841370138) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443547861) (lf 936852081955274784) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 319495) (lf 3195163) (lf 319495) (lf 319495)) (node (lf 1384489) (lf 819749700785061932) (lf 1384489) (lf 1384489)) (node (lf 97926681115943860034904068) (lf 116561118134336) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 69825364451407) (lf 1022421581634715708) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 9961593105863934074886) (lf 3375437) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 1581225) (lf 14362591318) (lf 1581225) (lf 1581225)) (node (lf 8043708269824413548682) (lf 138001058127928) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407277777095) (lf 7231790286609372577804) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 6715326495144419672198) (lf 3375485) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 7010591510958326464662) (lf 12885426222) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14027432137) (lf 1022408384810631188) (lf 14027432137) (lf 14027432137)) (node (lf 7449731119) (lf 7010591491709087449108) (lf 7449731119) (lf 7449731119))) (node (node (lf 122606218076311) (lf 864793391962521658) (lf 122606218076311) (lf 122606218076311)) (node (lf 106115557138605) (lf 7822257256844736544822) (lf 106115557138605) (lf 106115557138605)) (node (lf 135804653084887) (lf 124805710135328) (lf 135804653084887) (lf 135804653084887)) (node (lf 16577650871) (lf 1044956066809085984) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 598057) (lf 3211559) (lf 598057) (lf 598057)) (node (lf 15637881001) (lf 819754098831573044) (lf 15637881001) (lf 15637881001)) (node (lf 98530627489893313900199942) (lf 9371900864724097204300) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 122610245099679) (lf 882809987213590590) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 1187983) (lf 3178841) (lf 1187983) (lf 1187983)) (node (lf 1482805) (lf 7084360466799689891884) (lf 1482805) (lf 1482805)) (node (lf 121510062301381) (lf 1022408384273760268) (lf 121510062301381) (lf 121510062301381)) (node (lf 15638257865) (lf 8117450174931155845132) (lf 15638257865) (lf 15638257865))) (node (node (lf 10268893333) (lf 100066162417718) (lf 10268893333) (lf 10268893333)) (node (lf 101717107974297) (lf 14630469678) (lf 101717107974297) (lf 101717107974297)) (node (lf 14430134467) (lf 1044916484390543380) (lf 14430134467) (lf 14430134467)) (node (lf 958547) (lf 855766396733489174) (lf 958547) (lf 958547))) (node (node (lf 158333969637392) (lf 12885991488) (lf 158333969637392) (lf 158333969637392)) (node (lf 106115691405495) (lf 7896161326730020814902) (lf 106115691405495) (lf 106115691405495)) (node (lf 1777753) (lf 124809468690464) (lf 1777753) (lf 1777753)) (node (lf 1148555360443678942) (lf 7010591501604692099110) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 548875) (lf 3211529) (lf 8191210153817619808312) (lf 548875)) (node (lf 99517145063587) (lf 1144030862511161428) (lf 99517145063587) (lf 99517145063587)) (node (lf 4362592289) (lf 8043708259921224646714) (lf 4362592289) (lf 4362592289)) (node (lf 12765570287955624935450) (lf 846767996055027750) (lf 12765570287955624935450) (lf 12765570287955624935450))) (node (node (lf 1812045835) (lf 3178809) (lf 1812045835) (lf 1812045835)) (node (lf 11068532865973856059404) (lf 918836589168787514) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 5973286981) (lf 117661971955796) (lf 5973286981) (lf 5973286981)) (node (lf 811043) (lf 1044959921273897028) (lf 811043) (lf 811043))) (node (node (lf 1220629) (lf 3506533) (lf 1220629) (lf 1220629)) (node (lf 134702322458773) (lf 117659287601196) (lf 134702322458773) (lf 134702322458773)) (node (lf 114912858300615) (lf 693632414584619022) (lf 114912858300615) (lf 114912858300615)) (node (lf 1958115) (lf 8117396132835138928654) (lf 1958115) (lf 1958115))) (node (node (lf 12550627467) (lf 98965106622510) (lf 12550627467) (lf 12550627467)) (node (lf 11584825526706189451290) (lf 8412553066105004310580) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 121510330785989) (lf 1022439171270885398) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056371) (lf 936838887815544864) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1597603) (lf 3195157) (lf 8117504245614475083838) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 15301910628) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13624729795) (lf 139650460008506) (lf 13624729795) (lf 13624729795)) (node (lf 1567303803656110156) (lf 1022424879901212728) (lf 1567303803656110156) (lf 1567303803656110156))) (node (node (lf 9887797121270128132100) (lf 3178821) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8707709974640019669132) (lf 1035940075085283404) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5302231115) (lf 8486529214475047567450) (lf 5302231115) (lf 5302231115)) (node (lf 9003074085041039229124) (lf 999920070199853148) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1237015) (lf 3539307) (lf 1237015) (lf 1237015)) (node (lf 105015777091751) (lf 864791188308672558) (lf 105015777091751) (lf 105015777091751)) (node (lf 1712209) (lf 972855591482097678) (lf 1712209) (lf 1712209)) (node (lf 1941733) (lf 828743699054985236) (lf 1941733) (lf 1941733))) (node (node (lf 14832607387) (lf 1035926879402246196) (lf 14832607387) (lf 14832607387)) (node (lf 4094124085) (lf 9371900851529957670964) (lf 4094124085) (lf 4094124085)) (node (lf 1761367) (lf 891797395259047962) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 990896377800671264) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1368199) (lf 3244321) (lf 1368199) (lf 1368199)) (node (lf 3825541157) (lf 954857689606422572) (lf 3825541157) (lf 3825541157)) (node (lf 125908377182403) (lf 9371909865326282195008) (lf 125908377182403) (lf 125908377182403)) (node (lf 14967070935) (lf 1022425979681292348) (lf 14967070935) (lf 14967070935))) (node (node (lf 7600770206283894702214) (lf 3178833) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3691421747) (lf 1144034162723766362) (lf 3691421747) (lf 3691421747)) (node (lf 51132458688525) (lf 1022395190134030348) (lf 51132458688525) (lf 51132458688525)) (node (lf 128108608413863) (lf 936825693675978764) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7896026205551422750854) (lf 3473789) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653869361651826838) (lf 963883575726948398) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1712329) (lf 1022420479438716948) (lf 1712329) (lf 1712329)) (node (lf 17114718439) (lf 7674692292762348781588) (lf 17114718439) (lf 17114718439))) (node (node (lf 105014031999119) (lf 12483338298) (lf 105014031999119) (lf 105014031999119)) (node (lf 864795044787683500) (lf 9371783759039157452854) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 135804250415255) (lf 124807186710560) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056379) (lf 6936804524210208047140) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1253511) (lf 3326247) (lf 1253511) (lf 1253511)) (node (lf 3154468899) (lf 927840489888661556) (lf 3154468899) (lf 3154468899)) (node (lf 98531217821735768159698950) (lf 9371927886321861476428) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 140202699579551) (lf 1022431477373730878) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 1712273) (lf 3293529) (lf 1712273) (lf 1712273)) (node (lf 33538661720085) (lf 7084369473998944649260) (lf 33538661720085) (lf 33538661720085)) (node (lf 130306155323533) (lf 1022420478901846028) (lf 130306155323533) (lf 130306155323533)) (node (lf 1049465172316979368) (lf 7010429358823966933006) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 14563877013) (lf 105563720556608) (lf 14563877013) (lf 14563877013)) (node (lf 106115288703129) (lf 1144039658134208558) (lf 106115288703129) (lf 106115288703129)) (node (lf 8043744303020015894674) (lf 82470016122902) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 974899) (lf 6789140491931134230550) (lf 974899) (lf 974899))) (node (node (lf 2885984291) (lf 927853682484691020) (lf 2885984291) (lf 2885984291)) (node (lf 140200686117047) (lf 8486466144289054965814) (lf 140200686117047) (lf 140200686117047)) (node (lf 1549287205720621080) (lf 828752498033885220) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 9408965512754617893054) (lf 7231970444888118886438) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1204357) (lf 3326217) (lf 7674737348549831868472) (lf 1204357)) (node (lf 125906229436579) (lf 1026938371845161046) (lf 125906229436579) (lf 125906229436579)) (node (lf 4362543137) (lf 8043735281518988918842) (lf 4362543137) (lf 4362543137)) (node (lf 122610245066907) (lf 1022424878693253158) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 10403029131) (lf 3309881) (lf 10403029131) (lf 10403029131)) (node (lf 11611234445) (lf 1144016570537721914) (lf 11611234445) (lf 11611234445)) (node (lf 7047159881) (lf 119860995244116) (lf 7047159881) (lf 7047159881)) (node (lf 1859747) (lf 1022438074980466758) (lf 1859747) (lf 1859747))) (node (node (lf 10182981044251920580612) (lf 3457383) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9002839869819446395028) (lf 125355869110316) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 131405666967751) (lf 1022407284896333838) (lf 131405666967751) (lf 131405666967751)) (node (lf 1859787) (lf 8117414147233648443406) (lf 1859787) (lf 1859787))) (node (node (lf 120407194820755) (lf 112159246352430) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015911276699) (lf 7600923348458071916596) (lf 105015911276699) (lf 105015911276699)) (node (lf 121510599237781) (lf 124804904779802) (lf 121510599237781) (lf 121510599237781)) (node (lf 9224480056518695862450) (lf 990883183660941344) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 303109) (lf 3326229) (lf 8560181070686570725444) (lf 303109)) (node (lf 100616656707747) (lf 15436144742) (lf 100616656707747) (lf 100616656707747)) (node (lf 1613893) (lf 112163071557696) (lf 1613893) (lf 1613893)) (node (lf 14832853197) (lf 972878681226281016) (lf 14832853197) (lf 14832853197))) (node (node (lf 11611021453) (lf 3293509) (lf 11611021453) (lf 11611021453)) (node (lf 11142328850567594852390) (lf 981897979068366926) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 13758980291) (lf 139652607492186) (lf 13758980291) (lf 13758980291)) (node (lf 1892455) (lf 639588115048153100) (lf 1892455) (lf 1892455))) (node (node (lf 10256777044238889312262) (lf 3391859) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 135802102669479) (lf 12214255662) (lf 135802102669479) (lf 135802102669479)) (node (lf 1513254010252525584) (lf 1022399588717477908) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 15906676909) (lf 990873288056242196) (lf 15906676909) (lf 15906676909))) (node (node (lf 14832607373) (lf 1144013270325116980) (lf 14832607373) (lf 14832607373)) (node (lf 4362575917) (lf 125356405981236) (lf 4362575917) (lf 4362575917)) (node (lf 48934106488855) (lf 990876587061379098) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798679) (lf 1044942872669356064) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 139269) (lf 3359011) (lf 139269) (lf 139269)) (node (lf 1384615) (lf 98966650126382) (lf 1384615) (lf 1384615)) (node (lf 125908377247941) (lf 125357211287616) (lf 125908377247941) (lf 125908377247941)) (node (lf 14967038159) (lf 1022435875286089788) (lf 14967038159) (lf 14967038159))) (node (node (lf 1187857) (lf 3342673) (lf 1187857) (lf 1187857)) (node (lf 12550840499) (lf 1144040759793533030) (lf 12550840499) (lf 12550840499)) (node (lf 51132458639373) (lf 1022399588180606988) (lf 51132458639373) (lf 51132458639373)) (node (lf 8781695141208057757862) (lf 7010591487311040937996) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 3825410071) (lf 3383707) (lf 3825410071) (lf 3825410071)) (node (lf 31339772813353) (lf 981901273039798318) (lf 31339772813353) (lf 31339772813353)) (node (lf 6107619411) (lf 891794096724164628) (lf 6107619411) (lf 6107619411)) (node (lf 1958121) (lf 8117423157731438084116) (lf 1958121) (lf 1958121))) (node (node (lf 855771350710796430) (lf 1144016568389681159) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 69823350956091) (lf 105565330604086) (lf 69823350956091) (lf 69823350956091)) (node (lf 135804653068439) (lf 108858295500832) (lf 135804653068439) (lf 135804653068439)) (node (lf 1711431637323710524) (lf 8117396144929766834212) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 1253509) (lf 3522861) (lf 1253509) (lf 1253509)) (node (lf 3959775243) (lf 12080889908) (lf 3959775243) (lf 3959775243)) (node (lf 127008023109831) (lf 139651667968076) (lf 127008023109831) (lf 127008023109831)) (node (lf 14967087313) (lf 1022439173955239998) (lf 14967087313) (lf 14967087313))) (node (node (lf 5570207763) (lf 3440987) (lf 5570207763) (lf 5570207763)) (node (lf 103916265447603) (lf 7822257251347178405932) (lf 103916265447603) (lf 103916265447603)) (node (lf 8707800064226900869260) (lf 1022424876948422668) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 909411) (lf 828740400520101902) (lf 909411) (lf 909411))) (node (node (lf 50031738707987) (lf 117658348478550) (lf 50031738707987) (lf 50031738707987)) (node (lf 833265998702641304) (lf 7084369478396991160372) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 51133264076821) (lf 828744801452490774) (lf 51133264076821) (lf 51133264076821)) (node (lf 13651122103079349665842) (lf 7969822184643240591382) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 12013838499) (lf 13691297868) (lf 12013838499) (lf 12013838499)) (node (lf 140200551866527) (lf 8486529194683838267446) (lf 140200551866527) (lf 140200551866527)) (node (lf 14564384969) (lf 1022421580024102948) (lf 14564384969) (lf 14564384969)) (node (lf 3195139) (lf 8191345251910836518950) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204359) (lf 3260685) (lf 8191291218610912624696) (lf 1204359)) (node (lf 6641602578041397330052) (lf 14362402902) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953575609) (lf 117660227125306) (lf 12953575609) (lf 12953575609)) (node (lf 9224371956933029609626) (lf 1022435873809694758) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 11476787339) (lf 3440955) (lf 11476787339) (lf 11476787339)) (node (lf 11611185293) (lf 1035933478015516736) (lf 11611185293) (lf 11611185293)) (node (lf 15638012103) (lf 9371981933915436531796) (lf 15638012103) (lf 15638012103)) (node (lf 107598678076773038304280644) (lf 1044959921408114758) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 10268876947) (lf 3228009) (lf 10268876947) (lf 10268876947)) (node (lf 34638441930791) (lf 139649520484396) (lf 34638441930791) (lf 34638441930791)) (node (lf 122609439695047) (lf 846754801915494414) (lf 122609439695047) (lf 122609439695047)) (node (lf 1663147) (lf 8560172033800502018062) (lf 1663147) (lf 1663147))) (node (node (lf 120409073868947) (lf 376839) (lf 120409073868947) (lf 120409073868947)) (node (lf 9224227824150619963546) (lf 9371810779537410097204) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 121510330671253) (lf 1022408385213284378) (lf 121510330671253) (lf 121510330671253)) (node (lf 958517) (lf 936849882931986464) (lf 958517) (lf 958517)))) (node (node (node (lf 1351813) (lf 3277079) (lf 1351813) (lf 1351813)) (node (lf 1035920284480454790) (lf 17046741118) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 55531042086981) (lf 113262583201856) (lf 55531042086981) (lf 55531042086981)) (node (lf 14832804045) (lf 1022439173552586808) (lf 14832804045) (lf 14832804045))) (node (node (lf 1171471) (lf 3227975) (lf 1171471) (lf 1171471)) (node (lf 1417385) (lf 981901277603250260) (lf 1417385) (lf 1417385)) (node (lf 14698537163) (lf 139653412798566) (lf 14698537163) (lf 14698537163)) (node (lf 57731273252903) (lf 6051198665889813790732) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 100615985488019) (lf 3252619) (lf 100615985488019) (lf 100615985488019)) (node (lf 100617327796375) (lf 954865381221548078) (lf 100617327796375) (lf 100617327796375)) (node (lf 14027448525) (lf 124804502126612) (lf 14027448525) (lf 14027448525)) (node (lf 7449927759) (lf 8560027921910960783380) (lf 7449927759) (lf 7449927759))) (node (node (lf 120958896783500) (lf 864791192939266102) (lf 120958896783500) (lf 120958896783500)) (node (lf 12953559227) (lf 139650057355316) (lf 12953559227) (lf 12953559227)) (node (lf 122610110882003) (lf 1044959918455324698) (lf 122610110882003) (lf 122610110882003)) (node (lf 17114783959) (lf 1044943972181000224) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 335889) (lf 3227941) (lf 335889) (lf 335889)) (node (lf 12416524453) (lf 112160789856302) (lf 12416524453) (lf 12416524453)) (node (lf 8412670172895966150788) (lf 139650862661696) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 14966972575) (lf 999902478013808700) (lf 14966972575) (lf 14966972575))) (node (node (lf 2214731789) (lf 3490133) (lf 2214731789) (lf 2214731789)) (node (lf 12282388643) (lf 11543101484) (lf 12282388643) (lf 12282388643)) (node (lf 100344827939109294114897932) (lf 124803965255692) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13282128667113555558440) (lf 8191183108030599725068) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 5972893717) (lf 3506559) (lf 5972893717) (lf 5972893717)) (node (lf 11511056563710617518104) (lf 1035945568885194798) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 14698586323) (lf 1022435872601735188) (lf 14698586323) (lf 14698586323)) (node (lf 1941713) (lf 8117504222524730900500) (lf 1941713) (lf 1941713))) (node (node (lf 999903581552427150) (lf 927847085414924352) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 34638576148527) (lf 112162400469046) (lf 34638576148527) (lf 34638576148527)) (node (lf 9076798002144061571222) (lf 124809065988128) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8523604031) (lf 8560145024297365651492) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 1384593) (lf 3522863) (lf 1384593) (lf 1384593)) (node (lf 12550758563) (lf 918834390145531958) (lf 12550758563) (lf 12550758563)) (node (lf 8486466157489772093574) (lf 8043744299713359953998) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 122060556402896) (lf 1022431477776384068) (lf 122060556402896) (lf 122060556402896))) (node (node (lf 12013707411) (lf 3342685) (lf 12013707411) (lf 12013707411)) (node (lf 103915996995733) (lf 9371810775139363586092) (lf 103915996995733) (lf 103915996995733)) (node (lf 1695823) (lf 972854491970469900) (lf 1695823) (lf 1695823)) (node (lf 811051) (lf 6789140487533087719438) (lf 811051) (lf 811051))) (node (node (lf 1270064576834265106) (lf 1294471) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 34638710399027) (lf 8043600170231632674868) (lf 34638710399027) (lf 34638710399027)) (node (lf 102762089264516544363790356) (lf 882787996981035030) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2007251) (lf 936833390257373210) (lf 2007251) (lf 2007251))) (node (node (lf 1351717) (lf 981897977524863054) (lf 1351717) (lf 1351717)) (node (lf 1144019871287689374) (lf 7527136375461634375738) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 977398781112287384) (lf 1022431475628900388) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3326211) (lf 7674692312553558081592) (lf 3326211) (lf 3326211)))))))
set_option maxRecDepth 524288 in
private def p34010 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb2a87dc265059541c62f1871521f5178e83885e3177e43ee32090e58f9e434e53b83f70fd941c68698bb10bc62efc32087cf0e261d4c5d38643176629dc0ce83f720e20e8a869ca770bc62efc3df86410f9e0fdc3f548038f8e05141a845e394ee1f3c87d880321a517762f187870bb9200e4d989b105c60b9440190e522022ecc3238ba690071f3c4018ba720aa29da401ca77030e1e544018bb105ca0b8c32089b31362441401884750a86441e3a68522a20b190487d8a7701960772881c74d0e41200e32087cf0c8a200c3118bb2a203130425e8030900719144018bb28d8b1a2c36250ff8d261d4423b87c30db5435625a90d4a1cb130c262871f0f9e26cc4d890e500620b941d190f921fb2efc87dca7707d242fa87cc3f714ed43d63df87e68ccb096c12a86b085771a4c34b823e847b0aec386827f050242fc47d8665136626c41df90f50ec6095c164823f047a1b9c1f3808921ef0dac21150f589fe26cc4d885510a92034405e8a7707d2061c0ee8677037d43ce0c38a76924f202c4938702857743cc15d487b8e060adc494894b10f543ce1df90bea1e31c0c4a38957124d43661df8b9ca09f095c16542bb97661d0c259864711f62bac3e7822913661fc45ce90d921e22eec39587b121e62edc827839b07a22ca413582baa09f1a443c082dd209e422412d86b0a1e71f3c33290ef073e0e6c0ba879321e61c8286cc7cf0fe22e74398872f17462edc31590ef21b20e7c0ba860ea1e31a4c3e78bb30966191c3a188fb15d61fc45ce84ff0cca26c439090f102ea02948798bb70dca1d8c2a48257098e00bc215821f0d6543ce3e789b3136243bc1cd81fb05ca43845d1862b21b2183a878c7cf074207ec16e90aaa1b31c9c34488f9100a24ac86c50ef87d229da47dc2c3217d201e40388faa1db17f404450eb81760aba874c94b11e9439e26290e2a1cb02940cf90e3898600c2870c4bb096e00c2839d07311e9437e0528433021600c286ec91512b5436e34a86970061232649988c8a1b31c0c1358b28a1af06540cc80309fa3094c1288fd0a1ab1ce484c50d3830e0e8a868c6910e6e4262864c7c7028a0d2a82ac6410c8e19245d98bb1033a415243fc3e31651199612b866485771a2c3818929100221ec489895905761b1428487e09013202443f491592822452863c271056d199659486650e962efa1bac3750e0542ee23286c491cb245c49988e48ccb19945d990bb0c8e431a85dd0bb218f1d345d350c18e2a1c441f3839aa17719945d984b3217607ec39d822913661d245dd82430d161ec48608aeb04d6431c8648b91077e2e741ee887ca19f183c866c70311f2432e499892aa19309ac1f187e112b22004494872b0e05431e135873b218e2e441f1887d8fc22574402887d056d431e38a871107360fcc53b50c18e922eec3d8873b0e2a1c4486082c3173a0f743f0895d100a29dc43e82b704e22e44862c3f3073543061e590bf8fe22e72332c6650e922eea85ec2d30711200e0ce8a768d6f09c416983908ccb42ec35b88030f5e1ee43d887b717022efc5d886650e22159486086650e2215943a9802f136611ec24e90bd0bbd200e35b90bb005e26cc40186410e961d341218bbf174e19245d88a770f8e15940a290bf0bbe127423d50c38aa616f2860c5e5217b0d043f548038d6e1a2c85d81fb0e7608a44d9874b0e9a2ca41218bbf174e42f43f0895b10062454362846308ca2ec453b90bf8aca1f1c33381450bc942f638a871107a20f8c53b8b91033a0e8a85dc9b30e9208fa85cc8f312ae251a85bc93310f942d607d812ca167013c11e50b186be01a444a88139262204a857c42908f51b2602786c9047d42b6020809b09ca02f218dc03f04aa07cc111431186221e0418d50ab809e095c11e50a982b603d408a81e5214f20bc852c945109906062b2861c82ff0604006817e81ff040407f8796a1470b5c1cd50a1828e1f1c0a445c785aa0d2a2dfc5bf0b8e1e5a84fc03d02da022284ec6cf093e42427dfc1f30442087c3d483149f6f07cc1104fb19f623efc2428fb69f63122c2488fb08a3f147c2178478a13707e414150998f9e09ec390509782e212ac84a5091809e424284ac04f04b20222849c6190e414246120802f08f9423e028849f0111423634987cb0f7a1e5a845c7730ede1c0c36189291296244a42ec94510b9422612a804f03e60902843c04f04ae090a45dc943117542162a38088a1071984340508184f60abc0d683a0a0ff12a4044507d8f3a1ecc2a9889ba0f61f5c4a3880b113624d41c486ff0eed41ee37886f50eee0e2483cc9391282227a83bc3e920dd41863e6865120c1066e4658703100e24b20cbc197033600c283ac957113541ce4008958a0e31e543115043a086188a837c7cf04f60ef41cf50598d121e8c3939058a0db05142ef506b85ae0c62834c8f30aaa10fc40588d90af91abe34886aea0cf07fc1465065825606f2454c8091151418e22680308cc71f342b2866320c312fc30d505f8d22115c35a505d92b222764a5889ca0b70b441c45059840e1a8a82bc27b073d41562b28622a0a71c0c4ac8375929624a21b9c37501060dca828c7cb07e21fb2827c2dd05c60902826c5550c52182a825c95712a941260958314a08f18843ca83a0a08b1884821c56b0ada00c2820c7c10fdd40fe138826d15bd) (ReplayFast.packedGroup 6 0x1aca35ac6910d69409e3e690268577013c15d51a38f96468a3fac7f50025468e32e87e6a34313fc29c519f819a027c8cec0a10e41466e23e869508621e5a8ccc719050209fc3cb91978ace15a401851958e3246528a2c15f2289465638b80a721b5464e1a481d3069946462888653098d463e0168025098d463621984c7004a15ba8c5c1c1037a025c05e51898a1e10bc23d51878142033a8c2c727040e0a32401c2dd07e6200a8c1c0510bb941b632d906ca30312742518434a2ff1d3425a8528a2fb45ec0158103047e0d427d6ceef1eaa140c7a94fab9f563be42818faca2f7013402783509f9f1a2c3a087b904561b0a440c79b0e461a244848881128e1a8c17a857b0fad3f2e7e78f7106463f2a442c88510eb24cc43a5179807601042a484fca2ef12cc8264fc98e9a150c295488d87b20b3c1aa86890e821ee41158fc9064e1b7444686c31156246282dc27120b50a5614a8720a2eb0fd47f451738aae191430645c18b821e5a439c20710e545c613883df0711459e85d9166a2b700ec01f915aa2df18ec2d5516d807a00fc16b83c30631411e13683a9208d45ae1e48310a2d30f3416548738f461a24393826b07661a84146890b128221ca8b3c2cf06aa0c9a8b2d0b71141458e31d85a4a0f341e43bb487992ae21e28b0c2071be9457e1248e26a27744ec034515d80d244ec058515b84f645661e282ae9fdb15243b14fe98e961fa27e4c03f00823f247f6869d1fd1455e3a486d4a2ab19bc88451538e9a150c3b151518abe18d42d5490d926624328a7c65f0d09031602180c48d831cf43604811927e2044034514d91ae078c4538854a22714e48898068a24301a48908208a297242c4a0894ca29305a4044514791ce20e64a188389297245c47c4937929624dc3bb4af597062bd41d78ae697070ec41dc8b82a25f078c897883ca28b00e42bc913f022e44e6474882f928a20ba475c8eb127e44e28a1caed22830ebc57d513f891e17ba89ec069015644ee892880ea273213c0f5513781e604ca852c16b028d206e852881a911325044444939928224e43bb5135927e23aa899c84b1047250c411513191d644be49f884ea25b245c450512b80d2204449f9129909e078a472c7b70b7a2394360512791a244964a2881a971f0ed41d58b8ea2470f7c5b7512190ba203a88bc5ef102701a440988eca227204449f88d2a1fb0b14044485f927e217a87cc7cb0f9e0ffa877c0e90111439e0b88088a1cb0b2416380888b5b09b41d8838c8b4b16943bf85aca0af061c1e29056a1b30b9417190e0914b229445588fca1a71f2c3de874f0fd123ee47d87e891c7250447150cb81de022285ec8ab114942ee44589179266245a828c66120a1420638190cb1141231e1f090bc89bf1a2448488c70d460a2c26f506fa0ea251a823c3d32179411686d8720a0631a2c85d50278e2e1e443104e7588ca1b0247ac44b006108f611e8b289017098c1bd48018a7e149a2f1c4b509e5142e2528088847b29dc28587450bc639d45c087b50fc2256440088f5101608f27fbc7cf12520e8482382e305ca439a11ec23d0bc6197c32a865b174e2ecc5d884b312ab155c305480b8bc6142c3a28e7517021ed43f08955101621c43f88b9d077e1fc45ce83e90faa18943e787d3030e06fc837839f01522bac134828e908b250c4224ff390a23fae409806892531f3c4944e75856242fa494c71f04fe0a048224893909e201649f88928a170f741f28b9d170229dc158c3bf222108f611e871505622efc3f88b9d1652201428583e5170229dc1df90c4900b0ac487e450b85622efc59488050bc63fac81842b18e9608f68728bbf100a43645d985e316521d1473a8feb1d5e40c4341852f0a92150c5d18ba709621ca411e8ff705620acc381850b1252252c4664feb8f9e43e45ce85e30faa0efc88990269ceb439487e492b91de225e4828896900b1f3c495880521a62efa402c805217d24ae4028b9d0e964482479c7310ec520161df90d91766178c4798aeb0e563fac5df87f1173a43bc7f988f9100a24ac31e8ba309622ca43a2826b222639d43814ff38bc6436488b8bb29fd7178c3e7874b22122ca43f687bd0f820fac5dd8b81173a08ac1db90871fe523ee3c4839a91e71ccc2f190d91766445c31288f31016251c31e8ba30e5218ec5d6879d11f62efc59487d70f9e0b0c8848b9d0f121ef43e0841321022eec8448b8106e608ac7f5511f92561c0a884c74b0fcd43660c990d8a1f31fc488450d98f9e436426286330c3d43663e789b31362438c88f83a121b226c44d990e30f9e447c1d187f121f22efa890c7f1177d447e3e7871f04fe410a871c7cf0f2a0b8c17290e30c4544763e7861d0f2a0e8a88dc79d175925264008948a2330b7486451178c7618f45d68ba3222b12c4826511387ca29dc5c09111830e41c2887c7810f2a169a886c95711e5442e3e7828103420e82884cbbf220b1d2c3f650f38206053a862c7cf05ba4312838c7cf05ba0fcc1ce50558ac2158c01845e3a20a178c8388bbf050209fc38f87150c821f3c4d989b114ee0fa482a8ba722122ecc3228bb121e6076c0a0803108ea150c29151098f9e067482151058bc60a0413f871f0c821f3c4d989b1220a2ecc0c99042a20b178c13d9071177e1c7c38a870d0c82191c5d38a770a861d8c29482650192)) (q (ReplayFast.packedGroup 6 0xf24824525381be02c2922c3f505ba1f0492287e88c1b15543065251887e1a8a927c21d063149361e19232a44704ac911450d89661d1c286524ba2021c828e7c7a9239d49262018422a48f46641d041a187d60efc3f587ed0f120682903c751240d1bf637e860aa46f1e7c3959236a48b1c541d181af0735490e04a8030a483038c0f5523f8e521f5a91ec729239148ee0b38146a473087435850bba1760c9a91bc3b90fad48d634587b9127148ce16b839c97071d1c5c152318f5604ac2d4522f85020e7a916c857128d3fce7f981e087170b4c1c5522b82d60532822c2590485068638a839a833f06840cf8399208948a63d5812b0b4d489e2d385a50f4e116a912c55d0b4d488e3d58314a4430b5c18a51db878a476a90fc10f0371487610e921b8e6e1ad290cc5530af9485e13d839aa42b12e431b8620a4270b5c3cb521184f6428a907c27f241b0a0482a51ad897246b2905c53d241318c4341520788ee148a902c3bb2145480e2168458a4031ef43a787e6a3ff05d41d151fd8e7202ec27c51fb8f4a24e28fcc8ab11a547de31d8686a3eb064c7fb51f383ee087a8f8c193077e3fda8f7c4b90c62064c31051ed885211e247ac12b05b223d42d551eb8e9e1ef424e84ab0da547a62ae85a2a3cf096c85951e582da0dc28f1c441117201a28f0c93f0a4d114e39a84530d5d477e4ac90e92361474621f91d0a3bb027406651db84f60e828ecc3c30741238e31d85a68b7b16f447188f6a3af093440851d5a392183a8e9c2d1071541b6392906ca3a3189c8aa9114a39f087418951cd92b243a488a51cb8c721a1a8e4d0b90fad471e39587d6a38b18f434351c3805203328e0c7f7104946fe31c84570aba17c43d385a2a37b027406751bb8d3e15f48dcc8df121d46de39a87a708ae1aba8dac0e901a546ce3a990f4a363155c31591af8962182a8d6c6310c35468e3a991a2a33f1c4c3f3517d929e1f5a8bac25d044d45762aa82c18966182a15ec2c1057a02228aac57d226f236c47b511f900e4132875c103028d42c632785650c3541b621f869ea0871c8c3eb4fbf8ea61f9a73ac0e701a52e0e135890a8a4b1c4c2924963885211f24abc5930bfd25161ba89129287058485849418066457226fc72709bd24fe025919e927b0b848be48e58d16239249dc7cd208524d601f8fbe92671edc73a48fb8f9623ea498c7c720d924be1db8b82925b1f2c8ba4925808a44da360c68b0d8124863e59154923f1ce487546b787be1ada34fc6890d3d045601a8114841700dc105420d806e0832104c0370411110e01c8442888300e4220444580721112057c033015d02ae01980aa815b00cc05640b1806602c209ac045026904ce0228132826f011409b4131808a04c208cc0350231030e02180c2818f010c063422f808e08ba118c047046108b6023822c846b011c11a411d806a0472223c039088d08ce0238232823700d408d4117806a045a234c04908d111ae024846a88cf0124233446f809211ba236c04908d91b0e34586c290af255c42b442792ae109a40ac95710291fee49887fa916b24c445a486b926221aa430c93110c1207e498881e920f24c44904829926220a246ac93111a9230649888c08ff324fc3fc48bf927e247a459c93f116521a649f8868907b24fc41e4831927e20c2455c93f117d21de455887691bf241c46f48cb920e232a485c933223d07c649981f09107250444148db9282236a47fc9411215229e45388fe9173229c45c4923914e2492478c8a711e1235e45388d6918b229c4624905920a248a436c90510d9218e4828862920324144b147f7928a1fda458c9451161211e4a288468feb250c3fa48ad92862402432c94310c91dde49e877690b324ec3bb4857926a1dda381c92f0e05205e4968702884f22b421341f190b207c240ac85703e101a640b8068901f2054034480d901e01a23ffc80d00d1004e3ff80128ff71fec00947fd8ffa004a3fcc7f900251fde3fb8012a35710fc39287a109ba02a415791a983fe1a8a8d3c9610fc11a8634486a08d471a24351518980a246228c3c04b230d460634a9180a14b01348524fe98f963fa28abc69322ad45fe29f917ea2f31cc48bc50578f9e415a882c7cb220944263e59108a1eb1f2c87a50a1809a4282364c2570d91469612a90b2a1830b7486046658d22199285ac03d216942be02890aea1e7013487941818f9a0602851c7cf2145147e028851e9f6f09547db509d84b6427211fc04f047d09060278240848b013c122447d80a211f2240c051090111ee028847a88f3014423c447f80a211fa3f5c7cb0fd51fa63e587e88fdb1f2c3f647e78f961f9a3f7c7cb0fdd41063e590408487013c1214221807e088230fc7cd0c3d18763e6861c87471f3c1d146238f9a188a30dc7cd0c3518863e6862083fb1a5c0fe44358d2a10d2068c04b01a1035602580d48db71a4c36d4149809a05220a5c04d0295053e026814e829b01340a640d38096034a066c04b0199033e02580ce817b00ec05e412d807a04b20a3c04d028d1ac634886b08db31a4c36c46d78d261b5a36ac6930da91b4e34986d2843f00fc10f4227807e089a111c03f0445089601f822488b7010422d44598082116222fc04108bd1176020845c88c30104230439b8f9e0e6a1cec7cf07390e7e3e7839e87431f3c1d046b38d22) (ReplayFast.packedGroup 6 0x4f6e0aa80f9225e04c29ecc0f502be15dc89cc117227217a29ebc5d1020e0522852c10321494f5601380cca7a709240f6820ca7a3099c12f86b0a583054c07992c0a79f01f404085fe813f027c06853cd83c6429c08b53cb893214848f6507f81de41fa2cfc039091e3faa273c4a109ce167c22c53c9813a436a9e2c71927894f1e026804f2551352e9d58df11c560bbc6a54d2d81b634b29e2d3ad055d4f0e69f815f1bbd4f0645d8468a77f134c07080b0a77b0bac0ae8114a777054c9d4c0f302614e969d28e8f091a3a928afd3a922be38229dcc2ef2501357e0b1815b1abd4ede4198116a76b039404a80cca76700fc01d82aea763037c9d7c08f01554eb63488697254d4eae9d58d4f05d2350a9d5c2eb05da37d2949c37325260de29d4c251049a37b29d3c039006e37ea9d2c495092239fa890c1ed224133f606f80e319f94b2641792c8a7470c1c9b953a1812a03422e2c49d0b894e7e41f8132a28b03d48a2539d921622841c7539b9192136a9ccc07f00fa0dea9cbc085010e0dea9cacd510af239a29c9c6051b19451e09991470bd12e665cc8b9b087e2e529c8c0df011e02ac9c7c81b03c54e36348869304ce1bbc042837aa6e71a4434b93729b4738d471784d319d534ee6d18d9b05da34ea9c5c69d1ba94e260aa8132a70f22d441f5385809201146c253838f0a1e4434986950bc2177c28a847aa70312ac37751bb8e4a10fc8dd537f9baa15e46ef537d8a36033a9bdc905101d171634986950b8a11f28b3c7b907b23f3c1159166a6f3128422d5377864635c29b3c03d26cd4dd67048d6905da390a9b9c25f04454dc63d1869d05e14dbe6e58dc305da34fa9b6ce9b1d5216dc6c7536b84ae08fa9b4c43f08ca39f29b3c0fd012e436a9b2c4651d3d06360c8818d006141063a98671208148e63d492389257029408481a29027204c2f445eb86be24ac2f55363918223b29b0c7370d5d4d7e0b585cd02954d760b585cd26b712742ff5359885211729abc5d30bb21e5a9aac84d105e04529a9c259048142d60b390b4a6a307cc10f534f85c609fc1cd51e78db6479c369534d8d6a0984357534b8e6a113435a53498e720aba9a3c0eb01de13da9a2c1930c6e3fda9a1c75f0eb21c829a0c4b90c62187a871c79521c524ee38f827f050224ea99fc5570c254cf61fa9040a63b10fc98e533b84be089a99cc0ef0ec548f68d8862b24793fb63988fec92671a2c49953378f2a185430b89290745438e31184c521c54cd623b87c30bb54cce30b8ff6a4cb1f3c93252ad84f209f4956505f8f4e417a998c64f03014cbe12e82caa65b193c8d640ff85b603fc18c532b81de0b2a994c2dd07354c9e37287490ec54c962fc8684a6471d2c87a485992162162990c65d24014c7e48688f8a63b1a7c26c931b9196243a98cc6530fcd4c5e1308226a62b1194472531385aa1e5a988c26d071148363ca92fd241a0e822f1c53d0bc54c3e3c48312a61b0b6c0908314a617157c31a9228a35310dc8d452398e6e48e2984c14907f2052a96ad2d508b108b6159822ca60f0bb4104530582964c0e08381050f2d4c0623392ff918a20aa27ec16b0b9a052227ac4fd0e1613d28a6c0e3229a14d297ec2e304fe0e8297dc35b112e20d297cc6bf045d4bde39b86b0a5eb20e409852f3806603843ff46a58d4a13a422d475b8e1a1c7c27c47558eb61d5439052f1882a07aa475c06700c6017c47585e8a5df0c1c09652ed89561bbc35a872f0ddd4bae3d486b48a57231442145258a4a14aa5e7c3dd07aa0f645e752e9810e02141bc52e7893e11fa972c7050e2613e2971c8b9106d0d3e27184ef0e410d1e1a78789068d4b860af80f30b6e04d296fc58b0b321e5a96ec91710b14b6e16c82df06ed4b66072929ea5af10a422c85f123d94b5629e8478a5a71aa422e52d182121e5a967c0e90a320342966c1f704454b2e3538222a593045400680aaa58f0ce4196879690bf217c40e80aaa58b03d408b52c38a2a175423c52c1924a4afe41d882f022d4af62a4845aa577003405652b9841a4ade11892b590ca216a959c86310694ac64328230a55f0c8c0f68230a55702349554825a24a209293ec11524fa04ca956c2db00614aae0628825224a02b2067c09501ca033a954c7930f0a0d32953c25d04454a9612f82208a17010428552a38926038c88952a18d52118294fc09501794a7631e91fca5372bf41d88c00a5330b4c44d529781f204c294ac16d060a0dea41ec093018914de41e81308a6714cc0308536a52705b418c5291863a0de2947c577022d4a3607390f9127d4a2e431880ea5130cc40a646e3901e24143714c998aae154c64c5287876e0eac57c5285977e1e94650528384e20ae24b1c49912c54a060f6820895eb0a7c1104ae581ce0b2a497caf5125e0eac1da8ae4a4ff045493ec82f107549ee3a287e0a4f3220c1795277859e48d293ac79d247d49ce16e83e7073949c61f583bf24dd471e3ce91c6a4df0e741cf87890e2a1fa2928c72524a149b625884dca4d7040c0a4432986aa0b3c194526984f60f141cd52678f820fd43f4526585ba1e5a43ec74510f9498e16e83e7073549863a887c308ee1b4a92fc2070f461a8292ec7010721496e1df8422a4b31dbc3f05257875e416a90bc3e706c60eec21143bd877a485a92ac2df047d41261b182d50f56))) (q (q (ReplayFast.packedGroup 6 0x1954a7bc63329ed53e6399863d0a9202ec48f84f904264382a7bd4f3031a187430f856d29eb131401854f38ad6130c30d54f1a5260c4aa77c03100a2535aa76c02f0862535aa75c21303f953a60c394e785ae476a8d4c54901761d6c27a91a9123d42162a5908487670ecc1359184a9cb499c38a9328a9c7127c23c54e18a7a12d494e54df8c6647d2996c56526594a9e9539348a3ab12c431591d4a9bb153c865531185a20eb498846c58d161b12a00c15b280117ae0b285eaa48f1f3c923419f8f9e067aa51c15b29454a8625392a0a7cb058c9f253df849a4f7a185c16d06154f360ad93cca5ab126c96a52a382c64a8a8ccc7cf2331466e028919a84fb0f3413e54ad892e52b2a52c0d9294948663ce9218a85f03e4a17538789124e1a999c15503c54bb613392ec8c2b185499952d789424b5a8e8c7a123a142a601a90a8926b095449a54d985a65362a6bc74f29ad110624b8440a9530574a5453e782ba4f9aa2cc0dd28b14fde06e93f6a7fb03749fe53f389224fca9f4c15927d14ee612493b8a9b705549c854c782b6045a955c0d925554be612692f8a60f093c98353258cb64c92905c6512415109e346842683e31a3c0f848158d1e20524abc4a312ad52e60b594c6a88f0984a2354af8a3652e2965c261295d1a9625486a48d8f127c36344e9894213a2277c2612595039607284ee8667059c19953ff894a4ffaa21c25b28854a061249280a78b1c1c9e252ef82da4bba499c73f12654c9e3979326a587126c9614af584ba2bd2944c169251124960a989248d831ec436049218f7e2482496c7c11259027e073809ea6b312649ac53a181ca4e82820c3f9208148763d4921ca3db12648f65189893646228d2c1f3234942be24c90ae9f6f00fc7db54d984da0f841c454d78f7a479a994c3f52651525616d9494a697438486c818b074144e60af913888a71bac229427d8f52087448f934b04fa09e401882db02420c62a6ac7c12211534ea1b86d2a9a30fac47d54cfa0e61f82a66c7c50db5439e13190e6a997116c01480bca993097410f54c78b9e052a443c937110e0c9aa30c45928c21172a62c4a70bfd530e48388eca983126c28a847ea88f1294a2354bf8b2216843cb54bd838647729b1d3630bd152ee0438081053e2bd401380bc8db31f0c36c54b983a246d2a5bc1ed0415467607380d1013e4672a5ac0e90a3652ce0e591bca9631c2c29454af8d52088a947c0f502be4a3aa56c25302ca2042220c1650bdd002e01c88b31022002c22054ab81ce4772a54c2ed0239529e40d81eaa94b135c95554a38af64f32a50c41703d5527e4318852a93b008c22d549b81d20342a33c0ed28cd41fe132907ea93302940518720a92f1e9ca3446c78d8e145c23d46658cca08faa4ac2d9006113a627486ab08b5524e017822089cf10a427354918e9a12d43988720a91f1ca4258862b09b152363df8fe8a4271f3c909548ba3b64264a44c18f0316436a8bfc73122fe521e073893ea43318b490c5485895e1362567c6950d261e443c285db1593126c23d4abb95922aec3218ace818f036c427882703d20f740635483904620e4062800d026152063b58702a8ff0fcc926547d842a07f2a3dc6950d2211722e3c3630b8d51e63c0834aa8ef1cc413287610a1613ca9d4c0f3275151d624684250a02504aa39d0a127ae1e5aa38c1690662051aa37c8ed0bd951b622c94370856148aa35c75123cd51a639786b0a8cf13ac05e52d182164b42a32c4d528c70234a31505f8e6a417aa31c0d90159518639a86b085330a6439054318a0250c2a2fc039091a3faaa2ec01f002e05bc2538088a8b71274044545981264fdaa2bd38f01594df60e8937ca8ab126c28c8478a8a72314034545190a2078aa27c08f2869513642581e2a89714ac23554498f8a1bba9c3c579084a4b849c38444a88f1aa4377544582e20dda9f7c46b27de1112a21c6cf04814d569aa81e2a883212c0f5543f894a1172a1ec49f08f94d8610f9361044550ee0b89439895617faa1bc42909321162a1ac0e109a602b2a19c08f015950660ad9418a863121c233542f82aa44bc099542d84ce0222a15c6352853157c3105427912e21029d4c153257e4ea2a12c7c10fd1508e046942181b20312a0fd3030291507619e83430f2d506e24e8478a83303cc9e65417838649aaa0ac425282716ec233433381f6073c0a4432b86660cac3cb54118abe1872a07c26706f50c2600a801d01110be618482f90f2d503624385010a69500e0e39402a5934494964540b8856116a362c93712261b12418c8d311a220c489292bb0229502613386ee861704b417d830b0f2d4a86130804101da13ac9ff92a1004643b2a03c15b2589501604c809b0e41500e2e4926aa80300d40f5884d109e20bc4088009022d4ffe354845aa7fb141c06253fb81c6037477b52d3894a4b4a9fcc2b301854d4612a9350a7ef140c06253f580fe021c05e802908b14fce21286bf08d14a7e0e491dca4d705ac93544ef89de4a7a28ec5130a3a1c829f8c485084a119c22093ef916222f28d9c3a707aa416a335c66b23654fb63979152a7d7071c93553e98b6e04ca271c0ed09c6026c05e53e781ea0bb408a53e58aee44c60f191310bd14f8e353831aa7c305ac2e48148a7bf011c24586bf101e21b411853dd805e00ac22e80850259) (ReplayFast.packedGroup 6 0x1a2c96e8fcea64b196c99286852c7f17dc87244738dce1f0c3a484730da558f631e963b8a921a0ab1cc7432c3958de85a81d8ac6b18cc9d94141830605040ed5633824a05cab16c0b5097613e239ac73521c258b401856318f86177ab17c1670295583631981890caa5832b16c44d09e5589e13d82caaa431cbc3d49520a2ff09c48374ff78e9a45fa00fc1932b4e3fdc00f81bf003a01b4a7380bc803f064cad381bd1fee007cb13562b8326569c0df8ff700da02f2b14c84b03c941be1c4906f0fad088e09680830445589e037812cac4b098c84f562388ea10d2b10c04d0096075a93cd279129957de0c995f7073d0c9e115889f11120c9a37ec95b0fc1079e4a689471272443437e41e583ca01740f348f38a7e23cab0fc6b7225a3f3ab0ec26d2a7f12bca9f424384b6090ab0dc7530ce21fb2ad6c7c52b5943261f690c8ac3324e447b860aa26f160489b860aac2f3edc1a35615a0ea2422aaad0cd2aa916b61d885ad238d584e47c959f8966567ab08c7fb10a1583e39786aeac1b06fc33393a103b9582e2268434a9eb53cca7a861aaae31a2cab855cf877e573ab04c3c906c6108ab03d34f047d58160c99273877e49cab01c2d104e20e3ab00d0b5037157fe0de81c1012e068aafec7c107de3fa2afdc19323b50b8616f82e0a76706240c0519f81b6078a334c71f098613149d980308ccf12fc334861e8303199c0c045ada0de16b230ec61d0c3e1e1c8cf5521aba25482ad5c89d2b560dd2afcc61b035e188aafbc71f0c4157d601f803d063154060b39500a8d711dc3e1946aa9a71d24a6955f38f86491a43dc68b0e8208ac43d55619192243434487252ac246aa9a0c7372681534e37294d30d5d57c6323915cabc32274af055ef8f8a455a839d073058157b60ef81db2bd70274068547f830e51faaf4c77f0bc9579e2ef85dd0ace11ea3f5d3a103b119be33787eaa9cb0f0ca7255e58f820fe47f455e381720b2aaf0d5ab126d577e398954aaa6b54d4a9e55dd8a7e12d427b55db879a0b5c13d948b123e084c9a555d9821e05d40de527f81e6054c93f55d7aaa613eaaeac2d5024a0d9c18a55d3894611820cdc19b290955762aa955caba3010401f86b4aa435484aa655cf830e0e72ae6c3f720ad47462aa91d0ab9701b401855c983260f0c0df55c789724a72ae2c68b0e7e12cc48555c383ba42d496c81b8a0cf419c3585341843a4bac9a0924eab831e1416e83f32a1206648bd819521b546663e39198ab7f061c20055bd82d2202aaddc187249956e6316862918dd56de27c954faa9e13eaadac7170f2d5676169879d2b3906761f9819cab6714f433f41978c62065aad8c1dd03b642d49d081baab5f043c0dd55ad8ea21b4a8e7c3cd239d56ae37f8773071156762a9959cab53190c8bb55a7807600f40dd55a58c521832a8ac6292a29476616b91d8ab4710fca425395892a14d2738d3951ce155fe21f957eab4312bc485559f8e8e242aacec7bb1135566e02780510db521ae435883ea93f527c106556f82ea55baaaac5552aa9566625884daab2f0f14a6f559583e608faac9c3c329bd564631981932661563e062958da266078aa2bc08f01be515aac5c0f5022949fe93f8130a6ab03d40ad9354ab13429c0f1558791a622cc22155678d16559aac2c86d0ff9560e25f86510c3d56068d58cbca37346e4351557f8b0a49b408780a90371114e3d48452aafb04e40b9557b922e24ca1c5c3d307154c6e98d926caaf30d9c092813d02e555de0c486550c3955d649a8310aae715943cb55718e7e249a936c62724d955be32d814503b50b861708030a68310dc0878584832f19549a094f3032d55b632a956b83124d02ab4d2d903755576aae952caacf1edc49c53498c7a02ecaab9348a9ff18f4a7f556590c61ff2a75c2d929d5558e3a787bd0da95586134890aaa671d4ca99555f81fa04b2aaec8f711fa24e485e86ff0721556e2518458aa5b189ca965559816606faaabc3cd024a54daaaac4b30c214d2639c871525ca4d249d98219210953ae13c94eaaaa71c2c38f82aeaa6712d4a99550baa16068aaa8c1a301fa0702aa6d2eb2a9a1ac2aa7c54708b955362528458aa9714f425a84f8aa9300b40d15547a5a2068a927c7a9249d54ae313952aaa8b1f0c8ab5543810601f4165554181d602f2a9fc72d121554f613182caaa77084c1575471820651c2a9cc42b098d54de31e80bb038148461e09210aa6b01fc03e8378aa6714f429450638f52418aa98c68b0f7208ac443552b8f4210fca95952d8aaa54b2a97c90d119246aaa96c4b10c2154ae98f86a2aa531c14a93c71309e554961318378aa470704075918aa0c71cd435790630d61548610b8030aa3f10ac22c551d88020e72a8dcbbf06aa2ff2a8cc16f0259200e16e90c91006096411f51e18e2a1c6438f91e0aa2f05ac0a455158aaa1842a89c04d0096077a219c4330add447688e871f0c3d544665b8c8b0c8632b2a87c5ff02d605c41a3550d89ea13e402090e0aa1700a42b750e386f20c5a0cec19d0caa24ee49d90e30745418e10b9062a69b1ad49a6821eaa130b741f983a2aa0f09c4169822b11170c9c15b90b711154c3e3bc930eaa0b1fc4650550382d20522a80c0fb02914a26944814d02ce0c52a7fc0bb037d067e25c8731033d53f63da8bea8d431c8c3cd86a0a9f7)) (q (ReplayFast.packedGroup 6 0x59948d48b1316ce09ac1475575960e2c4c3239176a35b0b0c58151a9a632326c39187a90f561e643c0877f0ef21cc48f79215235a4cb48d491c52d324924a0181a506c655d2b90c7ab188e2824505959318320ec41618b0aae3f189464d87230d121eac3149715188e1cc4161966516b22c2cb87c26b2b3e31ecb8785e2ae2f1fc4b8b571d8c8e2ae2b8cca0b1412564ab8bd717263228fc5218c2f2e32564c65b5719a6325c5c617971915b15c6e39994e7213205d42569514ae331eac98c8ca10c52101464d87230d121e643c0947f030e56fc5b991d9163e09a41db91c7129e2534464959f11b6322c32f9718ae2f4c6464d87230f561e641d597170fe2328465b86290aaa1f5c4a7894d128e232446d910d15b25c64320865f0582322ab8cc5552c7a31dc258843f0b0a5a0c2be5717a6321dfc3f8957715b15586138959ea6331d2c64d87ab0f321de4b5593192212468c3209560ae2b18a43158c64ae2745dc31491c8aac31c8c3448ac115722b348bb8629096623e4403890d12a21f5c1d2971314a61ccc53187472ac246a455857139706298a8d4c63d23515c461f58fe8a38b15248e2570f8a7e12d43a687310f521eac3be877b26b25c36a438526a9ff148c9ac863d09e553e605d854929fe18f43ad818329f116162aa843f0c4e1612b85c65f0a4918de31b84f2a4b31d0c257890b1142257492c8388ae1312c431385550e4a10fc34496e5222a474447c88f7121a232448588db20da137426c873d0b0a094424a80e102be5b9a98dc43f2636494283cc2d320f2231ab83c6330d055c161f28b58ae072b1c9968ab0ae030ec4529437f91ee201c49c895112be1f5c1bf87e0adff18cc83056fd8c5a41b48a587d6adf719c47df557baaf623e2abfc5552afd5be632f853d2deb18f43414c9b8f52326c65896f52def1dfcabb56f58f522b4aabad5750699326e3d48ad30f525bd465e87f118ae5bdc3d58c9b0f321e041618b172c12573c5fc8c2916da0f94395862904da0ec483782d32c122fe2b7bc7a92dea32f43f88c570f56326c31485550f320f4456983ed07d22fe461487b505a6226c1d882c3162d5bd63d487792212198456953498e724d22b79c75d0e415bc61f69608a6934d24aed562ba3de58aab77c3c908455bb61dd839cadd718f405d87392d31533e3a59318a1930d8c86451738c8a533c8b956e9a0965942144c28909b95b9e9bd86e0adcb445498f9250ab8f1524ae356e3893a11f2aa3d4992a8d5b8609385a4adbf195ca8056dd8a9213d2a16c4a928595b6e32a91acadb3157cabb49318be21574498512184924482061c08d01855b5e1819351853a4d42b6ac0df22555b4e07394870e9a034ab68d06d087e4c6ab41c5e70af25a0ab67c53f09e55b361158c5cad9704ac3d58318ad93064cac155bfa4d256fc8ed56c78bfa1a1ab62d4e104ca578caef56c38c7648a2b60c5570c860b0289dd13b2761204e8a3800310255ad6321923ca0cf1cbc3729066a55b1d84343521d879a04ac90e96b5249e113c95656bf8962242ab5ecaff040e2e7ab5dc3af07562e7ab5cc8c9291d55de3199576aca31eccb2852518f424942ae7c3e92b9d577639895dcab831c64ae0506d8f4241b292fc72724bd23d63c088f4ad6f196cb2556b58e6e0f34095921d043a0abc927844f01665252b59c6e5236d5ac621f9218ad5f57b407381de864f0b4c1939170ad5b05c41bc508184e242048b850f58cb243d2b55c66122115aa6161918aad4f18b4ace56a587be2972b51c8fd217a411ab50c3fd03b55a7e32d8680ad3b155431481e70fae1bc4379893911ee4132b4dc63d2cc95a662a484f909ea4b9425b943f1fd95a5e9728fecad2b128c2ff56918ca65a42b49c73128ee1d8ab48d1090f0e46b2924c549249259a434356658a925992b47c53f0a455a36330963cad17196cb1e56898e963fb2b43c079007e00f403b8379062149261e49248ad0b1b94359419b895e066a595c3df16551ff648287fc8cdf1efc1f8866ead071364b40c52f0d0945c61699170ab67195cad9567f83120762991c659264549f6079927cacfb09c41c455e78bba126caf356558f865952b3dc4971025184e44e90e90c2559e63a68526aacb1d0ca9f524b8e9a492a832c63b20c9451e0ac9146a1db00dcab293d288ab1e9c2d585a708aa43b292ec5a70b5617ec22d4613a4ba184ab3bc1f32595568639495a0aceb1a24392966cace7193cb2556718a924c9ab32c6830d0e196cb3196650bfd59be38984faacdb1d14138890aacd7150c32f8682acd3598c2ff5667894616aab32c17102de108c0e681bcacc71cc42a495278956128ca938feca39b47343f05073aca6191c8395657809a04eca6e564fa5b255042608528ac9718ecb2b54118a86593a9d9c633031219549d994112c95598621b85aaa4930dbc924565f8be2195c33e565d8c765972360c4630d8159762ae85f12451596e85e89611146201c2ab86450fc21be430956598bbe1f0c85756578be21a02b27c6332c9d595623b85e49897192462548f38e9a23cab29c7430c8e1f82b28c7430c921f82b27c6510d05592e319964aac9b01dc0929522ac9719540c496470d0205bc0de5649ac8e05c4340407f80fe01f41bb56478d02531434142a185260a843905645860e0702b21c0fd2a311b5e3a486d6ac83) (q (ReplayFast.packedGroup 6 0x1904b1e4287850e2d4c3a2878115721f843da87b317ca4324640428796a60f441f28286861f152439887a90f561df43bd949106fe197c164830f23c112fe13987a90f5630fc1bf865f15410dfe25a874d0a921cc4a7f430f8c7a4d642f1427399361c8c34487ab04e659441878c4715fa31349968c530966191c8bb88f917062d1a187d65109921dfc18796db2e050c3e3a184ff0e624c6464d87230d121ea43d583c90c7a59948e2963d22f25a64b3186410ce6172405c87e10bf21ed43d8837f097e53f45798b37061e45da25fc7810ef20d8c1a6804f21c90dfe3c08779144e2fcc659808906c608e41a642878c7a5bbcb0491c522f20db41b789c32cc60b2404442738f560f441bf828704e618a462397052c122faa1bfc3d10efe5b6c55086310efe4cb4b6d93190f5647bcb049248850f314c5b383e307ca308c90b8bf284e70f443a18c9b0e461a243d587990f0212cc32387db04e60a1c1bf83e316b22b7c1d8971286ff306457c8b412be20c3e1359612850f4814b76826902ea433a139c64709661d0c64d87230d121eac3cc8781188e1554af8971311f20dfc1d2890b180209a41cd426f803e1ea43d596ea803f5c5c00f87ab188e0b0c3d58c65161609bc64b8287076209ca143c7ab188e1e0460c95cf158109ce64d87230c561e643eb894f09621eacb3a8b5884df1eac3bf95771581007eb8b8c9b0e461eac3cc877f04de237447c894f04e60f2400f82870fae1dfc3d58287061e0b0c5818b132aea44542a18641097d0c3e3bf957723510a1eb8a9724803f326c39187a90f561e643c088790a5e153c2a8854308c2442c00f84df0c5257c46308c11222a573cb8e401f99361c8c3d5879924321f5c3d59219050a326c39186890c66007c6058c11139e10fc3a1918b03360c3c1438fe0a4331894316801f1815442e14283b10fae189431689f913ee462c09290e490f3326c39187ab0f3221e43eb97150c5a31b49d98ab090f30a143d583b110f21894b8a862d1816007c636487990f25c1c34284df0bce5ca243ccc9b2e56137c32788792e4618cc2f3868690f31e043bf910b0c6658aa26fc7812e5912fe64d92190d0909ce64d87230f3227a44f38c370c5a10fc3eb827307623004ac98c530aaa12c4af8904d0afa30fc32085e70707150c342427395fa1ccc64d8c37087e1c8c34487990efa2d1c3a283830e9a150c8a986dd0d3e242443c84df04e612b425f892718a609c4b8d8c0089bf1904328911518a50e0e61b862d187e57c462996f7154109ce3a290990a5209cc600426fae2e09ba144cb3707c22d02137c8c9121a326c39186890706137c21f925104de2a848d48289235a2ae44868c9b24a200dc39186890efe521448584b12dfe2b32a42cc9b0f321dfc3a287dd133e5c24b7f8b66a3530b0c529426f84de46a2144c8c9095e0a24ab251a9968e46a41618adea353243464d9251087e232439191a9235b1c0414451a9933e243464d9251006e1c8c34487990efe55dc5b384b12e121f74485426f921a326c928906d04a210fc85b87230d121e043bf87452aee09bc135953f121612b42588c531906573c3a685430cbe308c294827387c646a2137c8c90e460b9c8d6870104e609bc26c84dd0412038442f51ad8e461a2448584b118a60b0c58951a9817e4a0a26fc383186e1e04b938c9b0e461e641618b0307621f5c4a3907529b22f7cb788ab087071dfcb8f972486eb5c5c64d87230f561e643bf895d12b2412c4648949070614bc2a1854906ea1f5cb8f97250e461a246328c7b192e12bcb8c8c192cda2d621bad0e919361c8c34487ab0faa137c632972118f612bc64b87430c8e183c1ba817504d20e148ec8c1889bf326c3918799235246b4630843f09be0b0c58351ad993657c4a42843f235952163919485235b27e44fb8c6d2b26302c1d891aca35330dcad18c3e87075c5c4ae895921d2256c46d87a90f5658e43ea83830e6218f4b7591792d3202e4b1f91a913d22bf41d88c012b26314caf88c3f0e9a12d4aa19692a3531eac31e83a5121a1e64b3291c52c7a46a42f386412bb22b32b1fc7ab0f525bac31e8731074a326c3918689188e5c845859665192e5c3c5ac4383ae2e25744ac963919361c8c34487ab0706311c63297210586325c58584b116b21d14ad0c26b06e90e0eb8b895d12b258e43ea895b11b6326c3cc963f186e10fc1c186850bce15f42aa970718a50e0e4f389e921d2326c34487990efe190488a8c532dfe193cac98c3f189a30043a195a10f66154c1c18936ac7f5c5c4ae89592c721f54874895b11b6326c3d587990f020b0cb5886332c7e1a14b958b1307625cb661195cf15995cae32095f1222a318432f8ab0ac7f1e643d58c9b05865ac431992198bce5ca45128a2718da10fc90c8ca30bf258fab94cc9b0f321e042aa857d087e2c0c1d897279816573c55856b1874a1a0c34386410bce5ac4b9395d98aaa5694aec8580ae4f2894636843f0b0e043ca9156b1874a007c327972307622c0cb588b0eae47302cb588c1eac73252443a890d19361c8c3cc877f0fae1894b8f97232c725c963168c6d2aee2ac2b1ccc9b0d121eac3bf8a0b1412311c6328c9705864184ac98b0b18f658e460c571f8f5618a4b8f83c9188d5c8e3bf972318a655dc55057238f521cc43d5969901525bac64d87230792) (ReplayFast.packedGroup 6 0x2b8457d87231a9609c41d790b502ce56d473290e50c4a142c25585a286eb1e4c3c282c705760d241f692a90e32498c3be965b062610149e3831d06ea352c01e90b52a02059c2b885af21ca120c2f983b91bea38ac72b824f0bd50dd63be965b0f260c4c8b0831d17260ec47328df51b9e38ac3b0824f1ca6038c1ba565b807e4f1c3c2870f0e2e1e4c34887070d2e4aa412e822105860aec1a4965b028a522c1ff5717882e38aa87ec6910d2e00fc12e90fd04415b9e34986950b9a11f2b2dc6930d2e4dac95493c70f0a1e4c348877d275a5c9457a831501f65404199965b232956de35f96e6a6d337b434e8e16a2c31a448b08cbca2f752241d15161a2f64aa451f93c70dba1c3c3c987070efa45849d6972504ba0c540b394dd0ec545869b4917b22c2317c3c9877d2b6e0c4c6fa83b5177d56de9b4917b22c228fc9e387170f261a4438386950efa5c5c9d583cf062e04ac0da81b1194256dc70190272b715c5e51f95c115b14da68bd93c70f261df40ff93692e4228fc38787170f261c1c5df820729162c7a9b4c69d03fe45ec8b08c5f255228fc9e387170f261a4438386950efa30bc1d5936927560f3c18b81b5036204ac8138ca12b6e56e422f8e86a7574f1c3c28793057e0a8c15d972706914da60ff8a3f0e321e4c383877d062638ac5df820727562c7c07d971b055d45863c287930d221a5c3be82c70586088415d8b1f06920f9c20e8c2f06260ec48b08bbea2f70d4c36e87850e1e1e4c348870704c64da41b1836b0586107c5df87632e2e45ec4428a3129b9221658f8c2f077222129b4c2630dba1e1438787910d221c1c34986950ec65cf45218c5f147e32fc2a194dd0a9e3fb423d8c8b06ce05c40b4845b18ee5cec2f0950526d232b2b9ec69119795cee3c886910d2a1df4405939702e205b42d485a70c72116a954c6930d2e4dac9545739839e0ffa9c5d38b1b855c9e3c287932e6e0afc1a683ff2e4e04fc0e79194ae6f0afc15d5735806e093c7f950278d2e1a5481353e183a24f82b99c70f0e2e1e4c383948aae630b441d782f0ae5f2e7c1038e08ae5b096c15d5027831a409ab95d47b1d1d5ca60d3812303624652b93c7850f261a4c34b823f0692596c1ff57258d221a5c14e972384ba0882b90c3c30625221616887a304da081c8c2888505e15c7e38b87910d221c1c34a877d0942128c27c85a708bd44ee6ea8cf71b5a037c0ad913aae3702cc86d53c982064f22b8cc2eb05da3f6ab8bc7190842498ab87c4a92b454e660ad81e090070ac49cc8802ae0b0a040cc9508986312c42598c308c6f1a2c39f8636a1df129c87754b18e0a52c2af6c1872a114e660c39398a8b7196caf6539987e6051403a801528b65c1288cc4a528d9200e1f991190f8e0b748bd814528fe061c9cc83a310060a04b82c0d103ad49e693c87d6ae070c141b848018e9a01440258800adff1d3c3de959aa99b1d24a6656f78e9a1c2c2888762addb12742538522ab431cacad05655893a4d7c2e6802d08f1046608c80110419200e0a2866d07e65424a7f82811006465cb2a46678c66199ab6dc04d00a217928e0d1c10189563e046958ea8b719b40ed523b864608c2863c0fb24752466028945a90131d1c1e9822b2062246440490c6ad8b03ac077875aad632a241f28a62ad1f0b5cb765345877e4d12ab3c94b2061447e2ab9566900312d440042b78e820ada379c8a30de6447ab3ad10d0ee20b02832c3c920c9596e1a481c5069956be32994f68c2702a4ad743918c8a155cb2d86130722256437d87e0accb126c23e55b585a21e7c83750318f6e40c2311c7cd2b6a188ab1fc7b10fc158e63c386170fcd08ee11d94cc864f1ee4193562ba622586e82e9650a3f715548fd56138982032c2965481a902594aaf8c7710eca1dac3b9889aabb30f44b3e55d787e2586aad1c6930d221bbaaccc7290c565662ac9c94f121a497aa6cc3b129b155d6392879b2ae718ac3eb54e38db61b5421794e2a69b113c3d391658e5e4d3215bc3df22e208ac8b282b6aaab099c1bb553f84c20882a7fc2e304fe0e8a949c31304b24a4aa7ec26b10f553461038df6a0631cfc81854858e965342996c3e920ad4c6604b8030a54b1f34ab95249803e00fc01e8316a433061c8ec51e7803e4c3409092a520d5438e00f8079007e00f403b90e2a3c312d4b475121808e44828d4cc0d2d8230528bec7392bad324691e8c90a2171d248f347db8d121f6a867c4f3036e13da31bc4b32aa912e625c87310a9218da864c6332161326e073904e967b0fbc869495187c60f945e048938452431a43ccabf0c8a2af2187c3e3061d1f6e3938b828f571d247f6463188ea148a25fc7430e8a2cf21bac16103d6224c1ad430f84e221f2143d6c511e509be0d684f2803f4c6464d87230f561e643c09717003e328462f826f18ee18b41878b1f15b20f249d995cf196e30bc2588287076254543eb8175129e253446488db2afd0c3e98c801f2e2e0b0c62f4287887e18b439188f9100e2434464895124a249b414587d684df4c6400f971718be09bc139c2c3163d09be00f931915b2007c98c826f185e5c5c62f87812b9d09be00f93192e2e317c5b9830f19161eac6508c9b0e461a243cc877f076209bcb6d8cb70c5255848be426f803e4c6456c401fae2e0dd400f826f04e612fc187828709bf))))) (q (q (q (ReplayFast.packedGroup 6 0x34fa8b0d38b1bd5450e0ca819921b5450672b8e4b0af2353a4dbc7a1136d2c6638c879316312cae5958b929c8f1054723511f839a0e8270fcc9f04562fb25ecd6cd17b1288e03a8693009a271451d89a5270608ac5118e1f1aea16dc70d50d798060f7c5ec4e5b80ea1c643c986970d2a268c59c89a516920f4c5a190d70745117e349869104ce5c3c03a86ef010a0de421083770956117c34b87190f261df4161953f083e0c641cd86870c7a06cc58f8c7725da0ec46174e2b90ee0a4264dd25f2c2a4c4262ec4930a752e7e2558a2095db099cb874a2184ca568a4ddc6910d2e5c8a204cdff19c6134c6fd437599ee135473f407586ea01d462f437586ea102413387850e321e4c348869306c61bbcb87845f26e6020424f84ab274e1084161926313b237d47298e571c9e0124b96841f1c220d446e78249254613fc28185011a4239840e880d288130dd48b08719081226ec1b184211cca498c4ec49bb881201d41ba91610d22316457f89bb26e65cba4ddc07513da26ec1ba440980ea1c3c38b87930e0e0b0c4f689eb291601d41ba89ed081226ee1b28367131b1c3c383911f0ec5102603a8c0322c25aec73284091b7e06ac4c64409a2c201d460196bb1bd645842048d6901ea05d473283750d2201d462c879b0e460a1418e815b154626ec6c993a90262284cb7e883b1a0e449492949bb80ea27ac3498c5d13da458438b87190d2e1a540a2813f189e00c405980a7019612049b28c4088130dd4204842113760dd4204842100ea458418293731c121a4462c8b9f040e2bfc4f6803d2e6526ee1ba8409060a06c44c6440980ea458438c87931cca10244dd81a50742276416196bb180527668a183b907622e4a4ddd16106ea4dcc7048e6500ea1c643838d07055e0a2c57f8aed24c64502204d1611cca01d41ba87190e0e0d8c1838e090812341c157828b15fd10264f6803d0e321e4c34b869526ce0e8460183b115fe0484059803080eb01d41ba916108121014348869313b2099c9c686ef08be4a5403984ab1376395c725812b194215d40d98e5a93b3098c0b684050e321e4c94a837b1cca0eac4dd89d9034a0e824ddc03b0e321e4c9b383a1232602cc09090da88bf1a4434982671c55102603a840506ea117c5098075007645843c986910d2e1df473283b507560edc204870f0e2e1e4c3838b931376522c5764a1381d60a8ca9e445f86ea099c03a86910d26117c377970f095606dc343445f86ea01d420287930d221a5c3be938d08132bd418c4075880a0dd48b0869300ea26341b2845f060e1024a238a2088130dd42028075131a117c181830705ce458473284091425288638b87910d221c1c349877d0dde5c3c25584f70b5230bca8283ab1441284e18e8d691cf20cc493f8d9288bf0dd42028075131a0d948b086910d26326c22f929514261bbcb8784a524614bb66778e4b09a6394a918c7170e0e13dc8c98cef1c96394c2698c76a3270eac1db8afa9427341c7048e6505160eac57d445f99360dd42028075131a0d9c1b2845f0f0a1c3c3c886910e0e1a4c34a877d14264bb43b1911f1fda19ec33c925d2db6591a509c70f0d221a4c34a84a328123fb422d445f880a01d44c6845f142538ae25286ee88bf1e44b6186910d2a51ec22f863d2e3d284e3c8840500ea2634918837506ce0d948b08e2b2e1e35a47568e8f0af2284c88fca3f29b938ae2028075131a0dd41b2870f0d221c1c34987630dde0204a9e4c9b880a01d44c687190e0e0f341574a218f3a32f463b89b78e465bf24c6c37522c20c7438c870726e64e349cb898d055e098c405929502e205a46b48ead1b264ea42b885792e5526361e7892f1cc901d61ba807501021a4434994090e1e1c1c99c4075880a0dd403a82852a7901d620283750e321c1c03a803f00ee262415783c1101501d603a840506ea458438c8793144226341d191d906624e344db4a219442539c521948894430f149e249b79a0e364ca6d8dbe80eb26dc142840506ea1c643c98a210742062c0c7953d0d2e1a5403a95ca944310141ba83c322c24e346f549b7936e0f144c495c114a926de3c9871907420dd48b087071bd626dc157898d931a2624a4449b78d221a4c01f948900e6502244fcd651c7e0bb4702437586ea596c9e387190f261a44383877d2552227c18989b718b227ac5cf8d4b01f6436c5108df5040e2bfc05982ae94432e7c4f5870f0e2e1e4c38396bb0772300ca458afe936f26dc6e584131b9d26de20a9716913f326c1e287930f0a326cb9b834907a24aa41ba87170f221a4c9d583ff249226dc51c89a313aa464c0a2879f24ae0b44afc8a21113e447c5144c9ba5520dd4b2d93c70f0a1e4c3be8e2b079e492418b81a7024206c48ca8c9b2e720d229bac257057538ae1ba971b2552596c9e391610e321a4434983c31c5654249f882cb15ca0204075919501f61bbc9ba53f1ae361e4434886950efa021c1329375216a06d40d880fb2a0215c4b948eb31a0e16bc73a84ff2bbe116c74785a309ae13f49f88e9ea6eb37ac7219375082e2e7ab8dc07900ea0b2a715d3c70f0a1e4c1c99489069201d48274b19a9120e821bac3750be71e143c9841d069217ae3498697058e08fa1bad65b278e45843c287910e321e4c348877d0626498c95482c705860b2415d834907a20dd458c898915da) (ReplayFast.packedGroup 6 0xa8c16552538d2e1a4457a8dfb0726385c116885d105e392c17793b9050a4d9404b9252a6cb1c5c383954109e606b4929cdad1baa2cb607a8b2c8fd308b44f6882f00962bb46fd8dd502b61fa401d809521b603c489d8e4b22870bbc08a513b8e2e1c1c15181b709e64b623f4c0350726385c116885d13da2bb46fd824906e2011c6ea912519ee1fa472584211cb60a1489d925306ea448e0d78e869cb7039ca9e4aed8096098c11691250d221a5c01f937304422bd4173828519ee4b249d781531b5a4f246c047e985164ee21b8c48306e108b6116839384b20aea116c83b006a385c023822d1b02054c8a18393101a1fa44f6c5211cfd1fa61168d8101e61fa441d84a7093627b474147e9845a360441d80f30f0a1e4c3c586930efa1fa47419383233627b69f48e7c8fd308b46c0883b124a4d4c33c8e8a87273604349869509060dc45768e8f091639f423e85af12490dc63488693072508b611683711cd1030e06c80c2872750249d24371883e396a116c169045a1c643c983d113da0e4c69380e722461fa403a83e507c60dc4210839b0fbe29ec0e88e8a86e3098c1e8953d06e248444a847e98f0a1c3c3f45123880a54924f6c3d10f0a1c3c4f687e900e927b61e88e1710ce213438c87930d261a543ef8e8b1cb610846ea8e4b0736056c8a191230ec24b0c4f68e8ea24739fc07192f09cb7098c0b4822d06f127b673e86bf04660f84616452181c63752116ce170f0a1c3c9b283311cd208b44f6448181c6078a116c22d02b63752116c3311cd20c7443380350d221a5c9bb914322463a3c72d9339045a07b46fd803f26e6097c11083032422392c2408d2701b24dfa240c04d0d261a549e48dad070230b435f8e7d0a421754240422d845a08c469386bf03a2034c2908e7ca2474ddc1988e6902d2013418e804710ce099c9c58dfb03da08b469381d1019a005404a830919ee120c891880ca717099c3488697007e0224b8784831cfe2034070937f95ea33da8a1c05f049237ecb929142a6ef05a4026808126ee092487e8dfaa6ef035c04080470d221a4c4068e5b28123a3a9b2c31d10764eec6c053538b5e1a4c34a85b50b763a0cb718e7ca673011c126880ca4ff011c0228e17066a36028a1c84d1c964bc46ea512381c2036473f8d27009641fa72dc4831476122c6f6d6e71cf930ae3c9877d2e4a0c549d64b2d82b60452595c9bb050a02aa57dc08d0d261a549fe94211cfe13fc2848ac91cf928e602691949447061486d49ed9d161fbc442c7df00e9116e1ed8b2c87271a4c34b82b3048a385a03ac69708b61a4472d822524fe0e4c03a8693048a288c6f6888506fa0f7c51c8b2a910b2214349869700ea091422d86911cb608944f6927f072637b41df8b2b1856081c57d48858d261a5c03a82451cb6116c93f839307a21c643c9839b13b222147084e5b858627b2615d123185527b672d927f07260f4438c879307be0f645518c0313da27ac8a1445ba4fe0e4c1e8845b0e321e4c924933926a60f7c1ec8aa3180627b48a1d14307454d4e99c8e5b87260f4472d8a64a6734ce416189baa673116c3c9877d07920c4a951c3d3152d0e4e1c9927f80ea2ff26f8c4ab0d0d0e4e1c98b7299771a4c34b8244877b0ef46e54bd9807a1a5c34a809d01fa00c25dec2d316df09b48374a3996de081c57042418d261a5c12d8240934b208ca20498d9aea364c35f8d84877b4ddc6e343938d2601d434b8245077a0e4c1fe898d1c250e4e38c879307260e84b9289a5147208ac349869119761e4c38c83a108b60f0c8ed8bbd163a0d541038df0947326943c9871907260e84349869700ea091422d8e0d0786546a4d2c3bd00ea1c643c9839307425c943498697048a1a4462c8bd91bda0f0c8ed96bc87270ef4349869700ea09141c989ed13d62f648a184011c250e4e349869700ea091422d89a51c1a384c1c98e110822371a4d2c0750d2626941158a3929110ef693f80750d264a8c4d2822b14720ef420e8b18a5471a4c34b8075048a384c20e8a43147e2c6293fd27f185d0ef6349869119761c643c98697240a0ef45de8b1d044a534293fc6930d2e01d412282c3163e288c709841d07623842511c0750d262632442cc2d04562d0a22dc45b24fd117e3dc874107be541a22dca23110a05c422d845f0e1e1e4c383877d2bea1d8c2538a4321c949fe131888502e201d41bb4a238842116a4c6ccbf17fa08ac5b948858efa117c22d83530e1e1c643c986910e0e1a5c2108763058e107c16180ef073608842a7898d06321a445df88851979263603a89c5213e0144511445b88be01d438786910d2a26347f69525010a116a70fc65b218d38066ec8dc70d7e37aa51dc491092e3a0a4c6ce1f00ea098c4c6816d2e052716349869726a5263634980750d2e117c38382630482387cb9292e9131a1a4434a89c5147632f465f91531c024da435f923188f639f28a0ce7d0d3a37f24e2c075138a1e443be85a91941380634e8e010af2350a756ccf71a0215e46694e1f9476117c03a870f0f221a443be8fed18ee54940b685a91942317c65e843f1baa10548a04a3b80ea27160b89524931b117c34980750d2e1c1c38782630482389c3b192e901de3a3c3c8877d134a427c6b4898d0b523ab42bc8e1f16b5263622f826302e226324d2c9c5147608ac4d25193a6fe)) (q (ReplayFast.packedGroup 6 0x4fcc5688caf117a073c3fb83a302f2309a097c095009600ec86d87910f2604bc08681b10d2e1a4457a80f1036638e49ba805d00c2035c00880d109fe146c28c817f1c46386c21285bb1c2e04ca0bfc7910f2604bc08680f100ba035c0bf938902620dd4191945d04c638fc2dd8e3282ff018402f8841107620fc41c8863108e23044258e691cfa3a6c6fe8e4f0c0a07b40f2817f07520e9c1044e7d8022109423393f30b761d8475a4e69802236eca0a8db09c97101c0f24e3981ae0344717c12f00ba018400884ff0a3614642e28e970266109470bc83f1182119a6dfcdbf1a6652d475a4dd581ea4f326d6c4871fd5104671a84111ca5362e24b8253222d3616133850a9b03094c71d4a13809a284a6aac16302aa362a696c049008e386a41ac8351d2d349e0b08e388577091c15d915e99ef038c6964bd98e1e1c5c9d080cd03aa148a57dc0f9228d00460088a3994721a4434a84a125792bb6133909e947308b42528a2094470f8403a48e38306288a44bc7910efa238a41acea70b6e3632415c3b10fad20963ea8dce8b8b3ac474b85bb1b1914861f1807486eb4db41ba85b10b6a36121bace930b76362a1b8c04d02062bb2116c70f0e0e1d8a008cdd506ea3a2c1b88dad0a42349c0088d5501b6069c0d28e4b19ee08b40468afb104a02aa1bac0111aaa0dc46d681a506e90dc62908d2706e220d433c85c51baa39fc73e80db090e5164281882b11ae14e241ac5211a4e0dc43c2870f0d261a547458dd5106a129c3f38075112e13fc2849230912f036c41e882310961fc40f248359c2e1a0a1baccf70a42349c1b88e171d0e19e42e28e7f06ea39f4410c5032555148670b8e87002235540258bd91b5a20d44108d811baa05542908cf706ea515a290c8350a423a2c02580111aaa2f643838e170e2e13cc3c886211d0e00f434b8695012a00c40918e8f0cbe4e82290c8351cfe14844108d8126a6012c0088d5517b236b4a178dd4904320d473f804b002235541b88e171d0e00f407d889721b63a2c045809519ee0dd407080ad1042235ca068e7d093a5b9a41ace170f221c5c02580111aaa2f643108dad06e23a1c3c2870f0cf21f9c74580750c0a1f7c73488351b02073c566483586e2375402580111aaa2f646d686791d1603a4253803d01f24d4c9c4883910960794873883486e300446aa83710362392c70b87d51d0d0dc68918dd50022355401e8cf701be0dc46c080fb1472448c70b877d0f22168c6ea8cf701be0dc46c087170e0e13ec3108e8723421a021b8d1231b5a38bc6ea8e8306e250ba8d0c1d11d1d448e7418dd502c600446aa87e9034e06946938e4b19ee036c116808d0156449442692f09d1f3a3c316862b157d3a3e5558629154d38be70b868686e316bc2db83709c2f00446aa81a9036a06cc6d68e4b1baa33dc11693b1224a213420a81e49bf7037ca174ded8f0a1e4402680510bc12cae0259242947730b460f84651821284e07d90da93db1c5c38396ce912f03ec9f04835882e38ba3f4c04b17b10dc673e83618d261a54b324241a24a4eba116c285051626ec6fd4011802208b4717810f049e1fa2008c361045a38bc0ae80111b0203cc1b88cf7106a04544f68240906b08b471786910d2e0b9c17682eb1bf6392c154822486e300446c080f306c239fc1168e2f02ba043c070824114760452120c0f3008a39fc1168e2f02ba00d43498695105a20cc41c8feb09064e942438e7d08fa16bc09a831d0646090470b401186c239fc1168e2f02ba00d40268371106a20cc29088971a4e010c406912510ba284c6fd82ed27ce04546d680f1002208245768cf728c60a2c1ba91231c952bb634b869500764c62509c22d021e30aa44bc835106608b4717810f185637ec9f38dad038652aa41ac36113da0d8473f8371045a38bc0ae80351fd6011c70b8835010e0aea41ac03506c239fc1b8822d1c5e05747f580491cfa23543498695234211ea1b8c4830926121c6f68e8286c337541168e2f082e08b41b88dad01ea38bc0ae8aed022a20d444b8a1306c12bb61168e2f021e28ee17687e886e337541168e2f02ba043c1b880df01b633dc6938c2b007606ac02594b52792352c7458d8126a649f21b8c22d1c5e105c1b84a1384a62caa1b8c22d1c5e05740f5822d1c5e043c1b887e9985637ea1b8c84f100a057412782ed06c108b63f4822d105e1a4434b837119ee00ec04b8af5035637ec72582ef1baa056c08a80f101e6436c0268d80938b1fc44f34371942608b489289c51a4e0234055828506e203bc13189bb1bf60a2c9298e4a938b284c4e287e9045a20bc0258aed013a37ec6ea815b25920454142828b01e2392c86d84212e3527164e28a1381be37524e2c37101de1fa411691250f0a1c3c4e280ab011a349ca5a8e8b0fce01d43ef929f1cd1271617393731bf60dc43b08e8f04a2271401a8207142605440b88a3b0dc5284e17393731bf60bbc725842110151fa66ea8dad0fd233dc1b8822d224a056c9d88a13050a392c13180ef24a710841654b2b8ec23a3a4e2c04724fe271470b4a1381ea08b4417811505ce0bbc9b98dfa8fd336b407a822d105e37540ad811505ce4dcc6fd82ef1c960e4e2108a1286e337543f48d2724a633dc046822d0726385c4f6804706e2449401a815b165637ec124912aa4a7098c07592530842) (ReplayFast.packedGroup 6 0x370c18c83331a25017606a812f0076004c02e80d7002210dc3c887930d221a5c086817d1a7e344c07980dd1bb6129c57a87610752370c8b08dc706c206dc6e782ef022a4acc9e9436181ae04bc01d83a9002634fc00884370f221a443be8de30b5615ec50393a921ce0ef206ac26f002601740088ddf1a7e344c2bc80f301ba045c6ed882d01aa0d8441c93e91bb10cce17780dd1756376c3b0916084df04bc01d80d70f221e4c025817d021a238c8ee417d80761a5c34a8b2a81ab1e143c880d50bc104be0be80d901c2004c00884370e2e1c1c349826f025e0ccc1b0867b0cf235c46ec8de31bce1d849ba85bb09ae380427d8c68825f376c3c287910cf2344c09785e484df05f407080130f0a1e4413785e10bbe195c0bf8dda84df004c13783810a92377c6b8801300ba018400886910d2637643b09375084a16dc700846b18d2329445d843f11ce17a21c0c17d066703840098dda84df05f4070801306c2376a0bec01319bd035624d9382819b0a14165401380c2004406f80db019a33f4667876126ea341c673812f19f6109435f801319ae035466d80f902fa11ac295938882fb04bc67d85bb0b6e340c33c8d0081ab00440978cfb084a1fa4a5a8cd31a0616ec029d44b1249004e06f80cd19fa1d8468380db199e4dd4673812f19f61afc029804b2792004a029c0110d221a4c01f80d51455004e06680df01b6333c9ba8ce719fa1d84683812f19f61afc02580110f0a1e4438c87930d221a4c66d8013007a059c0298cef074230b41c08cf1039e0ccca5785db21de097456880d58d3a338a029c0cd01be036c667937519ce33f43b08d07025e33ec35f80110d221a4cb928ce30d3a014c0e78ad080a71e1438787190f261a443498cf1074630b456881d10fde14845b5401381be033466d80db199e4dd46738cfd0ec2341c0978cfb0d7e012c06b80110f0a1c3c38c87930d221a4c0dc972519c61a740098a2b107e436c67883a3185a2b440e8813f0fde288c5fb4013819a037c06d8ccf26ea339c67181ed002233f43b08d070d3a334c07a812f19f61afc212805300c200e434886930116004c3fd8ad1118a21240e893f308d605f43218d02819b038c06b8011086e1a4434b803b15ea035467b913b1bfe012c04a93751ca63874208826f1b660334509883f1ab639bc1778407215109be34b869115ea37fc00884370e2e1c1c9b38d5b27720a1413780bc819b038c06a8d8700221a5c3488af51bfe0e9c34e8ea519ee012c01d809521b610dc89d8e5301ae1e443c9810d0a3620e442580cd1c9639ba066c265012a00ec3c287910d261a540668bd903aa50f4847816f0bbd146e07180d500221a5c3488af51bfe0e9c34e8ea519ee012c01d809521b603c49ba8e1d00ba035c3498695026604c42d78325287a2f64737441181c6035400886970d222bd46ff8cf726ea3874025803b012a436c07884372276017406b87850e321e4c42d8861106610446c392f50a360c741918e6f1c6a107c94f80cd01a25bec1d083fc8823394c01d8846874f038c34b869115ea03546ff8cf726ea3874025803b012a436c0788011086e44ec729805d074e39bc208885b10c220cc28d8d87108f284c8a18d5a8a37017419292f4882307b402f93d30772082a1d3c3a704c6038c34b869115ea03546ff8cf726ea38740f6804b0076025486d80f100ba017c06b87910f2620fc20f8ae5253e03345ec8d87021a0a140ea909f04163a8c24e885b1d4220e42da8132874f03540718cf726ea387400884372276394c34b869115ea37fc02e805f0f261a4c3be8e3508220c4c1748bb527a62174448835b04562c9a06ac6970d264dac06d80d5074e34ac00887611a661a5c3488af51a2e1a743498d1b0d7e32e2223c06100be241436f43a9809e32ec87392a8874f150c0bf40d581aa04be28c817e81ab04bc0d5877d035a004421b804b26ce1e442d58717296a186c1b881750076025486d80f126ea1d8434b869115ea036c02e87850d26179406a84ff074e111c1d48d371aca350c6a38d590d3a1afc2dd8ca4888f38bc6c643a980ba018400886910af6045c4168833117622d41d48c930c56111a1d4c011086e45049f99368874f364c7048dbf1ad2399474f85bb05de49f206ac04b0076025486d818301a904be04a80d7025e03420bfc6930d2a2b22097c12f009600ec04a90db01e21d8434b869115ea035c3c2870f09fe146c28c817f074e364c41f87ef110a39e21d3c6970d222bd404a812f09fe146c28c80d7074e4dd400887850e1e1c643c986931b3e366c6b68db127e607b441f86bf11861fbc1d18da9185a21b403a83e325f10e9e34b869115ea1d8404a804b0076436c078812f09fe146c28c817f0f261df43c287910c464dd406b83a9107e0e9c066483f839e03321d4c0110f221e4c3488693021a35cc4c681b30d3a4e4c65743a78d2e1a4457a8761012a012c01d90db01e204bc27f851b0a3205fc3c9877d0f0a1e44311870f0e321fbc0ed83a300ea04fc1d387df1cd90e9e025803b012a436c07893750d2e1a4457a8053074e1f7c70943a78022109434986bf27e630b445e83a71bee0f8c1f08b34874f004401c86910d2607b434e87f702f232ba0bfc7930efa1e143c8862326ea014c00880390e321a443498e231c0a36ec6c78e9b1d6a07b4212869d0d7e))) (q (q (ReplayFast.packedGroup 6 0x7b41d44317803e0c5a002c16112860d7c00292b1111d05360b181e2828f05a49eb92c7028e05342eb930292230054a1648c18b7650ba414c0db1ba9119e41488c1018a003c233488d82ba0bb41ad4885884a121422246a78f2e0be427786a728121d2411d4877891a00e407181611019216e2cd816f2d291d9e1a3925506951c0e3cf911a8d6b192456246b382c25282337c0df286518d62468495206d1796125832306be509c09b45a987c62b5a2c3c1c528e115fe0ac81328ae7529c9d845218b0e1d9c2bf44fb885e50f2267d36b0699132e00a804d229112ee2e6935f005a11f225cd02f1dca134c81644118f3a18a48e4951480f300a425d954f2c5901de00f841f06220c5412e81f7044101063738762807f0054a9140178072134c24691e2802b01dc00b801f002a0b341e495f4807b1d2c82840198e0a1c541574015802a00fc00b807709f601043cd8723133a270413883df20de0ec45ec40158faa005c03b84fb138200fc01e835300ee005451f899d00320f7c1938a34807f01dc25c801513aa1d2c828896a807b005c03b803f007a45aa03bc4cb0972005c4ca89c700ee4924166878905aa10441ef89be80ef005426589eb00f201dc1bc87c12d5625ba208c01708220e9426584b9138e2654138801513d601043cd872320de1894a67917913c618ac4ed4041802e00fc02084cf25d628ba00cd3210031133e3978a2e8997132c26784b9080a14841fd84cb002e438c3c496aa8a43132c20280171fd21e2487144cb802a28fa25cc017003e45b21fac79f075e45fa03dc3cb0381006e3a9865d0fd9006600c801b00f62cf426594d6802f26c400a8a3f0972279c01f8041002e28ac25c807900ee0dec00b83f5146a006411f899d145e22344e084cfabca25f21fac99d076a1e7c3a5801900f201ec3498bf70f7a455c3698a2f216615cc4a7894710ea41d41d991b31306273c399909907ea4cf416e851f0baa0d2a00bc4b900f201dc1bd86dd002e133c5174017933a01dc00b8019007e010403c872f17ee1ad411f8a350ef21e048b385211381133e4ce83b50f3e01e403d8699099e1bbc4c187330ae6251c83a91b322b6273a2b9c7230fae189490091790ca627dcaba8a248a430d341a493232611133e142971a897312e41df84b9002a006403c84cf0a4257f4518872f17ee574411f87810ef2107421083488a43133c25c83a5138226744e78a2f22e244b465244cf8ae6133cafe874b20a2259a267c5730b5226c425c83a5002a27541e589890a42283c2678a290c6a2ed44c044cf84e2005444289fb099e55d2290c01516de14844fd45a9802a268cafe89908ae726744d884b9074a273c39182c304e245c44c188a1040e21d414644b9807e0b0c00a8077002e006403c8a3f1362260cafe83b9097242cc1bb89c1059e15cc51782071f96052c33781468ae7267401e803f0082216c3978bf70d66282451a86dd0f7208acb208fef0ae63d0a267cb6b129d0ade13882b6899b08ac81844cba402196423c42918e4e1792137c2ef05da3b5201dc01f20d500561378a09184e13241488015003e28bc2d48a070f3600ec50e898d14490a46613829110b61334265899c899b0b0c4e244cb9362260c3a2826b145e01ae1dc87290d1201aa148c26f141101ae103829120b2132c91b894f10ea01ac48544cb8996135c715870285230ee43948909122223fc4938877129a0a44267923680d71334148401580d6005c00a801b10b65482613c26f141222144fb44b98f3e26c2137c4b904de2712500c3bf24c519463ce86472e2509be4e084fb136209bc29089f684df26743a2862d0e52324c51a868b184e28bc161898304d60ee48e3894f122e55944858a01095a12c413786511449324e5fb8a2f184f2dbc5ec4bf78e5e309a595c3e324ad12e63f889e717ee1e740208b2b139e12e44fb862d0e522cd45ec4b2b97ee267402082c3192626c44c184b913ee18b491b894f122e32945958a2e994b00fc020872f0d66309c36e8fcf1469324e01e803f003e0eec8354c27807e0104b424bf7944a2fdc61382cf1361309e5fb89c5136218a42aa879d184e48dc5ec4c2780320c743da894d03ce48d4323864514022874a358a3497ef27143ce8bd90e562fdc59a862914492fde5fb83bb139d2fde00f803d007e41ac4e74bd98586260a5dec6290f3a1ca48e49114976b0624ad34b2b887e2caa5b7c43f0c5a2caa5b5c87523092cd61f083b117792cae91b914b20b12c9e3d0970895a31e6c91e4a2b8e5e1aca511c7b520f113ee16a84fa8b5300f4020855d0be216a2503c03d008245424c6c645247900ee01e803b074a239e31d81c0910b18e48bc485b807e01043d388498e5e1ad2423c72923a92096269946288231044b4347ef9f120bbc7cc47e98ef21e1c2d546c18e562dba2f2c689124e21c48c245db8f4246ea2d6c47b0bc9148631e91788a3718b42d644fb86c64922208c01f05aa57d21dec9770c9225ca1d4d307074f4acc9f34381a16a16342ce879686c31f048d143338f725902137d3ed0e9a150c36e86c10a4505f6392931c80bb004c02e8d70825f14540bf40d5904a378a02ec013025e01740d88dcf03661f546f1405d825e004c00884370f221df402e81ab035a34fc6f185ab0af6004c6e78d3f025e004421b87930d221a5c3be8af504de) (ReplayFast.packedGroup 6 0x9448114f6f90ba08327a6c04f04ae022279fcf711ede0bbc7b947ef8fde0bac1768f8a9e733cfc7a682511e713cfe12782531e7d3dc617582ed1ee1439604693fca1c705740ad81531ec9438624684449f6b012c7da4309861202f286fc21906da0c42767c5ab186a52740444ebb84ba098c1884eb79d763b3c07080dd1d6d3b3e76780d91df53aee06f80e301b63aea317c6050c5d3ca60b081551e51437612e8263062d2fbe5f787e0a1b71c2438d84f89a871f2c3a794991a8526960ad89a4a1b313ac9ff449980a2126404450d5804a052a861c04f21853bce0218ef2a197056cac4811c886347b423c84310b55430e68b803103e60c624d2c15f02a63daa062c9a501893cae0aa81631e5542a6081814aa12f2cbc5a4509582ba4bec08e44f78e0e1c5c27b4343868652e2847c01f06021e5a844c29f2a810d3e1a780bca10b1c8430c9546a0ff4b8c442507982c25cd2835d22f006135ce16e8d72a0d31f0c2f0506387a65a92233c50908cd17960ab85e4a05f14248175061886a345a003c48d000d41562258030a0871cfc98a45bd8aae16f4b6050378c52569485c91c69c2f012c70b502f81b2119a816c4872825087e0fa821e8a4f1c5c3878526a04f140ca2c92ff08d104660ae82ed023100060229483018a00043ff4ff782c644c229ac48d2b0e14d27dbc1f30d92013c25286a91f6e0a845ec940a9fdf17e46804f579fba40341768f5691c3119449b88e121853f2e7d984d71d9d2fbe3da87b10f662fba7dac0e701113e3635493168a8b013c12d808886670b3c19942258f4241a4a9641f783ee08922a0c5450a8202225dcc7a10f4a2ee27c4c28b0d3a2c5a7adc1c303713cce7cd8f8d05da3cca7acc41d03ad3d0e3a187e12ca239bc3da8bee8a4310fc48788df0a413b967ac82ed20212f0e34e84910dc52e165e182cf17092e365c682cf1795175e2eb8ff69da30b641104a3984e20f8c1c645a38f2e28e42d1419585ca06541ce4eb1891e111261ad6670b4d30ce61a8c450c5630ca61ac6290c5a30d2752c303043d3a8e13c947c9d171294743c42d08b90406a148621020204b2741c4eb08b12cee1d092fd0f260b946cd46f98df21bdcb0c4b2f92a22cbc1f08b3a9cff0b5418940c381b256340614e7d87c649ea73cc25d062539be39e963e8ccb085c3324e6d84aa565239bd405017908e611c86e92bdd08761e094e704f60b5c9278737043a069415746cd8d9a4222734c0bb2aa647f229fc63d0a7d392e2a886869c7325343eb4b958e462e5451f4e3587ee38ce3a586610fd938be3a990612c72560a715c5492395239639e84650c922392711c543229d386e3cf898c94630f945184bff806600e401a8ee703623d6a5cad14b006e00e43cd86a291c7238c1da83ab1709238e5ff83af1729005600a88e2942700545094e17802a43ba58cc0151631384e00a90269c130054ad74919802a24626fec015268937de00a91f49bab0054a7c4dbf802a4d226d8c0152d5136b600a921c88ab005422a4d9b802a492a6c9c0152cad363e00a932485c300541704d8d802a53d26c3c0152be535ce00a9198832f00540cb4d6d802a565a6b4c01529ed356e00a95da833b00540ce4d59802a418a6a3c0152109067e00a819e9a870054a774d37802a53ea699c01529bd34ae00a94dc9a3700549a5427d802a09f268bc0152929344e00a90e69a0f00548f8418d802a0632680c01520fd33f600a933699f700549074cf7802a483230ac0150c2933c600a924699af00548cb48f5802a23d2667c015231532e600a9194857b005415e4ca5802a437a649c01521b124a600a8928984f00548724bf7802a44025ecc01521c12ed600a905496d7005486d4b3d802a425259ac015212d2b5e00a908e806300540184089802a0222503c745140d28c61158a3085130a241f283e31799029605284c694971e44b308010947f1e6c8214a35802a1e3c17282e304f6492a518d03121ba5942517c015094e432a10dc08709d64fd410d8460930701244c1457381be15ca515c72b16690fd616883f49453037c9994a25875e56d21c8c7b30721287601b9120941f1bd48d64a098056479a503c7b322e527ee3ce971283db011c0f649f78f3e5cc22f9c4210be520ae395882a93db0f6c95149eb8e26538a2c2c7a10b09279e39296d093c71c9498d432787be0c9a4edc7252a55002e0a9800a8977127425d483f81ce20fa4eac5672c45273e31996c8938f007caea49c5803e48824e0c01f242526fe00f930c8627007c1894319803e0c6218ac01f06291eb600f87ac89df007c27749b18ef61df43bf87790b3a0c2a0f6c1ed21d9268e3989698933b007c94446698e1619a23d4c72f29a50c363d4954c81ff007c07f411588524b5200bd58d27f9003e1869350801703cc08a400789a6002c40e80ad000e003c00b499593122646367919a9313007c9f14735802a0a7c57a80972a8206b439a498381c636b24c0c4d30cdd119e0a980f30b76119c9cf497d887e2e224b7c96f07560edc524496f951a0ec4525440f881e10347cc435186a20d240839502927700540c99337127525ae00a871922f5259e7688fc109a63ed24a8c3dd12a1250e25284570ddd223e88a931f20d9175e00884370c7a27b229fc8f304ca14fc398874d096a577c27980eb086e004486a82ca8753)) (q (ReplayFast.packedGroup 6 0x3a9285dc7bb04560f6485d9030a19b12cc86696c0908f1e7c4234945895e25122d1c7850b4549262a992dc88e311c4ad6524787d25a3a921c355059e0f64a9852318f760b4c49c51a187c6468482d516781524e6a51cca392ca141761ea83f49473417451c42e384fe0b8c0fe45238e221c6c2915071ad1e41c41bb51318e9a470c88d96ed184d446e38587130ec5438eb7b96789e6b3cac4d28f349da70a541654a59a2ce296252dc3551511296652d906314b133f667e86208217042c87142f9a2620be411345a38efa1e4c3c885a29d871e4c4dd831884df3b0c1378ed294d7028c88d4a6994d60eac1da8a6886f70c1c1bd522f8dda1bac04441f583ea5c8a910c4a124052ede250951e95472edc5d98bad111e2e8a2d2c5a50942489a4f6c9ed165e2a8a90ec2d50629484e17387ef067b422414f802729910416082833d029d47d63ac91f4a41f03ac153873694d729ac1d78a8ca41b07740ec83ed1ee5317646a8c5c971b03f40184b7f96fe2e32899d133107947f61b190b49ea30d8cb0b8e7e8a6f0a847a8400382b247f2000d48300021ffc41380030a6d47f60b28f649eef05840aa8f768f071e0c3c7834aa3eb1d7c16191e0a3e7007c98940c581b603128f8c0ed20a9479e0ab8f6a97571e743cd879f17554666250849b08692e261d883b917110dae395919886d30dac1b48088948b291453483b9149129161d783b114890e1e1c38938978709445e151e3a9220a5caef51e181da1cda881c733220547561f481da9e471c3c3838a210ec53c6e0b8880a8dd33c6c24884851e451b4e3a486e90da5472e243848d20693a7e0088491090a3a7a8e4c4d31041470e02580510a4944de2aa9136a3770afc1628088a35b0f54b3e447588ea3a928d3ca9314e22a9c530872907e92dfe16982d116fd2ab65de8aa5155a1c8c4fd51a1a0ba39f28ccc723162d435e3a1872d04da4c4492c90bd0ed6469a671c3e307e9336e39589fa875333ac66d8cd319c60ea467342fd84ba0bf284bcf3b2ad116b636a85aca04f1c4c38281ab035e13e2029c48700a5405e24390269fc72cbc86b90969ebb405c7ae82ed1fc5465e45d846aa32b212c4268839224a4aec099517181f24e2251ac8392c5102d63c98a34800f0384003401781c6005a03cc0b500f10d463ca835080ef107403b504582b645c26dfc3cd1b7d091682282449fcb162c7f242258c4e089235ac6470d692236127888ca31709249574a098786282286fc65d2a650f1e1e390de9e57056c7954e8389423a0a8c2c249296d45fe25b960a9d4b1d348f049d584be3a924b5c79312d512f625e89d4a2f71c94abf51798aee5a0a409c159102523d63ca88f4a2e71e7c93c517181be563a8b6c3d929f9356e39c8d5a9a371c7c68d516b907224928b3c3d907aa29ea790c04900863c828b0c4a328d93c7e3bc95e888cf122c2334f1b9e3e122c78d515b8e3e07f45fb42898512456c61783df17f9456e1448b729f975444766cecd0c8e19146404ecd99061924651496792ce3b347e5434383ba0d0c0ec515182c205547bc4245a34a091416c83129ea309748984f3d9ea23d2c1748f3ca29f056c7a5514b809e07ec5ec514985364b62898ced1044d29365268a7f14be2abc54783b1056d3f168988fc49f7f3efc8e196e29f7f3efc3c287530f96148c385893ea2871f041fd51418c7606ea816c501205944ee2588410a2633eec2848efca25b121483c4ecd89aa13447665123860209849665121843e1aac3904f698fc63da2796cf2d01c6036c7924f2d9de63cb288bc1ab0845438e30b950a9f1f53b42b74f2d8c6a44ac7968f8e9fab1e74b4e45958e0a59ba2c4c7e50e4113de20b8ff2864b0c942ca85890b2613dc3cb4325864a3f5217ec2fd23e5429e0e2926aa0ab025c05e41919c2618640c84f318db6535c0fd908c9da33b4418a4bd997b24154798506ba69e06548354ed19da20c425b5c7930f222daa830cd1706293dce07d962e8323064430b90610f2d04c60f1884d105e212c41c80f30262002ca5183571ee53bce0228ef29e5b18d4796912aa07b128ca8f5033810e40ca81dc07300de17fa819c0830bfd3f96251842d28c10a960b590a8852b0a9414a4fdf84ca3ed27bfc7070e320aba153c297054e1c82794cf291efd3f6624e847e9fab4b7c27a4fc386aa2f92545c26d273927b64f68a7b07ae2a2a772cee51fbd0aae1dc83b515dd0a6615582989f730ebc57c4fb38a1252927cfc15b1fe53cc60188bb508693cb6248848b20651fbe3f78f2d1e5e0ba47984f4fa732429ca0342eb85d63e7c7a782ed1fb13cee0dd82a303790bae7cf82eb05d23cea7d3c2ed21293e7e7ea8f4905de3ffa7cac027222d3e3e81e848520753bce0248ef29eff438c79381571e5d3afe01a803700663afa7b8c0292a913da61cb87969df7149424e90ec94973dc412782531fc90c963be8a4a86430c841928f9083db3ecc77d8f691f3e3dfc7d38fc31f1e3ee47ca809301f20ba434e842503d9446e14191178056068a880c5630abe57fa5b5c10d16d543be071804502aa517ca2850ed8ea611f62948525097a11f24c1c0e3092a3fca31ac0e303c6213c4288811130618d2873c509202d3d8e18f8f629e53056c794501582e2503a7e9c02908f9250602389409f17063c0184f73a02a09447e94f719fae) (q (ReplayFast.packedGroup 6 0xea4116452780221e143c887930f161a4c3be8ec3137656f49cb8373125e37ac2ef919b063a395c6a78e4f270e35f21d4c2631abe3a84510938d07521a1404292e9093e0b9c142831d29563adc2938cef0d2a19649f5893d109a20ec9788ddf1a7e37649708d70927b27245098cd3011a342a34acd5f0f0a1a4c34b869507fe19cc49e85af0062022c509884d11d2101c6ef8f890bd1101e20381ea942744944e480ab19a5101e2038e4687531e4c34886972a7e0c649c6400792fa1c3c3839725075210843b184051abe3a840088a21093e17ac69685731bb6337c7c48e77000d15ce00884370026370c20490791b450ea60d7897d1abe3a843878707143a1d8cb928a2104ca02041658a21093e34b400880390f0a0a14b9b83a90ae601d4b558a131d6e281440e9125102221340f18e768ae71e4c18b90bf0fe24dbc2b98d3a943b1c3c383876304c628849c6808122d125f631d863d0c6606dc0d981ad1439238e3c986910d2e2bd418c8b1911c64b644978d2091c71e4c348869715ea0c6458c80110d260a140598b6b2b7a352c5cc936b1bea238c5c783ab12f9287658c8a1d0d221a5c57a879306321a14320870f0e0e1d8c36e8aa29a4300446e78e571a9e369c6908d518af220a2691c011086e39c46e88d511b5220a46914aa38d224c9455183b91f7128761618a1c9b97004401c80131fe528766af8b191d421e4c348869715ea0c6450e892f264928763c986910d2e2bd418c80110d260a140598b6b2b7a352c5cc841326d62872209c413082a372a6face11143b373c0098a1c9b87370c73b81eb10a2235429d8dfe9b87004401c80691fe6235c29d8dda94271e148d18e748e331c5c38c8a13014e039c0e896df01a527ce131842125291b061d886c086eb0dd44f94d799d3e36ec6bc8dcb262a370a6f5c0111bea1a747324dbb9b76094c1268e0c9b77390c1258e269b6703ac184489f8f260c5c0088691173230ec44f4d2da6ea34b26b2cf7f00221a446f54a179aca36ea502c011275e4efc6d949f380221a444f98a05087e285a6b2c0111d5245146b24e539d260042677c011086e4bb47298cef1a422084727533783521a1a964c7190f260e8485a892f1aaa3ab26cbc011007220347f991251bb6365ca278cde9d5b004421b8dcf25da33bca2b8da69c3f387c7b94e779b8609246e34e119b9e058c72b4a1d9bea28747084879802210dc73b8e7110f127264178011086e4b24756811c935727241d789aaa64b004472b8d4f228a369a8c9cdc70496372a6aacd552649349e99b8d271bbd3a86008848d091e3a826afcd5f27853e260088437232537ae6e18dcf19be3e246f5533782ca058c6e553259bbe05646b84d75808e01146ba42a9855227526ffce1d049237fa98fc29f265d4c7616183fc94331afc50c45c79ea20d8c39785c68ccb072ca5545c7803e3d4473f85c7068e1f14332531b86c639fa98cc07300e2568a98acdc71ae201740088039270a203c4368e01231535e66bc8dcb02ae35c26bcc15502c235e2989cbfd07a630ba831c7572de53f36129824b049e3f327b5c2c90e2a1c34613922f0ec61284b074a8d82c23daa52cca5914fa418c546530da936075a849c7cd212516263e783990b11296e5508a5b14ed3dae0ab81651ed54c2654487b515b147e6243846923f214e27c9cf9b06463e4a8f3c085010e0dda749c485091e3a4a2fac5f502e53dde0018f7723ce3e82981c7c7069941ae5318ad907ca0f8c53d4199a0d6066401852fb97da0f645ad52f9a57a317a88fd11f07354bd62759436a5d755844504d93858e364a96ecaf315f22b7c58dc2b71635364e0268d931b1d453e284883c9fc300e401b8fe089cb1394a9c4f379e6e05848a74f379f46057479b5225a04a4892649d22f236d13e63ad84f919260e8a96ac03500663b0295ec7b517ad3cae0b69554934b3cac4d2526b85360ab439050258ef21dfc2ef4ff1a57a2eb2409c04510253f0e7e18bc68b83172c2e04fc39e4e191c79ad51b18bd3c9e5d38fc3187d26964d28f3502b23c9a001c16300053c4e12782511e253d8e7b18f6495b72b6c57f445ba4d6116a78bcff1204a0acc78b52cd892617b295ecc4706aa2faa95dc35517e11dae3dc87410ed54ac661783d516e54a261369570a46b32cc5f984cd16cd312e7ef852898870f448394aef8aae15546214adb95de0f9456d4c3b9896191c3228c3a9897312c61e4bf58d161d04b5f4b6996d22fd41ec8c5497f71edc3dd8bfa978f2f1c62950538f664a225a2c7b7197d2cce4458b44910f1a2c167822b06aa0f64443488b87ba0f6c599476b84560f64167835511150b0613584b305821db43b890532ca50b0625982c120e623e43b58b82851b09ac14646fd8e8a0f9416792350df94abe3958b82a5571524951c73109f14a263da8bf0a3531e7c5df4c15896245b2606c74524f92f1e5d9835517e52cfe60a8c0d167e2f1c64e91a8a4ff5b0447c8917168213345e6527d8f6619148e6527b85aa0c5a93cc1df21520772238c6e708e12cbe3ce8a2a92a305a4982445b92a2116c597526b87ae2cba931c2b719511436159850ca4b31fc46295255abe24962929d6e9128d493e3f88c00a4971fc461b4a3987c628e2904cc8b0fe230fa64ec22b2acd20264048c9c96af20245ab4ea58caa48224b1d5dd12c6) (ReplayFast.packedGroup 6 0x11aa3c8c79d1941079e0f387d68f17001c3a6870d0e3e5c323c2c70d0e2a1d8a3bec7bd0e9e3cc238ccab114ee2b3470d8ac68e2f222c59983e517a51c3e483946e8e0f05a459e46978776271234ad57b2d811a4e0038733213227ac855802f004e131a348ca8914a645b456a4659800e1f2c7b4462384e209ac52445c58b8a2b3230dc3af136d06669a781988be72b642f5c7f11541178656c8a7714a62b1c55c9253246d17165698ab115a22b1a272cab314be29b45478aa715520f8c27245bd9cde2fbc3a28b648b47430ca754573952a0f84544452d8f662b1a293c36324391396168907c8027123400944cfa5762ec2209d0e30a49102667e911c820b04144ce40758c7e01d205ac73301690d463c38350880f026c27243a98f662fea1bac77f1fc90dc62708bb683eb0a4c0fa42fd853a0bf2098c15b026106463e6819085b71e848bd4005808e001215dc7cf167508b624f8994825f00bc9a64119879a375203ac2db11e9017632185bc802b093c08c401389a60384a1a91270a7500468cb87fe800f00542a48013002a017433c812f0e1e1e143f380510e2e012c29687912db6001c30d801113f2135c03a8fcb1a0501d600a801300ba1c3c03686790f0a1f9c03a801d017a0b0c0bfc7f113d104be3c887852db64c64028804f009a001c3498eb31c423a5c2e28a1880bb001c3c585a300ba15244fc862d141501766f6931900a2013c02680070d263acc7108e97106a286200ac013263208b2009c0070e2e1e443498697002a017433c861b025e0dc400985490a8605fc9b58e0118ea18ac65940138e1e005402e87850cf21f9c03a87170f22001c30d84a70a8605fc1ff8d2d002617c42fe8c2721fa1fc461d82ba80270dc402e8015025e150c0bf8e9f0e1e34b41ff85490f0a19e43f380750e2e1e44003861b094e004c61384068027004c00880390f0a1e4c349869702a205ac2678cbb1b761fc47f94371973e005215dc01300223a6c702912d1c7d04be00a805d000e004401c86930d2e378c009854302fe3a5c0248485173e3acc1ff936b1c7638846dd81612b6d017602e801481ab46540f140158f16001c2d186810d0e04bc7098e4b0a92153c00a908301aa3a3c1d440d5800e005484186871c261a0409780d50f16001c2d190830d0e152474740d5800e384c72980111d4e35842bc80d5163206f40e095ff06e203c441a913881ab001c0088e970092378c0098d5f00721d8475997251786380a00ac0070d0e384c2a18681025e1e2c2d187850f221e4c1ba80150ce617840b38e1f216a34ac1b28e79034e06c438c401586ea01d400386871c26153c2a48e4b0d0204bc3c585a30d221a5c00a83a9081206fc3b0962515ea349c3f88c330bd6457c15d80d48813001c3438681025e06c420489f32e4a349c38c92a90fe232ec8af82bb1af1102600392ac8753394c003801100721a443498de31d2e3a9c009804902c644ac12386ef213e3604759437580ea001c3438e130a861524340812f0f0a1e441d486730b5e17841ba81bd06e207021bac3751abe1e2c00385a30ec25c943f88c330bd617cc20e915f2d620aec6e84375800e00446f18ea71ac21fc41ba43a980ea001c3438e130a921a043c585a3002a06f41d490970812074c4b58d230fe230cc2f982888813075c20e84078fe230ca1d4c0070022378c7538d611b72004c3f885791e9d0dd62bc88eb0751001e0038051009a1e143c8863d0c76101cb6d903b06e9101e00380730cee3c8a1ffc0ef094e344a1d4c0110af2123c00994008577394c6968dca800f0ea415d800701de1d8438787850cee1f9c33d87070a9e454cb12817f159e349c7298d2d0c663f2c6f38e611d6a38fc20a82531b950ea60da82bb800e1d8433b867b0d221c1c34b8d5f22a605fc5678e531a5a0ea41ff8405058e0b0c11082bb080e06b46e58d64880f357c38787850fce1e443c9877d0c46372c7e58de687ff001c38383a90cf619dc3b09153159e1c3c7f6854f112e03bc3c287e700ea101c31981b9002a0ffc61587f1113d0ffe58c889700ea098c2938089278a271c1ff89ed10f1101e0038707075219ec3b0915302fe394c3878fed112e06b447143a9800e1d84387867b0cee1c1c8a98acf0f0a1f9c31981af1f96285a003c00700bb1c1c3878b9f0ec5001e31d897d000e06d40d483a9045a10147508a210d0a0b0c2f5849f137634b42038d270e3215cc02e8e771b2d101e510849f1a5a0b0c4dd85eb0d0a1014750841f081201746aa8ead1b2e101c73b4409a3fa387a203c013002210dc6cb8dc3080e10244268249224a339c6cf89811c390ea600381a9036a25f431d8ea100220ea432c8d270d2a0a149ba8dbb0826376c66f8dc701c2134c4a0441392fa001c0da81a90752196400984128d2b1e4c4dd83132591104e6938ea10d0a1c649548ead1976104c6dd8d751b2d19669d1816d10163dfc0908e5b19710ea67508a210d0a127c69683a91a4e1c6402e92a91d5a32ec2098d972326365c32c86910d2e07ac2b9884d2a7e44941428a048cb333ac1258ce68753288404093a31efe54f2003c97d000e2c640dc8015075208b451086850cca0b0c24f8ec3148a33ba1d4c63d0c7625f40038b19002210dc3c983a9062a30ac9e2892f1a96395c9768d4f0af22e821d4c63312fa001c58c81b9002a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x226c2ab8c8e947b1c0c2aa8a3d14ce29bc44d82d117462decb5a8b7c94df2a0c5e48bc50c862ef2533ca67173a0eac5ba4a67876a0ebc5e04a3d8aaa1c0c5278a3d174649d44a78917253230b45c58b21099a2e1a527ca41173a0eac5c84a41876a0ebc6004a3d8aaa0b3c44d8a83185a49d493b894c92a3189431d863307be2b345e3870326461984b558e23240244143d783d107ee314c5bf8ca317660ed464b8a9316ce154c44d8bcb217630b21efc63b0e9618f4312905112a228f452081a107bd29063a590510c761c0c991863d0c820b0c5538abd14e2293c1dc923c947b18ec319874b20a22afa4a8c74b20a24c8c31d863d12a228f433b8543034229745588bbd0586291251ec74b20a21c0c34282c30c8219741998a3d148a2ab2199c74b0e5e4c9c3b186dd066629fc5338bef148d0cce2aa8a63148229b41998aae9483445447c89171f9e2b524a8c74b20a2254251ec74b07d60efca4290d308461c3416391e7133f1bbc3b142ab94fe1d2c31284b1222a2ef447c83fb121a232448b82ab16ee0edc37d869315c50aae1d282ab076a1ccc13d91ab17a9227e16783b51fa91ed63dd87b918d11e4e54c8aad076a29b237dc22b076a1e4c537463197ee18c401842738f6a1d145fd41138c761bec1398c5f2a0a1bec56c86fb04e6317c4cf863b0c6618f43128113113e53a45fe83cd003e155463b84b118ee1ca43998791262630bc16983ab24ea226c837894f0f5e1ee41348cbf2a5e1ea465e489f97fa007c7118c5f113e061c16b83c3112e31dc6458b1f16e612c41db916d13f632fc6c38fca913f317c63b8b1f076e49d44a39075208e30ba089ce2318be18f431283731e6a2db408983c52b7e0b3463b8c8b177e12c439483b522e649d44fd9001113e253a089cf3506e6317c31d87910c7a18945fe88970aaa31dc51e8a4119162efc58f84b1076a0b3c8b9923713f6044c4a7894d0c82232446d88830d0a45e4178852f0afa3e84101959908765b525b6cc7715ee49d44a3907518be2efc61791b316e52d0e1618b0c84e71bec1398ad8965f153c4458697164f0494613489f8c822cba139c63d0c761bec44f8625185e2ff4169879105121b04139499f8c661bec65b476fa7da1bac61346fb8ede1bec2f5499b8fe22f5a3b7c99f13361bec31d863d0ede2c9c5f583db188d2c9e1e895bb20ae1fc43ef90bf186e2fbc57e476f933e1bec31d86250edd267e31986fb24b1266e37d86330c76189492c85eb08b61dbe3b785550fe2388c97c9073187d1dbe3f88c468df71dbc161863d0c76227c560863d0c76227c319862512a25ac444f87e70a861a14320865720a61bec3a291cd15611bee4cd8b9f133e2d2c37d873d164e2c1e5b8932716d91f9e2aa8ab90e86191c8398ba10f6a1f9c57949518c662b3244fc3bf0f9e388c0c383e9153a573c1cf84230cb61e043c4809f12a2075a3b7c2c30c6618ec31e86250ede325c44f8e231581227e60c8beb07c22c2c63d8c650e560ec4136864724a91dbe319863b0c7a189444f8b070ae615543ce8a950ede150c34286410cae414c5588bbd239a0ec43a28ade960f1e74515489f8c7618f43128b4305121554711879d113e1dbe58390730ede1ed43608af296871e7431986251457308c5f98a2b16252ce659c83d316852bdeb5d8c03076a2e4a574cb8915ee0ebc5744b97ac02076a591cb9716461f6c5cd4c07876e27ea580c72b0e522c0205ac0b52b7d3016b91831297c709ac0354b3f82b644aa54fcbbf075e30ba54ec18723aa0efc1f49077248e570a54dcbbd13f6318a549cbe3187a31fc5cc8c0e92970f0c4e2422b953e08ac54d8a9d2062252cad44a83980e301493f8c2c94c32cfc61643df95262a0c8d383df14c115a60c58f8a84771d44903933508ee08ec2b48bf697f70f948e64bef87722ef25e9c4b110f51be62aa86f923992c5e392872d162d2f0e3209680976f197434248178d161d0440b4ba1966e1ed45cfd6b116962d9c8e68b5897330eacace4a7d813a526a52ecab90c862b1a115ca9f14fa08ac52e4b2f919245e2583cbe518f630445978b06971f496465b4b6b8d6a2ada59ec0e923790e6e20f84210735001e00390928b13001c2c44755800e1d5259dc00720c5170600385c09667001c9354951800e254258cc007241d2bd60038ed285f3001c17c4ad1800e5072567c007211d2aa600391f49547001c8f142a7800e0a9a547c00723c129d6003910294e7001c8f94537800e14da52bc007283d0a5600382949493001c8904a21800e4c1214cc007053128760038d429433001c842434f800e0d3a50bc0071f6d1cde0038736828f001c0a342a1800e0a82353c0070d4d284e00392c68703001c1c04a05800e4a924f9c0072da527b60038d9a93d3001ca4c49c9800e521a4e0c007297d26ee003919c933b001ca484995800e270228ec0070a39260600392d08657001c195430b800e0c2a4bec00728e525ae00393429283001c9ab493f800e499207fc00701fd24f600392de91eb001c94648eb800e24fa2dfc0070b7d238e00390988e43001c3904797800e1e5a44fcc1118162be425f8b410c8e1ca416048978e561ca4582488b86da0dbc695487985ba0f9c1b487c706920d2c09e8f4c906b10dcb5c47e78e560b023c9ca7314ea299c2668a568dfb1ed437e4425884a) (ReplayFast.packedGroup 6 0xf24199c71915b10be61f38a012182108c386943b0ec5068607f863b034218cc33a9201279e19ec31289451df62b345448ac1158e297421d41a18be600ee07f867b0cea189431983330f9e18ec9e79033034218f41df82c300765114211839d0352062c8ee83970d2e1d34a58852505f214a21cec39d037205bc09685ff05ca12ac3c283a0873b40cc97e90b30f9e4ed4aa080290502026c1d08b3b0f12455cb7185250d2d00ee16183bf003e0b5c01d81a902de4bf41ce83a11ed6107c60242f9a2a613ec84e86cb0866456c99382f88d2f5ac456687e7158100ee34b81712876255c01d41a18cea068456c403b803e0b5c01d86972c1e07d41cd43338c762b0407f86750cf618cc47293cf0f3a2b64566874b221248043f682c30f12251420f841d1df6297431e87b50df60ccc0b78314928b3efc06948e595821f6483586330c7a2b1c5318acd181a2ac2471cf191dc640ac814808d0025221e2c08175243d11f63a6847c90131e041a447a9969a2e9463983b316091e2e232805c8d6b154c472447995762dac55d86b50c8a2ad2158c0ff08f20bcc319863b0c7a196c15896f105861c0c5748c970efb3284632898d191d11e633b864101fe18cc31d863d0c4a11e432d87c70cae17143be801f05aa0d8cb04957907920b0c1e882c91cfe26fc736834d12fa1c2438887630df61b741b5878b15b22ae45318a530f271d0c160478b98da308c5898cb1076226da3bec63b01fe19dc23c86250c7a196c32b85c50c821e2c16186908d2729941fa8a788d231a4c3be86910de70f8c53b8b2b0de60fd23c5c6330c7a0b0c31282aa8b8b28041df83e70e2a35cc87b87ad05921bea23cc64101fe18cc31e84792de2485c1e486730586271c3b784e5952a5c042e244798c4a18f431d863301fe19dc320847909ca19cc1618105099b0f9c266477d9722302c5f78af889cb388c15882c309c91a4e44b89d915351396348877d09ca1cac3948b0289cb13941f1869307ea2ec23beca9f177a31da349c7b30e8a0f8c1fa91cd17451a465a58b2917de2b7a272cc1117222be41dc89fa88f3189431e863301fe11e41618b0109ca0f9c08944e58c7a18cc33b867305862c043128113099b1f3c50083bf0e1a1e2c87b9153058e0b2456b41138226308a23cc2c305620aae6118b01022732dc5d98ce316cd04165228bbd09c903fe155811306524c8c319863b0c7a04143de90d32d5603fc1fd89950f7a007c3d4874b0d26221a115c01f29e103fe86987bd0c7618f400f87a906524c8c3e5863307920b0c1f580ff1f1e42343be82d92156558c4f586e708f200a41418b3a81ff00acb9180fe820b0aac0898329264618cc31d8625020a14bc33b854f2212441423f87890f5e1a441158ac107ee13346478a6117d6311c5ac880918f513366228c95191a2fa463c8b57182d08ae319863d0c4a08ac5668a5d158e2a2421dca6315722b5464e915c84571e741e883f70876155411584cd189a307c5f883ab253113363218c3f18222e645f2422b887608ac1e684cd189a1e4c63544cd887608ac266879315062e645ef4793977a0eac20a8a3b1f7913362aa879d186230dc82688f911ee232446d948f268210fc62b422b845631342668c6a845708ac2668a8317320eac5788cdb17b513369438bbc845730c461b8b47209a2ef447c822b122e30fc2668c5a8877314c21d8ca28d23153c1e4888b164e0c52082c1130d0a041433082f284572bcc1db83b11781041631e863b0c66044c991832905561a143308105159a19043a587cb157212cc471822b14c61e4c3f18995231a222455887290d21238e55c8ab1177a25bc39982c511d61d8c1fd822b14b24b9c20a8faa91131ccc471488785ae0f0c504856f005e205eaa197232a4a0c4a3c9c3c3242249340d49535138910ee5f98b991845041608986850cc2190415593230c7a0f24161843b102e3fa4b8881050f261ed240bc2c30cc219043a5863d0f121f8cb77836f05921bec40b87b586d61ed45314817879249c490281a903ea0c623dacab10c4612c488a8807102e2b5221dc1130d0a0ca421d47938e961cbc3b1841f0dd658cc613443b8586198499186330c7a10ea37dc72f245e1d8a21dcb0114c62b2c55b8aab158a2a1c528874704d61334345894487bf0eac5de42ab8556044a194c543176d0aae1ef863b0556189431e8951147a0bce31d8ac08557189431e863b07be254451e870326460aac9008685221244142a1854f0f5e11fc17986fb14fe2a14b5a8a8085e70f44297855506e61c0c31291b50df61e4c11582f314da297c4438aae85e749d44a7894d1192523cacc843b14ee222444182cf06aa47ec19482f31a3a40bc7184793977a1ed237dc22b076a29da155d3230c6618f431286410cee19743c982ab0df62ef45ef46fb8df6299a155c7bd21a64c9c1554a6796f20ed45e847938cba19dc320874b264618cc31d863d0c4a299c53487bd264e1a4c55687930aaa12c48d788f914de2a4e1da8a7187722bf2537ca6f076e2baa537cb2315cd29a632087030f6a29a45de47b58aaa298c1158aaf14da1ed44434a698c4a190437dc555235e23e448b86fa94cf0fec7f487af14d23f545de82d3170928f638193230cc25aac7119201220a1ebc1e883f7147a29bc5ee8be717c2299cb5a4a6f947a298438182d3149e)) (q (ReplayFast.packedGroup 6 0x19c69258c768cd71fc462b45e1aa0a311a2a0c7c30ea243fc930959b04b612ac2fc808901ce3f2211dd26121fe096c2f0813d0a8208ea194c6e52ac50a5e1aa823c85274b640e481b8848703b405e410dabae19c482087cb24025bec882866b0ef21e243c3966b0c76043433586712402575c3a983290a864f3c81982f90dde0b2c3999152821b150c8e1872f27da1bb4375824308fa147c0e481cf1fbe2b940b78ea3021a27b45fb82970526441c4b1943710911f4e2aa889a8fa3007c68b8796899f133c626461d8ca6187222dc65308b6533a2b6c3ab1351116e8a1910485e726243cb42c184e2116a11ec23d176629dc32a956b2aee18cc9d996d903122e8c2b68681074a2eb4341861f0e5218b4a8c86930a5e12b40dd9167129d08f61798bb1047a42fc9918bbe847b0bcc5d8823d17465a2c53b423d85e62ec44d9823d174e150c32b83df0d0908f61798bb126462efc11e862b0e521d0c3238b2905820b0c575423d847a21fc5c842f3847a2e445048bbf0c8a1ecc1798ba32362201c4af8e7d16510bce1798a09177e1ecc2ab823d17222ca41f19073174e5be453b42f394122efc3d986450aae08f45c8862b0c521f543e887d317462eb41798b29174e0f8c73e84b312ba2564b3687732bc1282653b8a09007a2e72504c23d17220eac33095e5165248045c082b7177508f6504823d177d282671a8a76936f17f4b7049b18bba40942ae965923d126be1e891fe934f1ca489d4001808a037400043018d520c0456789c11d15233607d814b297223324cad07f022d25f63ac8af492df446c8834951808e475a4a2c16f2a02431c07d90b52142170c539492ba60220f2295c52b22e1031e063864c923f0c8c472c155252d238e0248039090a44aa38bc71716d123362e1830a912730ec62a8643189d21e606d9133233d12a625485448b4b15742d2409d813a4b3a400c51523d91f9ea5c87e68fdb431c07d950106720cb44d887e78b861e5a3f2c7370e5e532a3dac26715ad1e3626494568ad315a4788901f0a06406a2b4c5691e16140478645698a0e439a10ac56904f60f1448f8215017618f43c6953727ba5b72228c45109e91e3631e83c504f6247c12e80bb2a6e049c6a384f50b361a1a2b4c3c5017609ec2b492a68b2b0b940c591da8ad30f1468d90d1017618f42ca81bf089a15a23bec72b180d1bce7f487c1220a1bcc3a7c67501fd1bce37987611be11bce21182c91a264ab2349c62d24e917d688a88f711b65b94177858487df1ca45d587d6834703ac98f41238aee17a208fc04301be00cc895403b858617d41f8874f07d60fbc531827126461bcc34983d1023e4f3c3a5803b024605bca6285ff2c8e1bec8f596630ca60dac56a8a4d17a62b32091c69326461d3c08f93cf07de0fc41f5841d00761d2c9158a630de617d420f8db1037a58f47f681750fc6194c36e81232c3e2b5208fc3eb07de0fc4349841d0f96147c07f87e50ca61a1c07782c71a561d7c2a487371b6206fc08f89e903451d3e20e8693058e0b241f7871901fe38ac3438d2b024e36c238cc5fd0bf6309a379c3f107de2a22365c5430cba1a0a34bc79d0b8917d61f583f11529147e07f868082470b1c16482c30e9e48043e58f951ee229aca6b90ab2ac61b943ae8b3b0dce2b5c50c8a1d0a3e1eb409185f48d270fc41f5896d0d260ec416189848d270fc434b869312c91a5e1f783f112d11a4eb7f82b712f51a464d382b7135d19fe079857b022d199e07f867e8c0f141c82245e1809a460a2efc62d0e521e7416883af23f638e22e2c4b30c5244da2d3c7472101116e3db845a8a4f0eb41f190d68a1b1cfc34584b30e5609b4545928910b2251c303882a89f707740ec814507f913968d08b4a899b1ef4a6744738312199a232c89322ad116e232868b0aae12cc49b86c510b22334286907a88771a2c3db924912650ac67f18bcf05610d2e3bd878d0b4d0bce31c84b5255618e425a874d10023fb407594770bfa38aa158c45b16723f8a0acc15901e624942bb92be8227068426687c70c4a0b1c16182c907be18f431d8633022619dc2a1854f1a5610ec1b48879027a177c3ca834b07a21392089c1a107be18cc31d863d0586133431286850b8a19041588657264e11cc1b5843b05e6044a272c4e509f50bce34882f289f72a5c44b869289cb2b345608ab914c62a5432386f2899b17cc0d080ff07bf17e42fb8c2686670ec458f41a183420ccc92286330c7618f43e08105221219045668a9515622b041ef8aa088e3493c1d88afc866704142f942f98956446cb7642ab82d64d742ff91070956446a082c1a12bfa18cc31d863d0342189417c85430aa2153c1b4843b05560efc08242ab88460f4416185e0820b11e41d283cb05561c0c082877c85f30be431981a10d0a0ac4339847108761334199443b8792271c613433385f21a1415882c3264e0dac31986250666044a1cec3c90a4d0cce17c86850586190431d863d0c4a041417942f98c6618ec31e81a10cea19ec9e78333035206bc0d691dd0a4e0b0c17c8f951ee22914aad88e308f214941cb96e30e3624ac65293270f8a1eb43cb43338c7619ec9e786750c6618f49398333036a05bc0d989570bfe0b0c255913108f2034c4718a45003e583c2724333a4e60cca1cbc74d0a510cce1cb8527058629141994397874a) (ReplayFast.packedGroup 6 0x5afc28285392226234489286e111b2236c886894d2a2a1f5c14593ae8dc31554313843f0b0a057c2be42098e4a2ebc313843f096226d44dc9115111e4744b7288f911ee094424b88c911b61364936858501c2057c406806910ba248c0f791132b8a1b820f7c1ef141e082211bc23703f927362b182e50f2d272e09381bc937b196c28f49b395420f5c54a48e18aa61a2c3db88e08f431de4a3c427984f254ea307c7a1237215f2197c32f1cfd1836306860f096231924d6d551037d090612088e893572c640dc493f85ba24fc1a681f3014526a61b282191cfd26863e38a728577061c13d82ba820b0414343404180e61d242a78040933f00ecb7749298cc2147a3e8c929042911de1f99056847711dc32b8541047617722a0c6570a8104de0aa912f026d150623b8540875b05ac4b9433b875a46820fdc33b03f642aa00ec01d0fa11c6600e87188e9f00743a74667803a199a28fc01d0a3d085600e8214822700740894105803a0412318c01d0c611bee00e86fa8edf00743b7488b803a222a1efc01d07bd03fe00e80fe816b007405a4999803a2cba0d0c01d0341066600e819887ff00741ff4997803a3daa27cc01d09f1264e00e8c92931f00749174409803a10224c0c01d2c490da600e836892ff00748dd497d803a54324bdc01d20c1064600e819092f300745ec4977803a3fba15dc01d057525d600e8d849277007449d4973803a28ba39ac01d0e69244600e891092e30074576496d803a38224b4c01d1bf9259600e8df68233007408c4929803a36fa47dc01d1b59115600e845490930074b494777803a363a3b5c01d2a410b8600e82e08cd300743344753803a3632379c01d1ae5065e00e81968d2300746b64637803a35a20cec01d0339187600e8d588c2b00746a345c5803a34da2b6c01d1a65143600e8d2a84fb007413e450b803a345a23fc01d1a25114e00e8d06831b00740c643bd803a3402194c01d19f50c8600e8cf6861b007430a4309803a142a15ec01d19e1085e00e8cd680eb007403a419f803a0af2051c01d1949022600e892880e70074613406f803a2fda036c01d176900c600e803080a30074044404f809e0c847c9404f9ec63d9a026ca8d00063e82025c3c326460074025803b05ae1d2c9338731009a4bf4a7383a12156550c40b871f2a4a0ca4189825d0596351c9a394470ec5013600e804b05ae007c398874b0f960e644f4819f133a1c8425b804d0f7a42344f589810ade04ac861404d803a1f2c3a5873107321c8425b89e900760b5c9338d5b003a1cc4aa19525062a0c4c07e825d00620b2c6a382170102267a025c01d05ae1d2c93391051fd24844869926f11f64d3c3c380a30cba3fb4379801d102e550c229952508fe0c548bf8b8c80431d2c390401d809e150c036804f0a92007402887b3009a00844cc897313de1d1403986550fc2477c4ff402180da013c2a4801d00a21ecc0268021009625c44cb88490caa272c4fa83e31cfa12cc2ab907312b225d4874889d267e2cac0ba90651359012e0368051009a0074025965112b243a48d8897f0caa289a025c06d0096008400e87d900de19cc4b2830907ca25b4b02896880df008400e884913420f8c4e8406d80da0f44a89897e80db013c2a4801d00a2013450189f92ca2256487491b112fe1d4c51340518096287a026c04b003a013c026854300d9013600e804f009a1924028854313fd0146025804f0a8601ba026c641009628543a989768097012c2b2957712fd012e028804d1432177400e85f10bce16bc0108405009e012c33d8a0b144e150c3ce86291406191c2e28fc51efa28d44924309803a0f8c4b2417f898e25aa038c2cf0a1901be00e86410ea60ef2036c6450c8e27f2011cff10c522f1a010c17f003b290c01096ff0f96013c037806d003a008c025804d00e2150c2a4874b264625fcaf28e352d5619843a981d906f21de43d79105098e05d41e8861d0e661c84134876112fa0a8498792f7061215b431b879f0d22279418689e08d2318dc3488993185a1dac4de46918f3e0e3416890bd13661dda31bc9a90d22263a2b6c9ab076a15b230ec071004201b416543958c661872186c9dd2d6a277a010c04f0a860b0c3a590512bfa013c2a496ff0f9601bc036801d0042008c038875f0076441433b865323221c84134828324e20e540ba8ccf08460ddc183812b061a0dac31b49758c5618a44f846379d1e25cc4bd89790c6e25d24d9ca270aae287a4c2c3af113501ce1ee83e313be25cc42489cc809f26cc27f804f00da0134039945b12fd01ce0398a0900e60b0c5218a1f12fe26844c288492c4227440ba83b11471270e2f391c480e75234039404f809e4c8c039c97f00de01cc33086830d0a18ec2ff43098d121a2c516404f9366282452184ff07a2014401089a1009e18ec34386830be2287cb288959113a28744e18a31146e442c1618309130a53644e84a1d87ce41244e88b2b0479013e1e88a0b143a189431e863313f2289c323855520e609cc3d889c3009e28da50ec06f00e61a1c34185ff1433196c4bf4a0982fe290a4f6c26b17e926ce50191c30cbe25fa4b1c01f065639fa43fd0090a063c1a424c3e9030e5882184c7870f1201bc036807100e60efcae786732bf6064c8f78309037d1d4e025804d2cfd013e028804f29991d460df96430381))) (q (q (ReplayFast.packedGroup 6 0x18c664868f0d1a1a2c344817d216a15c42ce858d0b362b447248e4508160664707823110ce2194458884b088a01840f04199867e0d141c0417d80ca38a418e80630d1e1a2c173817d10ca08c470783411c8a102c1ad8805109e07920bec0651cfe05ac031884b04ba25cc0aac4811ca101960b5806319921fb41968335067205141c08e0f10b60d94183812b008e4f3c72489191be650eca6280390492394431a8dcc80c73324347868b00c637340ad816302c205546a68e551c5235ec032831d065a0cd419c83811c1e4adc0be40659b9a05546bd815b1a9a03ec0b08e2902c63954032815119921a3434586891ee623349af85af0ae2166c72693ef1c910656284892a82fb1a3c34482e7060e08346f9417990361202088d28b041903de0ca819881231a6404887310a9218f407b84b52a96178c1bf93590cbe4ed4b3c40f7812218f434c860101ee268c31e85490d0e598c9d0963b00e60f7c0b586732d3606ac7ac40f7822202440bc80f70a9218f439884f3017243ec88d40f78122328421b8629177e155434c8bb901ee270c2be4179812218f434c89a28223024434c96ea81ef236c4a68a3f15ee085491b83b515fd02460be80f702ee306c0488477158502460bb8c6501ee306c0be8111012205e49968ac282f32fb4167862b0e4a12c43d18c49076a0d54aba894f129a232444182f126e207fc26e80a904f61ccc8ac417782fa05dc04887a318ee189c2aa843f03de15f42f384b104f60f140bc91150c8254b40ba91db05ba147a0bcc17911f107be1e2827b0c4e12c446e81798e6654ba0bbc17d18ee03dc14281110122274c4eb82050586300a07bc11101221e8c30080f70d3605dc4a3817918ce56e41d787d682f305dc4a380910d3207da0bbc11101ee1a7404882010d3600dc0be82850d32443463b84b103de28440f8862b075e07dc42391af129e05dc0bc8559046507c60f78a11012204440be80f718ee41d434e82010d3600dc16882850f461a64344820703e2215c2ac855b0c12180c25882d1075e07dc1c7894f04ee08ce46487f909b2137440e80e1015507c650884b1221a1db431581f70c22253c0bb81791192136426e849501c207c49d7420783de2844048811102fa03dc63b84b1221a1a74100869b006e0b4414287a30d321a242ab88570c5607dc2dc8611129e109c0bb817911921fe426c84dd103a03849d741ef8122044407b8c770f461554313869d0d3207bc2be88db129a07da0f8c81d11561fe421385010d7a11b20f7c091022203dc34d869d18ee443488a862709621a640f784d91192253c0fb41ef8bce2f0a07bc1ef04e22d340f8910d03de09d413b87010dea0244168817d050a1e8c34c82071422283431583af03ee253c4a6890d11061a8c17a82f10872057410480f701ea1842104c7fb276d081e3448555087e189c4ed925113c65b9442b860f121e16cc46588df09b21b840708241259907be048869903de15546328207128e07da103c1ef0aaa319439284b1141a28442ad855901220b4408887a30d1241d4493862b075e28943eb838f129a05e444189f705ea094c0ae8117105a21943fa88150d760c7c15a823283df024416887a30d1207c40f7885683e3024434c894703e207de31583af07dd07c663382d1075e22020f7cc770f5e044434484b10e4a249c35c87250d1212c4493873b0122443416881110dba1e8c34c862b075e0fbc3088b95129e25340bb8179121a220c92886a305ea0bc45088c9f0872057408b86d5105a08a40f887f482fb31dc650809116de05f46508627087e1c94258811101221e8c4c3898b13b207ba0bec20902fa0efc04887a303ee2c3410385f50c822a7452a42078c4e1c943eb89a7129e25340ba88c911b60b6a0fbc09107720244103820902fa0efc34c862b03ee044c8ba8fda83ef0efc0fb420981221a646338b05040e082461c83bf0c520ee455981f7a222573c54e81f70e9e3f6a104cb050122319c34c8629246e253c43a87a882fb02440be8b0d189218ac91b894f10ea0ecc5ad417d812205f45b78afe82fb0444048817d130e262c102c627087e1c9425887a3076a07be3eb89a7129e253448688c911b6494426e948f0dc20814047849501c244f20becb6f0121044604887a302223194392862b02f605f462483b50fae253c48686a10d3e07fc102843d18ca18ac62483b50fae254c454894720ea253c4648b0d15860ed4399862b141a28445ad91b3183609ec1e2818722220aec15791db17da4bec63e80a9059a0d54acc9173083214c459f417d8c5605ec5a14111822231da0bdd593246d0446048906d0c4e23fc4a6923720da243c46f85850222279c484910d2a5a023c31387a3096205f407093af1032211430d817a81231a643448ba5175e12c4313872517721554104809113ce41b42ed817d01c224244878493221a237ca9685850dc2023c07a958b105a20cc42288d5103e02ac29c850502f609b44934091974a2ebc313843f0d322ee42aa809111ba15f42f382090c8207bc1c18ba883df2ebc04888f92a5a23742c2869917721b84ac5883711e210fc2aa86270afa125cb6085ec81232ebc3928627087e12c448688c924a21364936825101c212541458091141e217c0f7428b975e10fc39288c924da12c431384d901c2243492882090d322ee44da89b90d12) (ReplayFast.packedGroup 6 0x2be00a8e0f00ca395418e868f0d1638a4125823110ce22c40f78d4d015e3924100c48f01c102be71480151c1e092c18e868f0d1608c4433885d03de35340f88df3243a019472a886f1246041c731882f224a018c2528f8d0d524b2c142802f08ba4ffc2b884c90176045c676800d015d07c6347868905da08320f7c0651caa38a418e868f0d160054707824b046221bc49181071cc621944258cc902ce04f47248197216a16442d08ad11c8a3734031840b03d6035c1328308832f129473f830104c21aa4a24413d863a1a3c34580151c1e08c443388b110ca011c0328e5500c61a343448039091e1ffc22285751cb206cc067cdcd012f037c676401580ca3954664868d0d161a2419a833f068a38a40678571002a059c4e08e49091e111445b88af1162241445d884d020e398c04b89890f2e157452b822d1c9a11ac2d88e5f03a2373468f80db0299025e0328e55066a38a406785710d121a3419f8345199200544e08e49091e111445b8905020e398c458884d02ce0d0472280631be6093c6e6840b012e035c0f0409784b62b5c2548e4d1ca2012443b4015819e0d0472283351c520d1419f80651caa0c746a6921d002a224448e80971c92041c7319677046637ca083c68b0d12094c24b86de812f0194067843722c500566a685711c523954664868d0d1220bc42e88b1002a37cc0f9831b0f4e1e5c03680971d62392204bcd4d1caa163c72c928f1b4a025c0e040cf8682391419a8e2900ca395418e80630d161a240678e6304a6125c36f8923113208041af40e18d1a1a242bc8444819f041c0a18145027a0ef472880cf0ba639340cb80dd01c207ba067c107019e0d0472283351c520d1419f831d19921a3c34489a103e21e5a119c88d0403102c6e64107819e0d0472283351c520d1419f831d19921a3c34481070f2e29cc0f8c989216a37cc6a682ed041a2174448840d1119041e1a2833f19921dfc08381f1032e393424f899083e307c472880e31b9907c606b84a91b9a04e406f80db03df33b49da8d1e832f019472a84890092033c19a8e2900c633243478689032e392450b8e7f1be642d401b8d4d101a0bb47b7419780ca39542448049063a018c34686890072167c0348895117211142bc835d1a9a0b9c85a40cf84b60cd47148345067e332402f80670482093c0838df303e6285c3648e4903de08b40cb8e4d126a08840b386eb019d07be3bf8cc90d1a1a2c2d785d1128204f472f8e4d077a11ac72888bb0a02233c29c4197854219a421940cf8d1a1a241de8fdf00a2394468f80eb0a0633b4269853480cb05ac0f78065019e383c19a8e290482094c2e194391cc5033e03281ef1992092c124824d019e38a46f98e630f8e170c2e6832d09561a9a067c24b049a38a4a1d8e6280cb01946e6831d0d1e1a2c0cb8e0f0462219442581ef02d6018c24081f080cb0c74347868b032e383c118886f118a019434685af0b9205142e68e5f1c9a50c42378e5109fe142468f80cf167a06e20cbc1971b9907de2e68e4d0092018c0be848b28a5065e1a08e4500ca0cd490e8e2903de35340b5831d081608140cb8e49094607dc9cc884b109e22ec402888d1be605f410041f782d617fa0cbc16b032e0cd471483411c8a102c0f780651a9a00d42bd8e5903ee08cc024935d1c9908ce102806328723fcc2488e62840b038c728825712e507de0328d4d006a018c2e68e4d009212147f980e304e9065e19a8e29068239142058065243a0d1419f81ef1a9a05ac18e8cc90d1209dc84a82ed1be6065c3cb89890d5a4d747318e491c9a012444288af116222ec43b817d03e35314728419784aa07cc0b5877f020e170c52b943926c2128c2169203032e15ba0f7c0651a9a0c74664868f0d1615c46e681ef0b32162c5098ad11c5248747228241081642541768df303ee08c40f88e0f040359dc73141f790ca58a20f7cdcd0ae201946a6816b063a1a3c34586891c9207dc0f78335040a383c100823110ce20bc45894c7110a03c427e8e4c83df392411981f71b9a15c40328d4d063a1a3c34586891c5209040f787790f021e9c13b8e0f069208c4433882f1162501c4428da51c9a17348534277863a0d0418d8e451be6102c7d341ef9c9208cc120857100ca0c74664868f0d1616ac0f7868d0d12219c45890e104eb19ec72842419992092c129824f1c1e398c6f9833f068a0bca119cdcd0ae205ac031868d0d1208cc1238067088a22c44b9884d02a908ce2e181072a2e37342b880651a9a00d40b580630d1a1a241198445116222e441b9407298e369400481c3101a036c68f4233891a1244103ce51077a398a102c1f71b9a15c40328d4d02d60c74347868d0d161a2419883351c8a383c100823110ce21a441788b1104e501ca6384451b4a003403081c327f2347a100c0630d1a1a241238067049a111473188b112e640544268e51080a49020fbc57100ca353418e80630d1e1a34345868905ce487419a8e0f023a20b44198865116a08c4033844483e30c74664868f0d1616642c58a131c52094c0f7c2311c1e0cfc1a2879683334b146d2417d8d1a1a2c2d785cd1c9a122c235406580ca05f46e6406580ca38a40b58cc9048e092c129824f1c1e398c6f98973067e0d140cc830109562b3c7288e4900a23ed42e180eb1a3e08b467691c91c9905f60328e29063a)) (q (ReplayFast.packedGroup 6 0x462c6f94017811e03e43fa4015823e00540888da5038a071c7228e5f002e35347b980650b5e031c7264017823e04446d281c31a3e005c72481231caa123c6e6806301c222c4426919e8223005c72481231caa123c6e681111a9a15e407092e3280d044600b8e4902463954247811f002a1a3434586891ee616bc0888d1f039e39140328e4d084a22f445884450aea051a032c0151ee6373403280e31ca2126c09e4065802a3dcc2e985d90b5e005c72481231caa123c6e6806319921a3c344806505ce007c56789411be60bec714840b049e527c0f44111802a3dcc2d7814f1cbe005c72481231caa123c6e6803900c63324347868d0d12010c06d806505ce007c0ca8e4d0bb2174c4a08acf05f637cc714824f0221053e00b8e490246395408f8dcd002a074468f8d511c3e3532091c11f1b9a005c7248039002a018c0b58123215236940a78e5f03a2347c02180db012605f20a7c16b002a048c8548da51b9a3dcc6a6814b01e200ac016811f002e392401c8063029e3934b2a849d09fe21e468f945501923944028848d01c6091c89580472156383a0a7c0630d1a1a2c3448485132a15ec72c867b1ca2120428093c11095048e0b5811f1b9a005c724868b0b5e17242e785cd1cbe393424284251156209c48180c71b4a048c68f81cf1c8a053c3ef864c829f39146d28e4d0d1614047288e171fd21b4c33d8e59030218143ef8cb48247036c8a740c7802e3924242868b084a22ac481811f1b9a018c0e181c51a3e391428480c6823f373400b8e49002a018c34590c7023e3954852922b0b9a16bc7268485084a22ec0de884b0cf6055208fc015218e353400b8e4900c6123c2bc80e1116222e447488370bd2501c2d790f31b490046346868b09120042057c4290d8e1a94a2186cf03f2462439040179b9a005c09d8e29002a02bc7b98d4d024639541d682a5048e09746d2811f1be5048e00b813b1c5200540578f731a9a048c72c8577029d066612781f1256652a20a7c5e700c61a044008e4d0912053c2f741238bce03fa057c017027638a405781231ca902be0b583ad077a091c12e8e63015e37ca09dc2630331048e00b84a1027a35342d7801503d6048c24b8e63077a04ec0f741238bce018c091814683df0d4c6a6801700c6332403384891c9a10a436386a503de37cc0f8885d109a467c4e48d1e83df10a436386a927fe138429b41eb802e053e4778905020e1d84731413d8b5e03bc031816713020ef40288e291cc6091c12e8df3015e3954081c4970e1e041a061c1072986110200bc0171c5204f406185af1b9a394472a849301c600540818e1f0ccd040e72a8dcd002a018c6a68103028f03fc72c4103806a15dc091913911d223b489a8009105e213c7f5811d06b207aa061cdcd1ca2038c00a80630d1e1a347b98d4d006a030c68f8043029e03c40818da50126051a0a7c0c31a3e010c00a8f731a9a00d46e68e51027a395424980e3002e38a4031912900c63324a5688111cc6093c1258df3142e383a061c1ef19da00547b98d4d1b9a394409e8e550926038c00b8e29012a20fc72281f70186053a0fbc40b006a005401590ab1c1e011c1258f9e83df00547b98e51015207bc68f81f721e606e20fbcf731eb507be6e680151ee6353482284ff0a0647b4726417d8d1e1a340a580f1028f1fd4a26413d9b9a005c7148e51002a018c347868d02d6128c09e8e6304ca3f7c1848d1f01d6010c6768033011a051c0a58f7301e2353410485710bfd051e34685af0b92173472f8e4d21ca4bfca18413d82d6038c00a80630d1e1a341298495027a37cc12e80511f6a03ac68f8ced008600cc979808d03ee1fd4078814a827b094c00a803703ee0a947b98da51a9a047e1d381f0815f00dc345868902fa07dc22388c2802f05a4131801712ea132c24c8e63094639346e68e5504c6132c2418e51002a1a3c346868b0d12038c0578d4d1ee616bc032846b05ce0c1c45e8df310ba094410640af9ca2038c346868b015e33b408f8d1f0a0647e208fd3b5002a030e0e88666815f043c72880a9015e347c7ad8169002a43ac0dc40af8a06411200bce5100c6039c0758dcd1a3e33b400b8e55092602bc08f401782d2005466480171a9a166c46640178066023402180630d1e1a3434580171cbe500c6d280f5202e0824726857126b902be03380eb19da039c68f808d1b9a035c13181691ca200540578d4d0c0e397c1bb8cc905ce007c0a381c726aa3692057c01519921a343458f730b5e019400f82fb1282393423592ff27ed019685a85711fed005603180151c1e02bc0b483311c8a04f47248065048e0934731830901ce03ac6e68d1f19da0acc0614199894203bc2654065815e05a40328e550332124c24b820683330c74347868b002a383c1188689015e0664437892310da353401a813d1c9205a40238063101e035c4ba86df1cc5066609e8e49015e0ce419680151c1e0c74664868f0d161a2407d89c1216a4bbc1738df304924ae209ec0af066239140b480151c1e019472a831d0d1e1a343458689091e06646a680fb027a09241268df31cc64bbc2b88445116e22bc43688bb046a0acc68f8fdf093e393423585b10b5e397c0e881488333019472a848f015e0cc472280151c1e0c74031868f0d1615e407088b7117221b441b82350566347c07394bd0331) (q (ReplayFast.packedGroup 6 0x4de97780fd037d02be01c8e4900a61284057824f1c5203bc4c040af80b2018c0578e63092e040c714946f00ae00e47248053094200546bd804500c63fac06b8980815f04f47148dcd00b2015c02980391c9200546bd804500c6332406f8011026e393418e8323015e383a09ec05302da0ef2033c05900a600e472480151af6018c664868f0d161a242b8813d19da373406f81331fee04dc0f18e4d00ce125c18e884b109a46542148e63015e219442e84c927fe383c6f9918b041a38a41738f2a827b15c402c80151af606946d2813d1b9901662d78058827b50bc0308afa826712249b1809680b703b4275842923da13a428b850f05321cda02cc0530072392400a813d1af5015e02980391c9200546bd8035006e00cc02c805b00ae35346f98ced018e39540998571102616bc09ec5b50b6e397c4008e4c826700e47248053006a353401b8df3006633b40638e5509d61a2c51980151af64bd49108e4d20d216dc50d40c781da12840b7859b04360142029c0391c9200546bd8e51018e39542518dcd01c6014c01a80331a9a33b40b7859b034a3694a17811f8b5e17fa06ec7c30bfd014e7288dcd01c6031c72a80391c9200546bd80630d1a037472f80531a9a03cc9e681e30ae2212c4268851117620e442e88d5205a4e2472685af023d014e06e805303521a0a06ec0dd19da39446e680e3007239240638e55094600546bd80630cea396426a8481232a07042d7816f0b3617fa06ece511b9a014c01c8e4901ba031c72a81a51a9a00546bd80f301c6018c24093cd1096213442885711072217446a93890b5e04cc726811f885247b4a1b84ff099245349ca80671cc64b4ca1d811e81bb014c68f80dd1a9a00546bd80f31b9a347c72880e3007239240318481279a212c4288571117620e446a93890b5e04f472691ed286e13fc2648532827b121c09e40dd9b9a394403181a5035233b472c817928c9014e72880151af6369407c80531a3e024c06e40539b9a00546bd8da51ca2038c01c8e49029a023c67680530c4a50bc2d781331c9a4f2c34141339ca237340318481109622ec346868b090e04cc2344053802a35ec72880391c92031c72a8e590b2613c40d994371a9a393402985bb0cea397a0a6c0151af603e4022868f0d1a1fdc4268dcd1ca2018c2404147802a4b046bd413389fe4e82029c68d0d16014a063c0c71b99037606e80391c9200546bd804500c61a3c34687f7022220ec27f8503026639342d791ec82231a3c34691c0818f394424980151af6038c0638d4d0222397c2da8146822300e472480151af6044467681470b6e39340a685710aee50dc2788e58829b0054a0c8d7a828f00546bd80f3228e4f9449285711cb2048c4214111802a35ec0798035008a018c347868d03c6212c41c87f5124a02340888d1e824700e472480151af6231404b8e4d0c7a50da088c0391c9200546bd85af0b6e4f2c72640c79ca2038c2f380151af6031c72f86670b6a0c7409b40c781c6124c01c8e49002a35ec08885711fee16bc2db8e4d279647b468f84ff018e208c425814c818f20f4a1180c68223038c24980391c9200546bd806303c6212c45d80971c9a50dc264914d09fe47b42d7942f232a031e0888da4812f1a3434585b708d500e601c8e550d121a34063848f088a15d472c82011a9a00546bd81a91b4a373407f831d0366025c9ed40398072373208fce2903e237ca01cc0391ca200546bd811f1a9a03cc063868d0d1219ec72c857b294601842224039823e353401c8e291b9a038c3468689018e123422184d319da43842bd8e59002a35ec0d68da526aa4f6c1ab90ee807337343468689018e123422184d319da047c6a690e10af6396401c80e302e200546bd804500c606b46d28123105e2cb417381e31096213c41c881111ca091c18e837682470114426883b101a4e644728247080a4a4208fc0c70d1a1a2408f8e630922110c0918e2907fe051a091c68d0d12031c08f8e630922110c0b780151af61a2c12981231ca2129c07789731e9a09747078df323161b7c491886e823f05bc08f83bd1ca1053e0d48da4823f1a2434680c7023e048c22141479ca2048e26984d119da06cc72c411f891a39440b783bc81c300546bd868f0d1605bc4b885451c5248ec70740c7818e1244731848d1ca2123c72a88b9106e00546bd8063077a05bc6a6867f0cf63962063cdcd115e20e400a8d7b01c239540918d4d02de031c0718205023e39447078da507fe247c71440c7802a35ec0228063117200e4034824701c239540918d4d02de37344578839117622c4346868b12e639440638d1f01ce3ed448c84ab1c9a398ca3a84692672094472f84ff1c1e37cca5991a51b4a0c7447240c781c239540918d4d02de22cc40e88af117600e409e8e4d018e03ac4128cec827b1a343458146824737340708e551162213409e8122828f140c234413d9b9a22e441b88b710c600546bd806300be037c0718ced1ca20ffc005867f1c520b9c72c81f109da0cf46f94123802a4ccc6bd40e19b9a22e441b80151af603846a680f30af2531a08fc0df0223069467640e1916223a4031913f115e00e400a8d7b008a1a3c34685751cb206a46d280f90fea023c0d98cec818f22e445b80151af60114031868b0d12127448c824700d2037468f8fdf088e398a032ce0f1c52) (ReplayFast.packedGroup 6 0x14c382870b0071014e0d88cc309d603b402182a3215a25aa021c71505361cda00ac1b11aa5002600580090ae20054741802900b100560888015035636aa00acdd3006a1a3c34680f5002a349402180932c22467a00ac2a3036e039496c809501da178c068400980160054004805300ae3a0408882a3035636ac07a8117106e229c02a8d2525b2132431786791d11015607a80350d1e1a340914053806a1a3c346815f054606ac6d580f500a6015473d805b1c2a011c104808b01264b3c692405b80aa39ec24d815f01ea045c4198907199a16bc01a80ed0d1e1a3484e8e8d020e38b412c84cb212235fc36880450b6a0824744808b012614541a7809f1a49015607a815f006a1a3c34680490b6e16c41048d7f1d12024c9be8d2480a7057c0d58dab01ea045c4198907105a219441c831d00b638540298e2d020e015202dc68f0d1608c412680558ec23a32029c31d066a4eec6bf4009801600542d784eb035601540af80610c4a014c2f3815f00c21894275810f0696002404a914925b20ab428e949a801301642f3815f00c21894087834b09d600a4013808b013602649bc87a709d64de40af80ed0356128401a868f0d1a019405780cf0552016c0318009041201240218d288013057c01a800901ea36546878dbd01b6362a031c0350d1e1a340318da101ea0822032c1ff0269018e02380450086343468e87071a310156076800b09d606ac25080150b5e00d4347868d0206519c96c90ad299600a401380250116026422c80f30f4e01940cc8063018e162c02a82e7026e046c104815102b6054c0708d6f06d2052a08dc045008634346608d1d02d6284c0a54055806a1a3c3468689023620b441987f510c20154106413781da128427594cb28ce00a422c87a7004e009404590ad01324b6407983cf0f9e04d63aa946882070a8c00540158016005402b8103022200d4347868d1ba606ac6d580f5280e20b44178839115a21348b88d7f026a3a249be8d250247010c09141358c0a07943f8864a8247024c104411182b6374a081c625094213ac0d580590052009c012808b0136026404a845926f20a8c07980cf0332018c08180c7806a1a3c3468d2f018e3772081c09b0132025427584a1005211649bc808b019e066403187a7021e00d4076868f0d1a162c0888103041211549e880e0822313ac014872f26f1018e3d380ed01ea018ca3440f389d61e9c0d580350d1e1a344ea86ab01c2040c10480f301ea35ac6628d951b6a343c0b580db0b1619e42f8817d02922b440ee41038092010c6978cc11a521c8428b92d681c3056c0ae8dc8819f00d4347868d1b3234546e080f5018f010c0ad8208815f4364032cd991a2a20a46e040639b6a36842fe891080af06dc74281ab1bc236dc0ad8056802b002c0af801500c206dc7424061835606dc6db805781ea015c02cc2a328cd015e01a868f0d1a022c04a8209008634c200ac00b002a374c0d58dab01ea4f6403093cc802b002c31284eb03560054029c37124423194310862b192d005631285e7021e0054076800b09d606aca15862506961284345868900721d2402985a5089e31c43158cae80a71a2c654403996661f9200ac4eb094210ac913855f080e1444340400b8016395400a8d7b00b201946a680f30afe20e4425884300c605649608dcd1cb215c40f180610245002e0328d4d00a637340058ced01be00e472680151af6018c33c81e31cbe212c2dd916a8073031c01c8e490852002c676805300ae506c2d792d7099202ba063c00b019d02be00a8d7b00c6465409e4057802a35ec0328d4d01e6015c029804509fe146468f80d9011a0442033c68d0d16122c234400b80ce00e4724800b0ae2014c27580651a9a00546bd86791b9a397c2dd94191c9a036c96b85191a3d019e005857100ca051c6a6400b80ca353400a8d7b00162314421892500a600e472492f51c9a00540338d7a801700e4724805325ea393474180290016398c24580151af61a34345846b00cf16ec09b400b80a600e47249467050a03b40328d4d002a35ec9508df300ce2184419800b05da38a40b8891080cf01946a6868f0d1246149838e0f166a38a2032c0391c92014c250868f0d12019c0b7859b015e019467684eb01da031c741846100a237cc01693f52a320a1491c820b256a0382032c0391c92019c2cd816f00a6128400a8d7b00c61a2408183ff01de0ef44b98f4d04ba01947148e631c1e37cc433886d09160c8c42e88411c9a4f4c08a82e70b5e04b40788134827b28a46e641038206219403241378cf2397a032c06702de00e47248053094200546bd868b07fe03bc4b98f4d04ba0192081c0af00ae00546bd804500c61ffc06f8dcc815f019c0b78053048e25ca033c0530072392400a8d7b1caa01640338ced015e39642738e4d0912025c4628dcd108645c40a7406780ce016402980391c9200546bd92f5034a39346e68da5091214ac04b40af8c4a019c05480af1be604dc0338625015202bc6f9813d0072392400a8d7b19921a3c3458e29029a040c73192d30d5200bc21684292246088c2778e4d0f2e065c24480970d9a230c707886d2475040e02c80630205053603380570072392400a8d7b008a1a3c346802d01e203f49698da51cc6023c3fe8106827b00e47248cc9026e38a4129824b1cc6383c969802d142d))))) (q (q (q (ReplayFast.packedGroup 6 0xaea01cc5cb0071010e386804280cb24ecafb40638f9e273202fc05f026101861f4907080b7007c0c840599492089a02bc73109e5015653d83b1148d01363bc8808809302ec734917d0942067a023c5f113610116255847e8073127406e96e2806f30ec62040338a3e1a0431994d508f1005e27f8892802b12849bc949708b100261b68e7880071d840058009000500463148c6c801f18ac002c62d192d000e00a868f0d1203bc01c8003094e05bc4b98f4d048e09740028de91a0a3a347208e251c0e037c019859b034e36f404786b3002e21346c8885d216a0b9c1064005802a000c0b7897304ba129c0778f4d00720014019800f0022375c6e48dd31b8a37042cd81a726ba36546b7808f002d0046002800302de25cc12e8247094e03bc7a680390d16037c0088e2d1cf637e470a80370b1a16740228d7f231621944258a28808b0584666868f0d1603ec9af831d15a208c473388650816510201bc4a701de05bc7a68e1512e609746fc8033034e36ac047801726ba35fa00bc0470d1e1a34345918b01f25612008c59b06ea0dc40d3867b0c42004400b8daf1b3a04549ae84170b5e17946b540178b36129c33c867b02de17fc0b0859b0d1616bc6fd801726ba42d474a8e990db20f2420b860518a1005e6c1878d286d00467188da1022a4d742d78dfb1aed003e00a8005000605bc4b9825d094e03bc7a68039001e38b46638dc90b360dd406f81a70cf2368471e88c11aee42d400f82ff0f2e173c2ff400f8916091c2f386f70d1e1d943b8868b0dfe1a240078dd31b8a166c1ba8371034e36540da8de10c4219e46f286050dbe325c48d85831176219446e8067046208bc85b8509063e0ae2007c033048e037c0b08056800b000c0b7897304ba091c25380ef1e9a00e4346868b19d233d46728ce10b36069c66c8cdd02c2001467c848b00c600dc023868b0d12230c45d84470ffd0016345811526ba16bc66a917110d6462a001c0390022003c0018ce919fe33d467c8165020e125c48388ed0bde17b42b885af0229000e00b8003036a125c340816701de1a2c70f831d008a39ec7188dd70942094c20b80df1e9a001470c404581de1a2c24d85d51e9a014440082471c5a374c70a841701be001200bc0031d023a4421484e725861a02001c033002e3a447188d831bae125c001804501be019200bc033009235bc6ee8dc9009a011408380551236036400b8d11013a3652024c0df00d2078c024884b109e005c45f8d89020e35da02ac49700c9012603481e3109e22fc0d38da1020e36d2007c011007234147468eab1c823a740b280491bd2003c0b38d9103c6212c00b81a71b79005e02280330d1e1a3400b400f9d5637a4214800f02ca1284077868f0d163d3471281a71b7a078ca2b884b099220e4432891f0462364418e8f732586592ca1b4011807203bc02c8d051d1a3aac72080330942059400780110093037c6f4400f849e092c703800f1c49004624480490d1e1a2c407801100aa21b42d78d9102ce3dcc7a6831d0462389202cc03901de1a3c346868b09160164250806100b633a467f8253020e246c45d886508d6025c2d78cd502ce3dcc7a6831d0462339202dc06909160124077803301be016c032808b049a0944705800f1bdd022e024848b00ca1a3c00880550b5e35dc0b38f731e9a0c749ef8e0a80b7037c019805b00d305840b18e3680c3018466e803300d237740b28dc880d301a402dc05b1c6d01a624580491b920196129937b020d018666e80d91bba122c346868b1b923444083891b117611ac04b85af0b6235bca8081d11bc90166245804919ea38b4740803304a60594083892300d2037c6e9403981de1a3c0d3830513020ffc210826323ca128424d8e81063a33d47468dab1cf600cc6e980df02c64f6c9ef8d7f066a385200acd5319a200cc00a8039286e355c0308d490ec2359c1ff813b1aba34f469a89a501be016402a4063823e11aa030d4371aae00cc69e80df02c21d846b3805b84a6015e024868b0d12122c02b4055808a16dc008405384c21aa4a4992d2807333440298d571a7a00e46ae83ff1a92037c264853d00aa449442686b28073334469e80df0992122429e8055103a4494455884d00721acc6a440558cde518c69c8a7d1a11014e264805307fe352469e80df02c24e3c02d40539aba014c6a480551a79016ea3180ad1a12022c967405582ca037c0f1884f117e041c03040539aba132409d8d3d134a34d406f80531ac6078c2da919480a7037c40085af01a9005666880330ae218ec00a80531aae01546ae805b00c604ec69e89a51a6a019406f8045100216bcb3d806080c7018c6ae4065a44a14f48f640639a9215c43b080c31acd016e02d8d4904a601863b08d6680b71d846b3805984a209346a096d71a89015600a80531aae14f42f891ec80a7005466880330d161a240248d3d01be01540298d4902c21d846b3848b04a6015e03489230dbd014e45d84a100a6359c2a682671222132c0b88d351aba122404b40558992212c40c866f28c634e468480e9145252f469a4053891622ec01cc3ff0276357404b8d34802b334431d85710a861d8400a8d671aae012424580331a7a037c01c8d4907fe04ec6ae8d35134a16dc099403982c2094c27b4015885247b42f885a48013002c004801501da13ac0d88cc30942) (ReplayFast.packedGroup 6 0x28c03786590ce502c616b800901d2046c88f90a301ba1f3c00f85bf10b605bc59d960f023e014448c8055230217ecb3c80970f0e19cca7280b10e6603b208fc0e9058a4f3c40b82210b1a258a08dc2d70f9e007c2df962702564f3a08bc0f905ae03a41d0962701d606fa077c0f901dd045616b80e915c903e6040812501f2108c040921705ae0c4c1648009003e02541d0929f0002041e07f868681f30b24040800905ae26041cd841f0f0a48cc255933681030b5c00f8315063202041cd836f012b265c0fa408185ae0c540748009003e02043a5892d01f20de49749543043a1ccc04a8763211a1bba07cc2d7062a03a4a73954306f1020616b83190102068c0dc408185ae0c6418a80e90012007c07c92112146550c165878503ea020499386a906f239b437980212a1e0ca48b740f985ae0c541cc80e901de05c41bc90c50be503ce19596ac81df0024010c68701861a12004c2d701e600240108999022a1d643af80ef01d203e41d08117062a153c070851f000e041a08bc1250a1904564cc80f928fe03cc16b911f0a3d04461b7836d00a1041e2a18672804300841f5888b0845008601087c101e6147c3f180f92145008616b87cf003e1e5c010832106524ca43a58095020e04ac010410781ca0c62010c7cf003e0b5c3cb8021061a4422010c75f004103b6110822a8043002400f804b0f9e0b5c3cb81070e96150c8848fe9231a16240108889050203b2083c0c3221100269918008812b0b5c00f88890146084c94994ea80130024088811505ae041c1d080950f9e268408d850d041e045a08dc7cf13420b5c1d090a3065e07f408bc18f042d045608384012145044616b810701e6447c401851e80130b5c00480950a19041e04a82d7003e1c7c140827b04fe085c07780e901f2265c028822123320c4c18c8031083e03f491941018012143207cc2d701de03a4b134095812a09ec03e810106de54f204ac07d0106021416b801f0f9e428c1d0810701f2025408880e10f8e0cbc49f896a82234694200836f0625025616b801f100602541f494f081f3486408380f92145041e16b83a12146161c0b389c481f301f404282d701f226642004103850200c2080c125138903ce16b80f3062a0c640b8825f0a1903ce16b816f01e503e6070930281e703a44b940ed848606fa074c2631cf10396077932e81c30d941b3805081bf1a2c39e87b1070e242a03cc0791359037687c8ae50e6627ca06cd7191fae0bbc80140d5830e06fa04ac3f32349016e188831905aa5ab2009c7312a4d000600081a900260f7c33a920c8003004c0b780730956128c16389730592179c08782c3223601541ef87190d06190432a866100b600040ba81a5034e557c0e681870b8e02540078289097102566358c650aa62c0c0088c650f3a160446c88db221a2534306882b1811016e0e990b52c12387a000c71900260b1c0b789730d06198432a8641059201cc25184ab2236015448c841309060b0c0eb83d1083a107c1f681bf017a009c01290ab025a1b5c00f960f2e4600046328c7706d62c0c5a5801118c21e4c63640018002003c7f08a4b00b63f1c7cb86bf1f750006519800f1496016c7d181ed1f2e3eec77e85031eda055c191800080b745447964055aa522122009c3df03420f7ca8082c702de25cc164891900e612ac209911b0f0a1c6425185e705861a0cb318013034e03f4aaf801f2c1e035421190a31ea20d4c97782fb0216460402d86531fd2434c7ca87af047e015453180951e2d01568698a63158e015404a80d91599016e85186410ce6063402d81fd0f5e08a48358a6315b2188c43e40d585860b2482a81750d06104c1e8803b0ce6572454a8ac11562146c529401382de01ccb3183df058e25cc16489190956104c88d87850e32128c2f382c3002606c405e8027004a04b400f91d92c1e5c8c98d90ab0dae0354211899f0805035634182c306a6107c5318ac701aa194c7f48095159a1ebc78b805501b32b5422f878b15210356531864101aa294c56c8ab115723d0c257895d0fb62b4a009c16f00e6598c163897307be0b2448c84ab0826446c38c84a301b2004c21081be81b310740df40138d0619040b78423074a0f2408086731d1e1f2c3a58bff159a2b1c37d80130e0648f2010c7cb00410356339840920d5033e01d91048163064c3398fe90b12463432c40ad8e660aba047c1270a19004e75b80b101aa033c0478013015a3d7c7e09125128a21349998f7a811f023c0468ef1034e3bd206ac0d51dcd02c675b80cf0162035681c903510423c72067cee91d7a3bac2818aa4816302c47e08f2502b64e3ca3140b19e42004c8e5808d0a763bf446988d111ae056c8928855102220c405886b304060b9c1428f0f26763c0a063c1a10d05030e061874f018e317c31d80c30e9e031c067863d0c4a19042f08671096244545de88f9074a0edc1da83ab121a232458f8bbf185e1ccc10e827b2b01033e3a780c7018618cc65b40c7abca4c8c0d040c3818618cc92c40c38fe2030c32d85ea818718f40618c310fb218cc3a7863b0c4a19043398aef0c16201c4af85e1186e313461f8bbd2ca20e948888c0107c62d1a061c6750cae388c0d040af95b25c74566409d81a61d3447540978ad610d204ac6531d1d024e7e88fcd2021022e290925080d315c40bb4067878a)) (q (ReplayFast.packedGroup 6 0x1ac8408c8f047a41245f8413d9902053c60f803d195a2d843f88c4d02fe04f411e818f2dde070c45094d917e20fb456341c3990201fc005814f183e2d840bf826d0e56567c0e1413d829e307c01e8cad07c605fc395807f027a070e65193b3158d063e1a9803d195a1fc4626807f029e307c1b1836f17e201041938ca882ff00f46568b0f0fe20b0c626407f829e307c1d883ab00fe313201ecac7007a31340a78c1f075657943308b6117e24804931403d807a2b1a0a7c7cf158e061c0a78c4d07d20efc1cf870d0e2a1c7c030842304065a6c0b689aa829f053c00983f7158d053e3f88cac822300ec00940ed8c82031a03fc2c3161d006e2a4817e802738cca46807f220a194c0098a63159a2b1c882864121a6006c56a823d152a2ae43a081c28027298c3a5942500fe434c0098aa115aa2a240c78a9480271d2ca129105029e006c73a82c3058e0b2407696ef111604440838013000200fa0e1c3af0f3e0b44160418f87560ada03fcfe90097070c03f83f70f821efc3f1851f07d61ef43c487cb03f258f41b981a1018e1b2c7ec8aa114b6063c8ed804a831f46d41cc818f12d654e455c820b03ea1fa4747902120321424787420b857e012a104d0fb0f0901fe71a820b04121f04882874f154207e41df807e84171f04104840503f20dca104c7c10f12082471a9269009710140258a88841338d492d8aa080ff098ca22807f23ce041c2a481f680972a84529804b14c5081e3e786570bad0426084811a833f0f2c05d9537024e067c102c54708a1080e31d83bf00c2061c4e542018a861c6434341f987860022002d715000a31b20fbc9811b6105de3e7818702ee07620fac16f12e507c6255817100a107be1be83d7262502c6181964481031f34ae48081060a02c430b81ba81130224a7f84090746130c26282e5006105960f7803d03e2298c01e82c314a60ec40b241f183de1e74544810d17ca00f4b558bd70f0e0eacabb968d17e65ad45ef41ef83de04b40f883e107a6317a0f8c1ef025a07c40fb83ab076207d457e41f7ad4e567433886292ada2e3a0fac12d05a61eec3ce83a507561f541d793b318be2e7462981190c8a1be433841ef83e207bc16182d305121e740fa8b1f07621b04b53862918ee55b465b41f5a07e15c40fa83a507624eccb4d8adf1626303458141f585a61eec3ce85532d4e5674af08a230c4a2564344868b2cd659446438c892ce231820f7c1f105121e745fe8b370f661d1413881f7074a0f241e5823d15e64684b1581f50c8a18b40f741f78ae24eccb4d8bf324fa2f7a0fac7b30e5620ac5128947047a412c1e487e1276619145f941f18be62a2416182d315b2294c1d885730f661e742a9889b2bc218a44ac81f128222b320f8c5732ca22ae20f7cbdf17e6482c5f240d981b23cf20f6c68112e61a0a025c40500962b340f68ab12d2217ca0f6c1ef1572012c56683d904d61cac257887b03da133456a41ef80962b34202874d0be643d40d08e2e80971cac202804b157217cc3e5865d2642175c0f7404b809607b620285f2809709ac1ec872b096621ec56a831d080a434c1fd9323158e1d2c0f6826b0e560edc9338a890f7607c455c87470966190c0f3887b13f618ac56a8ac115625acc0258ad3052208f20f8c74b24ce2a2439584050a7e4c840f7cab1182a2b520f3c5570e8e190c86687650ee6079a0f6c3dd07b20f5456c8a89125a2a52085c3c1001102060df81c1021602020f5c5f9131d07a62599237129e251cb3a92ae83a30eec00441c383260e520ccc1890729065e14b8b3680bb140c02e4195a5d646b20c8c72d13d906067898efe82fb3c2478082e91e2905e6336863082ef05ac5104103a9fe040c1d141678dca11920b2c03b056e434c56a41618d161cf4b5f415f82de531209ec743027905761eb83dd1681050e262871f0f02046c2fc850d0472462478f8143046e00c208ad32718590426998864f021204520acc89702af2a6c6488c6482ab05543f8809082ab1fc465e415384d604ea0a7c0c32bfa1d3a0a6c7b70f15052635b8147914a4cfa09ec26d09664c44ad590bd12b2520209dc4af21e21a4a09bc4b10c5215543ce84110fae05d44a7894d1192236c26d86130b0101861f483bf030e108c1318060826b5794494413384d62d1a084c79505be04243a941238476316a08dc64f0c6658d4998811b0c66193c31b97070a9e1544858864f29e6198c2b281230bf21434389871f12ee3d3412e85ad0f1207f2098c66b197904b64cd8bfc8247193ca7986630aca58c42ee8ac90cf9047e4dd81d88237429428f4117837a06fc85a87ea822b1f1c50240fd830a556207dc3cd135203e6aab87390176185413c897c81df26fc30e40ed879a0f2416540dd81f61f9c7b940b1803e0bdc3cb40a384d60a42040c0fd061501a60348cbc80df195c11d85410ccd00e618982670455002607c808105ae03a400f87cf01de00240d4859729ce0e8408a9627279e4c8c15e85bf0de6173c0ec951c8013045c0c782d701de1f3c00f80090d0616fc040811701fa03e4037802f00721634186856e8073020407782d70f9e007c00486830b7e03e408b806f005e03a408d911f214603740b787970cb2028c095803912ca59e433940a382de446c095943880df0b5c074811b223e428c3e7801f0b7e03f401880b10986) (q (ReplayFast.packedGroup 6 0x51a40aa411198be30fc3238bbc81df071c1a340c795b607d457940af829a493c60140a784be0dea04ac16303c63174428407d95b201ae0c3806b077e49cc1f4820300c2108cb4d808500fa07dc3a78a9c80d701ac65b80950c7632842aa8c5f00fe18f463b8bbd0f22030c0c38b7303f208f403480a717fa03fc921867b01534c9c65f40a787e6200c0ed8fcb0a860aac711409598be01fc0358cb703f259ac8d48c8b014e00f404a96b508ee31dc2a48208814f196cb25969f0d0658f465085e70a5e31dc04ec729026d02565fe803d0f76317c03f806b196e2dcc0fc966b235208f46458fcb2d6a227c259874718ee32843e881c3163e028c65e406b95b218ccac88655033a1714abb851f0d06009c3bf878702ee273ca4d404b8a863c6c01040418a1a1a1a016c02d0be6010456694cf0096116a020c02d154217cc3a590f5007a01fc03587310e5e2ac40208ad280d701ac0168aa10be61d2c87a803d00fe004c3e5876311ea099404a8ad30e46010455890df1572190c4fd8ac1013a1ef437380a723da1b6c0fd893d2389029e31c805709ea27ac07596c71e9902769c08020812b00b42f9874b00d61d8c36e801311ea43d401e86eb264e2b5404a8ab90d2a18ac3148ab103862b0204ac65d21d901ae0168aa10be61d2c87a803d00fe14bc2a485430ec21d7c5588ab90c560104b5a96c115a61e6447c88350d5d01063cd86892d6a155caba8ab9129a468c1b087af00962a2449c82d3152900b60888113005a02540e8806b156201049f68ab90586114c05781e8812b0444020802d14c62a5403593ed15720b0c04a809d07be00f4558823d14a62b643248526813b0444020802d27da298c54a82c300d602540898ab90d021904558823d14a6149c56c4095a7da1cbc73a82c7003e1abc358809d02560004092812100e60254286844922361a1c3b581a90366029a04ec3c90586044c01f406b808200b49f68ab90e5e04447f687ab0a9246dc38982c3059258f48e2863d0c82179cb3183df08fe4aacb168673015225a403583c901dd01ae54a8a630c46291411e8a53007a1c0c168872b051e21c483a9257165616a44708ac2805b0444020806b1fda23cc2a48ad30e2639d453182c3059258f48e2863d0e32598c1ef847f00024aac02b8673015211747438969005a00bc90a8a950c461cd40ba9027222e0c441e88a45071a228443a8723051e294a035c111008201ac5698a9505860b1c0e883bf013a1e14500810702265114063409d94c6150c55c874714c62ac411e8be314a501ae1618ab102220274529826d02262b4c529820f047a062c035820115721d1c531420f87920d8c16a964d018e0404343418b95a6294c11e8b6f1581031e21182c91b6200049da929f037d02761b58ab114a60ec45698a890d1202743158acd28222ae425785a714c502760888a8905a61e6c13683b106fa0a248374045824e333c20d817280830b0c3b0811114c601041648113152a1a1c34184ab07be0114320807302de02741ce8a45018e14b48d0823c818f044456c409d952a298c984840314a62b6419d96ef047901063ae82c705920b0c08887cf03a20efc04e856d0082041ca2283df0002108c08980c7007e06f43398399133901061df8a0124e60f9c38f828104fe062c21190f7006225d43da8041086a581c2b38350841b471407f803e83270b440ca4089832602220f4cacd0c5608f452981e914c5053e136814e8417196c0ed40a58a22186421580a4841357b4b62820883eb0f641ed8ae0832f294c03f81972bca198471a8af315be480458d8af8838718ec22b96dd136e02e44c941978fe22c7a0c7c63920be115c0d196dc80ff01fc0fc818e82ff18ec09585fd11ce48a4059806c80ff01fc1d5814d8fe230ba03cc27d0e7202ec03c406d825615842b185a300d901fe0c783ab074a004c943817f1816065c330810d07f2480428f8245185a179ca75896d2646308c1d5862b1822053403f419787562a520bfd287031e0e9439c80bb04f225b408c817e831f0ed411e417f8e6618f405d85492c5a26b20bec197168d059e0e7935d2e1505462a1800d083a197c3bb86852cd61c640d782ab03b500361638543001a0316164874d0cbe1a1417c847f084500362a182c90e9a101427f83ed083e041c32f87772c7a1c6417c964f28da01440a8816f052606e429294b10a5211f475b818522a610bc372897b262e08f43f782eb03c2212c4268851104620bc46a8539091a05f40629423001a3b6413793bd1d8d00560178014829f0f84b0d88c680df150c037413d804a5c140a5403d807a32b43f88c4d029e307c0bf826d0e5601fc5b083e30e8a04f41e4823d2622228443a90b702ce1a243458ca719521b94833877908c9059e0a78c1f007a32b45b083e302fe1fc4626813d079208f498888a10e8a09b4395890b095a059c63595652d7e3204a088ca282cf053c60f803d195a2d841f1817f0fe2313409e83c9047a4c4485e8961114242dc486874500fe1cc4b1e8549219e190421b91a11cde41643d78ca902ce329a09ec03d195a2d843a2814f183e0f8c0bf807f001604f4a088ca3031e31acb1e865f158d063e136872b2d7e18ac450894f2cfa1da4415413d80fe002c01e8cad16c21d143f88c4d029e307c0bf826d0e56320409e872f0e62329c63584af0276) (ReplayFast.packedGroup 6 0x27642a780012c12041a00ac007001a0b0c00480150026225c3c88157012658340164093912e002c64b8c6f190a2c543a3815280b312c42598c6280a7002421182c321ee05b41064015800e00242a180c50059001e00382c302a200b2003c053002a001c00483bf07920e940068059012602fc08a8101024e04a409cc79f2d6a00f2094cc970d26251c83a8b2b16cd049e0048115002632dc00480130792003494283a5077e001c00a805300b2024c05f96b51959040605f800900260034080928518425ad4612411580b2001c1e4800d059200243e686332e0e187c55486812b62461c00081ba8203003460c80bf16820b0c25787290c5a1a4c328894f007a2be46118649170618cc75740bf982200240098c8b16a61d141f1905b114242dc94180bf03ba00b2049cc6118d6024c3d98649024d024e0098c7680b3014c00a800900260efc1e483a5001a0b0c32080590bce19e404940a98caa00b2049c03d01261ecc08081270f3e1cb40548b411832304425f826b16de04ec614868b022902a63d982d123422d645a98b6f11c22c1a049cca1185e31dc9428c8b163e2dbc1688cbd11c202a202cc64100a600540048013077e0f241d2800d0586016434386250c6600f40528105250a024a082c5570f660404082812789ca302a082d1af217248da080caf923422b7a052cb671626320c6368c230a4e32da049c64102b1016633b854f058e14343ac875f00a6001c0048013077e0f24210800d05860b24016805903ae4b6406889bb00521e0c22c8101051239ac67984d71ce5016632a8677002642d409c81bb05122a3c0028e7280a7001c01680091b26082a00ac3c9047900460898686800f0f2411e80930ec206ac0d786830cca3adc21081a7058e0efc00a80591e520f7c00483a5001a0b0c2028007014a1a0c3208013005a06240088053000a3d5a080cc0b18ca0594635400781261d840d581af0d06199475b8641077e069c00a875d0eae108416380591e520f7c0048013074a003416184050f060d1c4f4909b0e42001c81e8010814b0efc00480130511024e21081a7058e06bc1e483bf002a016479481ab0012004c00682c30592101405284a3286e574c81e84590d324fb4014802f01a253241418ef31d7e51a43bd87a112d642ac11e8eb705123ccc77280930dc6260c2458f5c814b10840d382c7035e0f241df801500b23ca41ef81ab0012004c1d2800d05860b24202802d02a206240c280d103be190433c8eb7047a004601e80a51816319463b8b4b05a20f8c008907c814b259c0f0885312021fcc3cf8005247a12e45b383e3184501660b5940303d900563408421058e1a1c2868173038e00b2006c2c3058e003438c91f70a9218ec3b0875f0eb214343408101034e0f241df89b7069602944f4896b00b200541414101858e1c648fb850d0eb21d7c2a482c30c76049c8a0834b151d003638c800c80ef19940df4055a236015496c81bf030a072c4b780d0808b00241ff842280830b1c164800903e2108a006c63b05860b1c164800d024e0102006ce2b199d002620f841d008a0b1c004871923ee143431d812902810026022841d001200345a08101005a0fb45ac81650079003608081f5001900ee9da81be801b011420e800900ee1d14161803b07a2100c829969b001a4ecc0828271007a05945858c9718f60ec4395971503cd0416605803d184649f460c4077808a1074004803b00ee30ba080c045083a002401d810080ef011420e8009007601dc080c3df03ea26f42014077807632b4022841d00120b0c01d879100ee100c199969b001a4ecc63b8c8b2d6a32da03bc045083a00ec20f83ed243a0b544e38077022604043b786871cea000203bc2c7008a10741618077024a143416483ed26360414b9193d5000107d61f6802c808b00b41f683e9083a0b2416382c3035207d40ea81d3039a19543a781bf037a000408391c50a1a2aa402280051cb907d601d802d07d20b0c0d4841d001a0fb41e884050a3e0f7c38c963d0e064ecc0fa8625007a3f2c7d481e510a624043f990531456155c4c6907318c107d608b868323e21d420d4c1d1035107a67b981b883a30ee411e41a99f7208f20cec3bd1895062e943929a80e32d7c5a78b5d164a2cc456e8b410f721e7c03841798156101400985f282cf101409640ab8026033405541638a8619e4a4d81dc819b1fc403540ab8026101405783d72561023604680cd015505068878314827b58dc0dd40b5830e18ec3a780ff0c7a18cc54e867b1c6a04f40a080b502ce0764064867102c640cc57241639c6a17843a680b503f217e437d806b217e05563f8866b16de2bf20a0c6250c761d3c07f863d0c6619ec09e83d1153a07e471a818702aa4e840a0808302de06e41e28ae482ab07649ae8373171e17842aa92090ad23cd483987f1257905060a080e701a1050607f81870c7618f43a78a9d0c6619ec09e93a1028217dc0e781f91c6a00a401380252a3206e41d283c508b242ac7ef954508f63c7c8b28671171e17840aa8110828307e481993cf01a200941659519078a06e209ec18703ba076c0b58141279e0aac09e80d0828307e40c3905703ba4b645cb81db02d653fc71a8a9d0282173c2e1817902c61e0404f83a282c71f3c0b1879682f31d34065817882c717dc1d28671171e178408882fd1fbe)))) (q (q (ReplayFast.packedGroup 6 0x3bdc7ce8f2f1f6240ba046d2d51de6017c37496d51d71017e06d81e3109a44940468ec11d923b6c76f84671dc1009601686611c6a4c8c00986830aa25aac3de810d026a3f643c4968d07e20fe4055874b0f964e840678025017a07140d58f29062a002405284070fd208f40d187612426036402f80d31e0a3ff47fd80db11c5034e03f8c3280bf3ce402f8f3e817b0d0c0de918f1665009682a80bd004a0d0a067c6830a9e1544b2496ad0fd20afc3f240c580120dcc49790028183152437d89a2817f01fc1d78b9c8157066401640a7852a0f3a052c001014a0f3c01f40a5852a0a9c0e0404f879e333a018c0eb0c72039c2a584c9005a077c32f865b23da00c47aa8f531dde208476240318896039c01681d701d607040c18185030e013c01840a1ad5a202c05892db14e60cdc0fe404f81ce035c2b88f290142013c8a581f3062e0b141e7404f809e0d1c1738008809f0474865882d1ece3eac77c804f290502867a38f9b28323dd201bd3cf0041005e00b803680ab0284289949a80a7042c01680a70c821a440528215078a11dc82b83e9030e02d402a807703a607540048373171e19c490480530bc2189c8018f0f1f463de47c380c1082a4f6c1398c5e80a7415c1f483c5030e11dc05a81bd0156008434880fd042a014a055c59501465462053c0a5078a0b14161802d08ee061c05a805501fa147cadf80d1022e1e043c4964b02ed0296ae6802c80a7150c2a7827b0f9e25ac4bf953900a5028e2fe80978bf625fa042c1db005901763dd805c80e301c41e689be8013002405340238e5255ca004c02314b65adc0044023899e025c01180a3010a3cd497c80af217e1914049d1a1168d021604b80230146004c0498c372d1a0fea011c0970012103414b8167047a1f2c0498bdf2d1218e436e818f17f21a243918023018a0b4464d8af3154605f40ca8f26804708f414b817d10e60854579400994b63fc404280a500462f1c2aa80ab1e6a02fc3f890bf2c7a04b497c86710012493c05a81872cd6045c1d2811080130b3c00440ab9fe202945e38555010a24840868e35099e025c793823d2b52190c06288f711fa27ec16890bd0dea1bc41c4923107a202ac5eb40c598020a5c5e640bf9e6a1fc485f812d25f20b3c52d86410caa196c92c80971fa9029e5e380a5814a11cc52d40a582fa046c2678f270e8e296c32a81990c6655ac0c496d91e6a045cad88ff120a619241d283d10fc225644a486930ce1028e2678a5b0aae180471a80b5173a59ac7e18f3500ee1e7c793898d0e8a12cc09686710dfa08542a48c5b15fa4c9c0518c56812f133c2ab807f149e1f5452d8e35016a2e74b358f3525f22a4c7938c4320ad024e0498e3514b5024e5279323099e004c1fd810d1e4e5ad4042c79f047901de0008e35019a2d1a039c543030e59ac3c29509016901c631e80fa80930f2c024406d8e9a0be2033c0012a8501961e6806c80c30f340bf40558e66019a029c63b136d01160b680a680871c7402140418f662d1201dc4c3012d00ce31386f8802b191c3c94011821a1faa006c12b078e23ec00f863b033e05fc03d9101016e3b3a004c3e11309001e32f81da800300b4003863d000e1cc400682c3058e0b240048011002a0e9421083c900261524b7a8ea50eee0544343962d0c8203442f39663000201cc0b581d702ea06ac0c190270eb613d44d192ab12fa3fb4993844d095a1b7496980330ece0d1c3d78229007630b45a087410d86244c34595a115f100ee99383a5007600f41878adf008240dc5ac4041992e2d4435a8b648077010434580450e7e1b0c489803b16c6568458840459612321481b8c7c808332d458e9037193d00ee64c9042806712b484381fd059a1b74019823d0512474c85e896100762dcc03883910b7900ee8e988a3100e228448b803d25ba0ea499f923506763212019c23d185a1c0c1448f57183218a4641843b18390056003800d2d350046003800d077e5a6a003c007058e00440228040802300cc00887d9020e00540898033020e00543a780070012108c0b883df001a0b0c06296af00c249e200ac3df000e0024211800d058600fc00a96488067001c00484230022003416182c721ee58242868033007644443bb80c500aa014c312803f2c921a1c00ac015000101560038009058e43dc286803b018a1ddc00880331d99014e029823d0352041401e40538fb2029411e403b80220b1c004800721ee14343ec8113007500ce00380092c1a18cc01d4011802200240098b728023001c008864100aa014c003864100125c1cb06941108460ffc019405580221904003800d0012015421196490342004432080cf00aa0b0c0a88fca80c34b64a0b81e906c62e5a02ac00700a70b1c1ef86850083014c2864015800e0b0c96c80768023002400a948d000e0b1c1ef80530a1a1ddc0084015800e002400a8543018a068401dc007058600fc3438001295600ea00ac015000e003416182c90012004c2118065012601840fb803f010a153c34380410002128c24e805480c3001c004842300260b0c164806125b20344014818501ee06e44ec96091ee61d3cb5740618012004c16180bf02d201844ec96090e9e49e205fc00900260b0cb5781d70e9e061c1b189d8812719cc0d0964880cb001c004842300260b0c164960d0c66019406981f7007e) (ReplayFast.packedGroup 6 0x59c6298afd0cd61d0c259868924be2424099892681bb18ec047c12f237e17c48fb808f0b4902fe2ab84b30c921ecc3a1868924be1c9c484910d2096249c42b933f2ca209a416689ae8127014c0038c3f0126251c83a810b015e2cac5a34093821602d406e86490f660b9c05780bf012503763cf80dd01a6290401180e582da017c01e40ddadd600f42f891c4816b042c3cf86dd05ce1b940578c5b05a202fc3d880b5007a017c629864700463f5406991bf02d102d63d8868b1266244c48a893712b6155cb28816d011a26ca052c05f02da008c06991c50bf225fa035c02502d901a60c383f32e0a4c32025c5490041001e00380dd01a5001e2a1800100420004255804b0f3e50442a1800700a605b4034898d0fe229c2034c79f0b5e039403580ed2479001e3cf94110a860b9c003863b0bfa1a0c4bf8641125e48f40b640078e521e7c2d794110a86003c2ff802d02d659ac03483a5035e001c1e8816d131a0604057406982da01060b480af0f3e132417380bf001626342ef8041264e01a2025c04b05ce029406987310c7a02d42f1800101720dcc004803d0cae11d40c196b72b6607aca1f41838002538408b8207125e29640abc3cf1ff1029602580010e525044173800902da04b4315803d00de055c02980af027602940c0c3f50225055e01e806f025a0b3ca08816d0f3e06040a3815702d2316c57e85550d1648b491b4181859e50440b6879f0fe201fc3eb8109129a1a2c3dc91fb02ae05a2052c2cf282205b43cf81570fe205a45a38c5b0aaa0f94a98404ba822150c3a686dd05ce00041328157007a195c03787c7009658f40699119097a008434184ab0bf218940ce8fb512fe1c6c25684c10a4a0b84231935d0b820d34114879902d205b42aa8729030200ac0728109022602948e341818fe22d1c57e8c5b04d61d143d8908b0d89055e31d85432cbe00f2090c62b02d90446af6802c81cb0ebc1dc811100a6039204ac0e3012903e632d8156816b18f4aef4097836e06cc18c407b824a0c5a03cc0770059019e05a802c80cb18ec143404984724c9c000932a801b1524398876300ce02ec97240058c4a0f3403c80052aae01ec0248121043203e2002c079001a0094002400d80a60f340308065001901ee05d807a80f30094312809700f205fe069811982da189c0b4407980a60f3408c8078812f01840bf80970d0d05fe030854f12fd05f63158c5282ef018405d820512fd028e202862502d21fc4057816d0abe028c914823d017b46cc0894011802202f200bc011002d00ae008802a80b3004402c406b802201aa03ec01100f9033600880cc815f0044057414d802205320b9c01103dd04c6008813082db00445c7412d802204b20b4c0110bc1059e008920880d300440344091802202420b2c01115ed05660088bbe82af004427d415380221e420a8c0112639052600896a0828f004497c40c78022031a020c0110081050e0088716828300447e5413b80220ac209ac0112a0904a600887c8824f00445a4411f802232aa08ec01116a9046e0088c12822f0044200411580220ff2089c01116e504460088c2e821b004465b410b8022317a084c011197d041600886728203004460140f78022313a072c011163d02b60088c5881430044650404581ca00b201dc1712876179c01d867b0f0a000413193cf0bfe3c6c31e8957002218cc00f80d32c1e03dc050953d079a06e402280ac814300042f08b8f02ea089409840818e121c443b1403b82e250ec2f3800107fe1e1488d80fb2546034c2ff8f1b00221a0c251801f0bc21904b07803b171e4744098403b82e217fc25180011e364d6c13187cd011a00ec04087870142063431040fda2361e1453a92d9082503ee131817101d60144b3184a307fe0004a1d85e71e3600442f0839304c603ac028801f2c1e52ec341864100020de416a80110632043c07d873322a64824016808d0d2e2e3a07dc0eb000254f207bc1b3036e52ec02d40f38e9a593a073c7310c7e58b4218897881cb05741ee807681bb5be401640dbad6e00b206bc1470715034e00880010ce101961e6801f0c7604ac4bf80fd00ca30d2067ce1f03ad03162a18396817b3c1c283920881571a0ca018020815312c40a440a58322253a046c6550025017e32780128057065c57f40258152004e0098633021253cc86486370d061a04b3985f90f5a050c108850c8027004ca088637004e5c1ca4d967f0059004eb8380130c661a040b596d92989004e31986370056545c34040118e961f2c0099323005a5aac1fc83f10cc204343bc87890f0e1ef409a8fd9002218ec33d93cf206603cc16587330ec626ec9c09439239e05ac0b78009023e15a40d681af187e01fc8028f051ffe3d147cc86071da90046991802d2d561ef40868e35002604d47ec87890ef219841f883f90e961f2c341854f004a037442d816f02be04ac0048373002225fc3af83cf125e03144dd90051e0a3fec7fe8fb31da900460d28010804b00b433086830a9e154409a847f002600b401296ab03821984341878907e2017c18b83cd01c9017e0168e352646004c01281bb030a07240e281c10cc21a0c2a881352d561ef43bc968d021a0fc41fc80ab0e961f2c1e78009014607041e78fd920660a7402f95390149017e794921b270202f402f8181011902f67d28f651d96)) (q (ReplayFast.packedGroup 6 0x5400b400d80060b9c00881650f3e00b4046816d000e1904061923d01a615248e2800d1fda598c2ff92e52a52202c4bf81a30b360f3c06c4011805a0234001816d0012001c23b88032bda5c141f9818700ee01cc01587150f0a48dc7f685512936589c4a7894701a601640ee8239032244343208955023d000e016808d02da1fc401680110006059a008c0072cd64fb48a988f30c761ccc069815502d1000e0018011005a0024323803d0cb624c4b1e8c47177a034a001c003002300b41738009074a44445274003805a02340b686450aae000c3d9800700221ccc8a980af02ce46848398045168d0046322855700061ecc2d7802d000e02bc8d080110a8659ac32f8e2312de18ecaa1935a80232d1c0b3815d20e5000e2d7802d011a002400382e70f9e11dc16e95ed2e0a0fcc0c3807700e609a438a871f0f0a1d1404f8fed0a5e15442a7806904860044aa182cb10163d340ee80d3027e08e402683490186530408194690f0e06ec21a8b17021e10dc001819b02cd006e17381650012049c08080f72ade580a00ac11d20ba046a008c54304ba532410f802f004e006a004c0110086011c0278009005a197c0c380d52742033c0de40098022011c027808900a6010c320801505ce00040048373000e0e9401a8143018e1cac3cf805d01a61cc4b168055017206ac0d894ff00c618a4016865f00ee034403e80671e1a3d244148f8280fb3bdc159904f1f21019e0338eed056642ac7a0406781c600b404a93cd2832196c07880f51ec2052c0b58f8480c7407481187d71f0e3d2c7d18f37092a251c07a80e3229a44348bb93cc80bb00040088047009e022401a879f00a6031c3958143074a010c320801505ce00241b9862b00462ef480e8947221a46bc3ba855b22e63e8c07193cc806b013c029804700220054173800100120dcc003900d201600d426484d51dae00b496c81ab03623c1c7c08f471f36028c2b88828806b402c808849501a6015405c81b11e8e3e6c01a815b01c614ec4698951209e3f9a02ac73109f2061c016404f808e0b9c000800906e604ec027892f02ad013e173800100120dcc02380150276001c008900d0e66402c88d876322a64a743a4816701a613542688ed7200e4e84857887e808f010c00880150002001c08a81170cbe074c32d81d5008e3fb48e2800d2cc61d2497295290bfe04a484381a310b61664171806301cd011e0698015020e179c0468043030e197c00882e7000200241b9812d02da059c315901d1f0e3c3c7d18f7927f60174a174043802a1a0c008c00100ce0454173800106e600240618007002a004403381070c7602149ae896f025a02bc0b3804302e60f840854043a01e402c28090088023005408385e700ce06b40d781750c7a034c00080c305ce18ec3198625002a00241b98007002224bc0b4816d1daa3ffc3d285552a5a134c8aa40118102446c3c282c502a229d409d95eb201600448074015802a19ec07f40158a860054021864102ea1524069800102ce04b4257802d011a061c32d816d015e0ebc01e80d70121010e016851f0bce0004009816d0a86059c00a854901a614bc173800906e6061c03e90210282191cb5b80a102ca027200ac0930376011c027808d00860f44173800100120dcc04c80551ee601dc0ec86791eee0054046807d8a92034c0008120802b152406985431dba3e8c7c3939102ce05b400a807c814702340bf40998cb65adc09e409380aa1f3c029808f89c61524121809912d5015602180010229011e2a193a1009e010c0e781d5011a0b9c000800906e606ec023851f0b360152023c04f0086073c0ea808d0a92034c173800100120dcc04785430282147c0238054811f3b7c81084d7202501560dd854901a6057c08c85af1dba3de47d18dfb1f0d013e0218001022d010e021808505ce147c0b5808e808715242a882e70002015470f81bd0376010c79d804f09c61f3c4b540558a860b9c000800906e600b40eb8055050a014c09d93a11f023b5c7ba94db1f3501561738001005a075c2a4854325b206fc1e787cf00aa526c140896a812315240698543187e04e4629408f8cf6150c042802d2b62058c2f890d480f302e495140078002001a00ac72d0029017e32d802c800f001c0b3808f00f204c43f886dd00be034c08987230d121fc403f8873032e014cae3814d0326043202fc07900be01fc3cf96b500d5017e04780790fe20b9c098803d00be043406d8090811f01e43f8807f0f3e001c36e86eb0dda1b940b38109011e065c029814d05a2024c01e80a5128e41d405e409380fe24cc21d8913026a43a444e89490386024c051923f01a5023e3f881090f3e023c01e8933122643a4035809380fe5ad4ad480d3038604d2047c7f102121cfc34582e7011e189431e923701a6253cb0e802d019a02ba047c7f100be0434142808f02d21df432086830d0217e42864079800e0b9c0858093017e1bb40b38afd03a21cac03c803d00be314c32880dd188d01e605f810b0dca316c345800702ce1d0c0498afd0dba24cc48989151292256c91b80b52ca218941e8808918a612ccad08078817f03b4049836b02161e7c00386dd02ce00f457e866b02f6497c3128909209659441e880bf02da023404489b2817f497c48486890e8612cc05f892704da02ba076c09306d6042c00386dd00be) (q (ReplayFast.packedGroup 6 0x1c00282651fbe07b46d981bb005a59ac0e68431000705e40018eb7001604ac2b881671f5a432c7d5400b804a00b40098007000a01fc0b6801502d2002c32d963d01a61ca4297850d001a179c33d8136801b196c28f87c7028a08e4af3400b82d200540168005001a00240fc80130cb658f4069800f02a605b400583cd032e00842f3800500fe008c4a688db128e12c439485550afa10fc057816702624a2499381088017054c002807f0046253c394800b015e059cab08112802b00b4002800d001205b4009815300fe196cb1e80d30046253446d800f000e1d342a18e230bce17dc8b0897f097a03cc00a8169134e155444340159c4617dcb3581f9000e06bc0da80f90192032c028850b21b9004e0028135000a05b403f801301a6001c5de86410282150c0168e2300da17fa009c0070c7a59a40254007804a001a006c7f10009001e00287f1000a002400389c7079a065c395800d02e20b5403d81ff00fe17f40a9816d014218a43eb894f10ea0a34089400d8012001c09283672afa00b2003c009000e00148e280d3001a18b43158135261605b2006c007238a034c3948005004204b400481f9029a150c0b384af0a3e190400681352cba4c2c030803d02da065cb518954801b001403f83d313f656740724009800608f2003c003000e42fc0ac400782de05c44a5816b000e002406181af022a0212004c5fd000a04d42fc85fd02de05c44a58007074a00243418641007a00b409687bb000a0534169808d1faa05b2004c5e70a5e152433c80d3002605a404e816c800f05bc0b8894b0bfa17e404189bf062a016c3c782d9000e07040de829f011e1cd2003c0050c7a034c003840f029a05a409696a70079001e03f8005804e001c15f8015024a143401082bf058a001c00a812500a21434095810f000a1ccc006801d01a600241d285e7095648e43b18169003207fc045802a802b0b1400483a5000e00bc00b854f0cf6005407f4017805e18cc00483a5001a0b14003800500a600840dc8175002e25fc00a85f90216314c01e813b140e2d1a00bc009074a003401781b902ea0084061863b0c66001c029801d01a601b42fb8b47002e00ec90e816d015e00f4054812c805f00241d2800d038100ae33580ac801b001c00483a5001a271c01380b71352014428680b305aa007484480212d96025c73f85f701f5009e004800703f2062a006c01d004e026caa0800d022a00b40038005005e009c006801d027600aa017c0270136007400483a5000e03fc0d98ebb2112016a015c003011a0a1404d966b1f5e131c0f2802f109a42ac42e8ff525020a7c7ee4027800e042c0fc924f000e07e40128c530216051c00e80d302fa009c01e965d188e15543ce84b10e5200241d88afd025a0b4c1f0803320e6557401686410fba30fc0ba8385018a21643a68149039e332c1534027803a034c258864512aa3004403895f1cfa2d1a00ec009000e042c0fc801d017611c200ec01d0e62152431e962d00120e9400392ab09ea12dc88d850b007202c491192d2803b152431e8009074a001c00f82d5138e004400e92e521b6030434180370b7e392a00ec00700120e944e382d5017200740748050803b18f4b3191c480371cc42a4863d2c5a007c95584f521b612dc341850b238a06ec2df885a80130024035401581c24872004c00d000e002431e80af002a042c0a3812d05a60f8400d8c4702ee0194b2e8afd187e053c01e401b8f3a18a43e94015800e0b5400485490c7a0a1c0b3801102d2005400d85e700be19f200dc4b309be413447b88db0aaa18a43ce863d0d2e15f4087843721ba5b7405d95e2802b001c00486010022012c00b803b13f601c43958afc80230b542a4863d0256012c86e85fd0bf6014403c80b90e36446c27a83250f8a250a006c1f9000d002600381f9002200240698729000e00940858c53180219144c68bbd23621e6c098816911f223ec0248afd001a316a008c00901a61ca40128007021600f46298c012cba12c4623879d0d2619444d38555129e253461f80df0245003613681608013002401e8007004a07e40068c470c76314c069817d028e042c2ab812d18020f8401690732cd630fa006c009004a314c08580d30f3a26346264009804a001c0fc8c530216034c394965d188e19445de89a7187e00b432081750e9a150c037851f0292458425d85cf0b8612f429196130039001e5ce80038012000c0008006800702ec001400980020024001800781a6003401640038006189400385492d2d0036001808d02410026001802502da00242a4801a8013000c173800d0c4a00b4012816d079e0024003911b0d060084075865b1e36413c1659033002206f42cd8057003500460e680ee801b00940018625001a00440b680152556006e31580d2802b00243e7800701d6023c82782cb0f0a57bc04395ed011e000c312800723ee1a0c2f8810511e603f47e995408023002438f8110801b0024003800d0f0a0442006c0030a9205fa001c001005a0234173800302da1e7c0088165001a16bc32d963d01a6008c4a39075015e0b4400a81272bb2006a00ac02d0006004400680af0cb658f4069872920ba044a006c03d00060b9c00881650f3e00b4046816d000e0034b1e80d30e5248f4b5a80150e9a150cb358081223618ec0538040802b0044001802d011a) (ReplayFast.packedGroup 3 0x10012002c31d80070256000c88790dd0a1a0082001c003001617ec095863b000e25fc01f8ebb038600441bc8ed08007002c2fd812b0c76001c1e180030e621524b168075002243741bc81150276014405c84f5003602ac01840038786002c095965d000e000c2a186790a1a00b43ac875f07fe097486e927b0f1e04544dd92788007002c2fd800d079a0014001802c800b001c005812b003e18ecaa08db3034600a486e94970f2a4972001c00b0256007cb2e863b0bf659ac2188683000a06ec0e581cd000500361e6800b0bf604acb2e801f0c76)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34010 : (runProg 6 (evenMask 217) (s34010,get4 s34010 0) p34010).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [6] [48, 60] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [48, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [48, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [48, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [48, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5973 := (m.poolC false [5, 17] [48] 0 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5977 := (m.poolC false [5, 18] [48] 0 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z5997 := (m.poolC false [5, 33] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6001 := (m.poolC false [5, 34] [48] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6021 := (m.poolC false [5, 51] [48] 0 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6029 := (m.poolC false [6, 9] [48] 0 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6037 := (m.poolC false [6, 12] [48] 0 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6045 := (m.poolC false [6, 17] [48] 0 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6049 := (m.poolC false [6, 18] [48] 0 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6073 := (m.poolC false [6, 34] [48] 0 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6105 := (m.poolC false [9, 12] [48] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6113 := (m.poolC false [9, 17] [48] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6117 := (m.poolC false [9, 18] [48] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6137 := (m.poolC false [9, 33] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6141 := (m.poolC false [9, 34] [48] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6161 := (m.poolC false [9, 51] [48] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6169 := (m.poolC false [10, 12] [48] 0 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6201 := (m.poolC false [10, 33] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6205 := (m.poolC false [10, 34] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6225 := (m.poolC false [10, 51] [48] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [48] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [48] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 18] [48] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 33] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [48] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 51] [48] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [48] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [48] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 33] [48] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 51] [48] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 27] [48] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6417 := (m.poolC false [18, 33] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6421 := (m.poolC false [18, 34] [48] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6505 := (m.poolC false [27, 34] [48] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6525 := (m.poolC false [27, 51] [48] 0 0 (by decide))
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
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6569 := (m.poolC false [30, 33] [48] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6601 := (m.poolC false [33, 34] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6609 := (m.poolC false [33, 43] [48] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6613 := (m.poolC false [33, 45] [48] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [48] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [48] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 43] [48] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6637 := (m.poolC false [34, 45] [48] 0 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [48] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [48] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6681 := (m.poolC false [43, 51] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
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
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h15 h60 h62 h64 h78 h80 h87 h88 h112 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u24 := (R u88 Z1182 88)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s34010 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3331,Z7692,(R u1 Z4 1)⟩,⟨Z873,(R (R Z4542 u60 60) u124 124),Z873,Z873⟩,⟨(R Z1604 u87 87),(R (R Z5518 u60 60) u124 124),(R Z1604 u87 87),(R Z1604 u87 87)⟩,⟨Z2295,Z6382,Z2295,Z2295⟩⟩,⟨⟨(R u68 Z170 68),Z3563,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u117 Z1069 117),(R Z4955 u15 15),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1817,(R (R Z5722 u60 60) u124 124),Z1817,Z1817⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),Z6609,(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),Z3750,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1322,Z5130,Z1322,Z1322⟩,⟨Z1982,Z6010,Z1982,Z1982⟩,⟨(R u53 Z2735 53),Z6951,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z4118 u15 15),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1450,(R (R Z5324 u60 60) u124 124),Z1450,Z1450⟩,⟨Z2159,Z6202,Z2159,Z2159⟩,⟨(R u121 Z2934 121),Z7344,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3380,Z7727,(R u65 Z26 65)⟩,⟨Z913,Z4618,Z913,Z913⟩,⟨(R u88 Z1643 88),Z5558,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2346,Z6434,Z2346,Z2346⟩⟩,⟨⟨(R u65 Z214 65),Z3594,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u88 Z1115 88),(R (R (R Z4988 u15 15) u60 60) u124 124),(R u88 Z1115 88),(R u88 Z1115 88)⟩,⟨(R u68 Z1857 68),(R (R Z5787 u60 60) u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2582,Z6654,Z2582,Z2582⟩⟩,⟨⟨(R u78 Z472 78),Z3797,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1347,(R Z5194 u87 87),Z1347,Z1347⟩,⟨Z2021,Z6062,Z2021,Z2021⟩,⟨(R u117 Z2752 117),Z7018,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z645,(R (R (R Z4244 u60 60) u87 87) u124 124),Z645,Z645⟩,⟨Z1498,Z5353,Z1498,Z1498⟩,⟨Z2182,Z6249,Z2182,Z2182⟩,⟨(R u57 Z2954 57),(R Z7439 u80 80),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3428,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z967,(R (R Z4727 u60 60) u124 124),Z967,Z967⟩,⟨Z1734,Z5607,Z1734,Z1734⟩,⟨Z2401,Z6525,Z2401,Z2401⟩⟩,⟨⟨Z291,Z3647,Z291,Z291⟩,⟨(R u88 Z1222 88),(R (R (R Z5018 u15 15) u60 60) u124 124),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R u117 Z1913 117),Z5878,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2634,Z6737,Z2634,Z2634⟩⟩,⟨⟨Z532,Z3861,Z532,Z532⟩,⟨Z1384,(R (R (R Z5232 u60 60) u87 87) u124 124),Z1384,Z1384⟩,⟨(R u112 Z2061 112),Z6113,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u53 Z2819 53),Z7096,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R (R Z4358 u60 60) u124 124),(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨Z1531,Z5418,Z1531,Z1531⟩,⟨Z2217,(R Z6293 u80 80),Z2217,Z2217⟩,⟨(R u121 Z3038 121),(R Z7475 u80 80),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3493,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z1012 68),(R (R Z4927 u15 15) u87 87),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1764,(R (R Z5660 u60 60) u124 124),Z1764,Z1764⟩,⟨(R u112 Z2437 112),Z6558,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨(R u4 Z347 4),Z3718,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1277 121),(R Z5072 u87 87),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1951,Z5973,Z1951,Z1951⟩,⟨(R (R Z2691 u56 56) u60 60),Z6837,(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩⟩,⟨⟨(R u4 Z563 4),Z3886,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1420 u60 60),(R (R (R Z5282 u60 60) u87 87) u124 124),(R Z1420 u60 60),(R Z1420 u60 60)⟩,⟨(R u121 Z2117 121),Z6154,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u120 (R u88 Z2904 88) 120),Z7177,(R u120 (R u88 Z2904 88) 120),(R u120 (R u88 Z2904 88) 120)⟩⟩,⟨⟨(R (R Z779 u14 14) u15 15),Z4436,(R (R Z779 u14 14) u15 15),(R (R Z779 u14 14) u15 15)⟩,⟨Z1566,Z5454,Z1566,Z1566⟩,⟨Z2239,(R Z6333 u80 80),Z2239,Z2239⟩,⟨(R Z3237 u61 61),Z7542,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3339,Z7698,(R u1 Z9 1)⟩,⟨Z885,(R (R Z4578 u60 60) u124 124),Z885,Z885⟩,⟨(R u64 Z1610 64),Z5524,(R u64 Z1610 64),(R u64 Z1610 64)⟩,⟨Z2308,Z6394,Z2308,Z2308⟩⟩,⟨⟨(R u68 Z174 68),Z3575,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1082,(R (R (R Z4963 u15 15) u60 60) u124 124),Z1082,Z1082⟩,⟨(R u4 Z1827 4),(R (R Z5744 u60 60) u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6617,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z430 65),Z3775,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1329,Z5147,Z1329,Z1329⟩,⟨Z1995,Z6029,Z1995,Z1995⟩,⟨(R u117 Z2739 117),Z6984,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u78 Z629 78),Z4186,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R Z1469 u61 61),Z5330,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2163,Z6213,Z2163,Z2163⟩,⟨(R u121 Z2938 121),(R Z7400 u80 80),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3386,Z7745,(R u65 Z30 65)⟩,⟨Z917,Z4646,Z917,Z917⟩,⟨(R u65 Z1689 65),(R (R Z5574 u60 60) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 Z2354 62),Z6493,(R u62 Z2354 62),(R u62 Z2354 62)⟩⟩,⟨⟨Z228,Z3619,Z228,Z228⟩,⟨Z1119,(R Z4993 u15 15),Z1119,Z1119⟩,⟨(R u68 Z1863 68),(R (R Z5808 u60 60) u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2602,Z6678,Z2602,Z2602⟩⟩,⟨⟨Z482,Z3803,Z482,Z482⟩,⟨Z1364,(R (R (R Z5205 u60 60) u87 87) u124 124),Z1364,Z1364⟩,⟨Z2027,Z6073,Z2027,Z2027⟩,⟨(R u62 (R u53 Z2761 53) 62),Z7042,(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R u78 Z685 78),Z4260,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1502,Z5372,Z1502,Z1502⟩,⟨Z2186,Z6258,Z2186,Z2186⟩,⟨(R u121 Z2981 121),(R Z7450 u80 80),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3446,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z973 4),(R Z4907 u15 15),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1741,Z5616,Z1741,Z1741⟩,⟨Z2418,Z6537,Z2418,Z2418⟩⟩,⟨⟨Z316,Z3675,Z316,Z316⟩,⟨(R u120 (R u88 Z1228 88) 120),(R Z5028 u15 15),(R u120 (R u88 Z1228 88) 120),(R u120 (R u88 Z1228 88) 120)⟩,⟨Z1924,Z5914,Z1924,Z1924⟩,⟨Z2646,Z6753,Z2646,Z2646⟩⟩,⟨⟨Z541,Z3874,Z541,Z541⟩,⟨Z1389,(R Z5246 u87 87),Z1389,Z1389⟩,⟨(R u120 (R u112 Z2070 112) 120),Z6125,(R u120 (R u112 Z2070 112) 120),(R u120 (R u112 Z2070 112) 120)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z7122,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z745,Z4372,Z745,Z745⟩,⟨(R u78 Z1538 78),Z5422,(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨Z2222,(R Z6305 u80 80),Z2222,Z2222⟩,⟨(R Z3050 u124 124),Z7490,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3501,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1023,(R Z4938 u15 15),Z1023,Z1023⟩,⟨Z1788,Z5675,Z1788,Z1788⟩,⟨Z2442,Z6570,Z2442,Z2442⟩⟩,⟨⟨(R u68 Z367 68),Z3726,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1299,Z5078,Z1299,Z1299⟩,⟨Z1962,Z5985,Z1962,Z1962⟩,⟨(R u120 Z2699 120),Z6865,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4064 u15 15),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1425,(R Z5291 u87 87),Z1425,Z1425⟩,⟨(R u121 Z2125 121),Z6162,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2918 57),(R Z7196 u80 80),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z783 u15 15) u48 48),(R (R Z4460 u60 60) u124 124),(R (R Z783 u15 15) u48 48),(R (R Z783 u15 15) u48 48)⟩,⟨Z1582,Z5465,Z1582,Z1582⟩,⟨(R Z2264 u48 48),(R Z6341 u80 80),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R Z3259 u128 128),Z7580,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3353,Z7703,(R u1 Z15 1)⟩,⟨Z894,Z4587,Z894,Z894⟩,⟨Z1618,(R (R Z5539 u60 60) u124 124),Z1618,Z1618⟩,⟨(R Z2320 u61 61),Z6410,(R Z2320 u61 61),(R Z2320 u61 61)⟩⟩,⟨⟨(R u1 Z181 1),Z3582,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1101,(R Z4968 u15 15),Z1101,Z1101⟩,⟨(R u4 Z1834 4),Z5760,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6633,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z450,Z3783,Z450,Z450⟩,⟨Z1335,Z5164,Z1335,Z1335⟩,⟨Z2005,(R Z6041 u80 80),Z2005,Z2005⟩,⟨(R u117 Z2743 117),Z6989,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4194 u87 87),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1473 u61 61),(R (R Z5337 u60 60) u124 124),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2171,Z6225,Z2171,Z2171⟩,⟨(R u121 Z2942 121),(R Z7412 u80 80),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3415,Z7791,(R u65 Z34 65)⟩,⟨Z941,Z4690,Z941,Z941⟩,⟨(R u65 Z1700 65),Z5587,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u112 Z2376 112),Z6505,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨(R Z254 u14 14),Z3633,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1140,(R (R (R Z4999 u15 15) u60 60) u124 124),Z1140,Z1140⟩,⟨(R u53 Z1879 53),(R (R Z5825 u60 60) u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2608,Z6690,Z2608,Z2608⟩⟩,⟨⟨(R Z514 u15 15),Z3823,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1373,(R Z5213 u87 87),Z1373,Z1373⟩,⟨Z2034,Z6085,Z2034,Z2034⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z7072 u80 80),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4302 u60 60) u124 124),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u62 Z1509 62),(R (R Z5387 u60 60) u124 124),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2194,Z6266,Z2194,Z2194⟩,⟨(R u57 Z3010 57),(R Z7461 u80 80),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3472,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z986 4),(R Z4913 u15 15),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1749,Z5627,Z1749,Z1749⟩,⟨(R u112 Z2429 112),Z6545,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨(R Z330 u87 87),Z3690,(R Z330 u87 87),(R Z330 u87 87)⟩,⟨(R u57 Z1242 57),(R Z5042 u15 15),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1935,Z5957,Z1935,Z1935⟩,⟨Z2658,(R Z6789 u80 80),Z2658,Z2658⟩⟩,⟨⟨Z546,Z3878,Z546,Z546⟩,⟨Z1393,(R Z5260 u87 87),Z1393,Z1393⟩,⟨(R u120 (R u112 Z2076 112) 120),Z6134,(R u120 (R u112 Z2076 112) 120),(R u120 (R u112 Z2076 112) 120)⟩,⟨(R u117 Z2844 117),Z7133,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z749,(R (R Z4412 u60 60) u124 124),Z749,Z749⟩,⟨Z1553,Z5431,Z1553,Z1553⟩,⟨Z2228,(R Z6314 u80 80),Z2228,Z2228⟩,⟨(R u64 (R u62 Z3170 62) 64),Z7513,(R u64 (R u62 Z3170 62) 64),(R u64 (R u62 Z3170 62) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3527,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u53 Z1038 53),(R Z4942 u15 15),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1797,Z5693,Z1797,Z1797⟩,⟨Z2447,Z6582,Z2447,Z2447⟩⟩,⟨⟨Z387,Z3732,Z387,Z387⟩,⟨Z1310,Z5090,Z1310,Z1310⟩,⟨Z1968,Z5994,Z1968,Z1968⟩,⟨(R u53 Z2722 53),Z6897,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4076 u15 15),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1441,(R (R (R Z5304 u60 60) u87 87) u124 124),Z1441,Z1441⟩,⟨Z2136,(R Z6174 u80 80),Z2136,Z2136⟩,⟨(R u57 Z2926 57),Z7205,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z833,Z4476,Z833,Z833⟩,⟨Z1589,(R (R Z5478 u60 60) u124 124),Z1589,Z1589⟩,⟨(R u112 Z2269 112),Z6358,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7593,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3372,Z7714,(R u65 Z22 65)⟩,⟨Z901,Z4604,Z901,Z901⟩,⟨(R Z1627 u24 24),(R (R Z5548 u60 60) u124 124),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2336,Z6421,Z2336,Z2336⟩⟩,⟨⟨(R u65 Z207 65),Z3587,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1108,(R Z4979 u15 15),Z1108,Z1108⟩,⟨(R u68 Z1848 68),Z5767,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2560,Z6641,Z2560,Z2560⟩⟩,⟨⟨Z464,Z3792,Z464,Z464⟩,⟨Z1339,Z5182,Z1339,Z1339⟩,⟨Z2010,Z6049,Z2010,Z2010⟩,⟨(R u117 Z2748 117),Z6998,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z639,(R Z4212 u87 87),Z639,Z639⟩,⟨Z1487,Z5342,Z1487,Z1487⟩,⟨Z2176,Z6237,Z2176,Z2176⟩,⟨Z2946,(R Z7434 u80 80),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3422,Z7804,(R u4 (R u1 Z39 1) 4)⟩,⟨Z952,Z4706,Z952,Z952⟩,⟨Z1718,Z5597,Z1718,Z1718⟩,⟨(R u112 Z2385 112),Z6514,(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨(R u78 Z269 78),Z3641,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R Z1153 u24 24),(R (R (R Z5009 u15 15) u60 60) u124 124),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u117 Z1905 117),(R (R Z5854 u60 60) u124 124),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2618,Z6720,Z2618,Z2618⟩⟩,⟨⟨Z525,Z3837,Z525,Z525⟩,⟨Z1377,(R Z5221 u87 87),Z1377,Z1377⟩,⟨(R (R Z2055 u48 48) u56 56),Z6105,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u117 Z2789 117),Z7084,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z4311,(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨(R u62 Z1518 62),Z5407,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2206,Z6278,Z2206,Z2206⟩,⟨(R u57 Z3014 57),(R Z7468 u80 80),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3483,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u68 Z1004 68),(R (R Z4922 u15 15) u87 87),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1760,Z5642,Z1760,Z1760⟩,⟨(R u112 Z2433 112),Z6553,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨(R u4 Z335 4),Z3707,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1270 121),(R (R (R Z5055 u15 15) u60 60) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1945,Z5965,Z1945,Z1945⟩,⟨Z2663,Z6831,Z2663,Z2663⟩⟩,⟨⟨(R u4 Z555 4),Z3882,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1405,(R (R (R Z5274 u60 60) u87 87) u124 124),Z1405,Z1405⟩,⟨(R u57 Z2100 57),Z6142,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u120 (R u88 Z2895 88) 120),Z7143,(R u120 (R u88 Z2895 88) 120),(R u120 (R u88 Z2895 88) 120)⟩⟩,⟨⟨(R Z753 u80 80),Z4420,(R Z753 u80 80),(R Z753 u80 80)⟩,⟨Z1558,Z5442,Z1558,Z1558⟩,⟨Z2235,(R Z6322 u80 80),Z2235,Z2235⟩,⟨Z3211,Z7525,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3536,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1056 117),(R Z4951 u15 15),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1813,Z5709,Z1813,Z1813⟩,⟨(R u112 Z2485 112),Z6594,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R u1 Z398 1),Z3738,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1316,(R (R Z5112 u60 60) u124 124),Z1316,Z1316⟩,⟨Z1974,Z6001,Z1974,Z1974⟩,⟨(R u53 Z2728 53),(R Z6937 u80 80),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z619,(R Z4092 u15 15),Z619,Z619⟩,⟨(R Z1445 u124 124),Z5315,(R Z1445 u124 124),(R Z1445 u124 124)⟩,⟨Z2151,Z6190,Z2151,Z2151⟩,⟨(R u121 Z2930 121),Z7244,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4504 u60 60) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1598,(R (R Z5496 u60 60) u124 124),Z1598,Z1598⟩,⟨(R u112 Z2275 112),Z6369,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3321,Z7688,Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3333,Z7693,(R u1 Z5 1)⟩,⟨Z875,(R (R Z4544 u60 60) u124 124),Z875,Z875⟩,⟨(R Z1605 u87 87),Z5520,(R Z1605 u87 87),(R Z1605 u87 87)⟩,⟨Z2296,Z6386,Z2296,Z2296⟩⟩,⟨⟨(R u68 Z171 68),Z3566,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1070 u87 87),(R Z4956 u15 15),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1818,(R (R Z5729 u60 60) u124 124),Z1818,Z1818⟩,⟨(R (R u112 (R Z2504 u80 80) 112) u128 128),Z6610,(R (R u112 (R Z2504 u80 80) 112) u128 128),(R (R u112 (R Z2504 u80 80) 112) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),Z3753,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1325,(R (R Z5135 u60 60) u124 124),Z1325,Z1325⟩,⟨Z1984,Z6018,Z1984,Z1984⟩,⟨(R (R u53 Z2736 53) u61 61),Z6955,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u78 Z626 78),(R (R Z4178 u60 60) u124 124),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1452,Z5327,Z1452,Z1452⟩,⟨Z2160,Z6205,Z2160,Z2160⟩,⟨(R u121 Z2935 121),Z7347,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3382,Z7728,(R u65 Z27 65)⟩,⟨Z914,Z4620,Z914,Z914⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z5563 u60 60) u124 124),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2347,Z6438,Z2347,Z2347⟩⟩,⟨⟨(R u65 Z218 65),Z3595,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u88 Z1116 88),(R Z4990 u15 15),(R u88 Z1116 88),(R u88 Z1116 88)⟩,⟨(R u68 Z1859 68),(R (R Z5793 u60 60) u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2585,Z6662,Z2585,Z2585⟩⟩,⟨⟨(R u78 Z473 78),Z3799,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1349,(R Z5195 u87 87),Z1349,Z1349⟩,⟨Z2024,Z6066,Z2024,Z2024⟩,⟨(R u62 (R u53 Z2758 53) 62),Z7020,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨Z651,(R Z4250 u87 87),Z651,Z651⟩,⟨Z1499,(R (R Z5360 u60 60) u124 124),Z1499,Z1499⟩,⟨Z2183,Z6250,Z2183,Z2183⟩,⟨(R u57 Z2955 57),(R Z7440 u80 80),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3430,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z968 u87 87),(R (R Z4728 u60 60) u124 124),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1735,Z5608,Z1735,Z1735⟩,⟨Z2412,Z6526,Z2412,Z2412⟩⟩,⟨⟨(R Z302 u15 15),Z3649,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u120 (R u88 Z1223 88) 120),(R Z5020 u15 15),(R u120 (R u88 Z1223 88) 120),(R u120 (R u88 Z1223 88) 120)⟩,⟨(R u117 Z1914 117),Z5882,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2635,Z6738,Z2635,Z2635⟩⟩,⟨⟨Z535,Z3866,Z535,Z535⟩,⟨Z1386,(R Z5234 u87 87),Z1386,Z1386⟩,⟨(R u120 (R u112 Z2064 112) 120),Z6114,(R u120 (R u112 Z2064 112) 120),(R u120 (R u112 Z2064 112) 120)⟩,⟨(R u53 Z2820 53),Z7097,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z742,(R (R Z4360 u60 60) u124 124),Z742,Z742⟩,⟨(R u78 Z1532 78),Z5419,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2219,(R Z6294 u80 80),Z2219,Z2219⟩,⟨(R u121 Z3039 121),(R Z7477 u80 80),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3495,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u88 (R u68 Z1013 68) 88),(R (R (R (R Z4934 u15 15) u60 60) u87 87) u124 124),(R u88 (R u68 Z1013 68) 88),(R u88 (R u68 Z1013 68) 88)⟩,⟨Z1765,Z5662,Z1765,Z1765⟩,⟨Z2438,Z6561,Z2438,Z2438⟩⟩,⟨⟨(R u4 Z352 4),Z3719,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1279 121),Z5073,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1954,Z5974,Z1954,Z1954⟩,⟨(R (R Z2692 u56 56) u60 60),Z6845,(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩⟩,⟨⟨(R u4 Z564 4),Z3891,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1421,(R Z5284 u87 87),Z1421,Z1421⟩,⟨(R u121 Z2119 121),Z6157,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u120 Z2906 120) u128 128),(R Z7189 u80 80),(R (R u120 Z2906 120) u128 128),(R (R u120 Z2906 120) u128 128)⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),Z4438,(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨Z1568,Z5456,Z1568,Z1568⟩,⟨Z2240,(R Z6334 u80 80),Z2240,Z2240⟩,⟨Z3256,Z7546,Z3256,Z3256⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3341,Z7699,(R u1 Z11 1)⟩,⟨Z887,(R (R Z4580 u60 60) u124 124),Z887,Z887⟩,⟨Z1612,(R (R Z5529 u60 60) u124 124),Z1612,Z1612⟩,⟨(R Z2316 u61 61),Z6405,(R Z2316 u61 61),(R Z2316 u61 61)⟩⟩,⟨⟨Z175,Z3577,Z175,Z175⟩,⟨Z1093,(R Z4965 u15 15),Z1093,Z1093⟩,⟨(R u4 Z1828 4),(R (R Z5751 u60 60) u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6618,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z431 65),Z3778,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1330,(R (R Z5154 u60 60) u124 124),Z1330,Z1330⟩,⟨Z2001,Z6030,Z2001,Z2001⟩,⟨(R u117 Z2740 117),Z6985,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 Z631 78),Z4187,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1470 u61 61),Z5331,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2164,Z6214,Z2164,Z2164⟩,⟨(R u121 Z2939 121),(R Z7401 u80 80),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3390,Z7756,(R u65 Z31 65)⟩,⟨Z935,Z4674,Z935,Z935⟩,⟨(R u65 Z1692 65),Z5576,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2356 62),Z6494,(R u62 Z2356 62),(R u62 Z2356 62)⟩⟩,⟨⟨(R Z249 u14 14),Z3620,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1121,(R Z4994 u15 15),Z1121,Z1121⟩,⟨(R u68 Z1864 68),Z5810,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2605,Z6681,Z2605,Z2605⟩⟩,⟨⟨(R u78 Z485 78),Z3806,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1368,(R Z5207 u87 87),Z1368,Z1368⟩,⟨Z2028,Z6074,Z2028,Z2028⟩,⟨(R u62 (R u53 Z2762 53) 62),Z7048,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R u78 Z686 78),Z4264,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u62 Z1504 62),Z5376,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2187,Z6261,Z2187,Z2187⟩,⟨(R u121 Z2982 121),(R Z7454 u80 80),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3469,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z978 4),(R Z4908 u15 15),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1743,Z5617,Z1743,Z1743⟩,⟨(R (R Z2424 u15 15) u48 48),Z6538,(R (R Z2424 u15 15) u48 48),(R (R Z2424 u15 15) u48 48)⟩⟩,⟨⟨Z322,Z3677,Z322,Z322⟩,⟨(R u88 (R Z1229 u87 87) 88),(R Z5031 u15 15),(R u88 (R Z1229 u87 87) 88),(R u88 (R Z1229 u87 87) 88)⟩,⟨Z1929,Z5918,Z1929,Z1929⟩,⟨Z2647,(R Z6782 u80 80),Z2647,Z2647⟩⟩,⟨⟨Z543,Z3875,Z543,Z543⟩,⟨Z1390,(R (R (R Z5255 u60 60) u87 87) u124 124),Z1390,Z1390⟩,⟨(R u112 Z2071 112),Z6126,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u120 (R u117 Z2834 117) 120),Z7124,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z746,Z4376,Z746,Z746⟩,⟨(R u78 Z1540 78),Z5423,(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨Z2223,(R Z6306 u80 80),Z2223,Z2223⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7491,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3503,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u53 Z1027 53),(R Z4939 u15 15),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1789,(R (R Z5677 u60 60) u124 124),Z1789,Z1789⟩,⟨Z2444,Z6572,Z2444,Z2444⟩⟩,⟨⟨(R u88 (R u68 Z372 68) 88),Z3727,(R u88 (R u68 Z372 68) 88),(R u88 (R u68 Z372 68) 88)⟩,⟨Z1300,(R (R Z5085 u60 60) u124 124),Z1300,Z1300⟩,⟨Z1963,Z5986,Z1963,Z1963⟩,⟨(R u120 Z2704 120),Z6870,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4066 u15 15),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1426,(R Z5298 u87 87),Z1426,Z1426⟩,⟨(R u121 Z2126 121),Z6169,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2920 57),(R Z7197 u80 80),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z784 u14 14) u48 48),Z4466,(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨Z1583,(R (R Z5470 u60 60) u124 124),Z1583,Z1583⟩,⟨(R Z2266 u60 60),(R Z6342 u80 80),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R Z3260 u128 128),Z7585,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3355,Z7709,(R u1 Z18 1)⟩,⟨Z895,Z4588,Z895,Z895⟩,⟨(R u64 Z1619 64),Z5541,(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨(R Z2321 u61 61),Z6414,(R Z2321 u61 61),(R Z2321 u61 61)⟩⟩,⟨⟨(R u1 Z186 1),Z3583,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u88 Z1103 88),(R Z4969 u15 15),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨(R u4 Z1836 4),Z5762,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6634,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z456,Z3786,Z456,Z456⟩,⟨Z1336,(R (R Z5169 u60 60) u124 124),Z1336,Z1336⟩,⟨Z2007,(R Z6042 u80 80),Z2007,Z2007⟩,⟨(R u117 Z2744 117),Z6990,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4200 u87 87),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1476,Z5339,Z1476,Z1476⟩,⟨Z2173,Z6226,Z2173,Z2173⟩,⟨(R u121 Z2943 121),(R Z7414 u80 80),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3417,Z7797,(R u4 (R u1 Z36 1) 4)⟩,⟨Z942,(R (R Z4697 u60 60) u124 124),Z942,Z942⟩,⟨(R u65 Z1703 65),Z5588,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u112 (R u78 Z2378 78) 112),Z6506,(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩⟩,⟨⟨(R u78 Z262 78),Z3635,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1146,(R Z5001 u15 15),Z1146,Z1146⟩,⟨(R u53 Z1885 53),(R (R Z5829 u60 60) u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2609,Z6694,Z2609,Z2609⟩⟩,⟨⟨(R Z515 u15 15),Z3830,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1374,(R Z5214 u87 87),Z1374,Z1374⟩,⟨(R (R Z2051 u48 48) u56 56),Z6094,(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z7073 u80 80),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z4304 u60 60) u124 124),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1511,(R (R Z5394 u60 60) u124 124),Z1511,Z1511⟩,⟨Z2195,Z6270,Z2195,Z2195⟩,⟨(R u57 Z3011 57),(R Z7462 u80 80),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3473,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u4 Z990 4),(R (R (R Z4918 u15 15) u60 60) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1750,(R (R Z5629 u60 60) u124 124),Z1750,Z1750⟩,⟨(R u112 Z2430 112),Z6546,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨(R Z332 u87 87),Z3691,(R Z332 u87 87),(R Z332 u87 87)⟩,⟨(R u57 Z1248 57),(R (R (R Z5044 u15 15) u60 60) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1937,Z5958,Z1937,Z1937⟩,⟨Z2660,Z6796,Z2660,Z2660⟩⟩,⟨⟨(R u4 Z548 4),Z3879,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1394,(R (R (R Z5265 u60 60) u87 87) u124 124),Z1394,Z1394⟩,⟨(R u57 Z2086 57),Z6137,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2846 117),Z7138,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z750,Z4417,Z750,Z750⟩,⟨Z1554,Z5435,Z1554,Z1554⟩,⟨Z2230,(R Z6317 u80 80),Z2230,Z2230⟩,⟨(R u64 (R u62 Z3172 62) 64),Z7514,(R u64 (R u62 Z3172 62) 64),(R u64 (R u62 Z3172 62) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3530,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u53 Z1039 53),(R Z4943 u15 15),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1799,Z5697,Z1799,Z1799⟩,⟨Z2453,Z6588,Z2453,Z2453⟩⟩,⟨⟨(R u1 Z389 1),Z3733,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1311,(R (R Z5099 u60 60) u124 124),Z1311,Z1311⟩,⟨Z1971,Z5996,Z1971,Z1971⟩,⟨(R u53 Z2724 53),Z6910,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z595 u80 80),(R Z4080 u15 15),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R Z1442 u124 124),(R (R (R Z5311 u60 60) u87 87) u124 124),(R Z1442 u124 124),(R Z1442 u124 124)⟩,⟨Z2145,Z6178,Z2145,Z2145⟩,⟨(R u57 Z2927 57),Z7238,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4480,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1591,(R (R Z5485 u60 60) u124 124),Z1591,Z1591⟩,⟨Z2270,Z6361,Z2270,Z2270⟩,⟨(R u64 (R (R (R Z3289 u48 48) u56 56) u60 60) 64),Z7594,(R u64 (R (R (R Z3289 u48 48) u56 56) u60 60) 64),(R u64 (R (R (R Z3289 u48 48) u56 56) u60 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3373,Z7715,(R u65 Z23 65)⟩,⟨Z903,(R (R Z4609 u60 60) u124 124),Z903,Z903⟩,⟨Z1633,Z5550,Z1633,Z1633⟩,⟨Z2342,Z6422,Z2342,Z2342⟩⟩,⟨⟨(R u65 Z208 65),Z3589,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1110,(R Z4980 u15 15),Z1110,Z1110⟩,⟨(R u68 Z1851 68),(R (R Z5776 u60 60) u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2573,Z6642,Z2573,Z2573⟩⟩,⟨⟨(R Z465 u14 14),Z3793,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨Z1340,(R (R Z5184 u60 60) u124 124),Z1340,Z1340⟩,⟨Z2012,Z6050,Z2012,Z2012⟩,⟨(R u117 Z2749 117),Z7009,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z640,(R (R (R Z4241 u60 60) u87 87) u124 124),Z640,Z640⟩,⟨Z1495,Z5346,Z1495,Z1495⟩,⟨Z2177,Z6238,Z2177,Z2177⟩,⟨(R u62 (R u57 Z2951 57) 62),(R Z7435 u80 80),(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3424,Z7806,(R u68 (R u65 Z62 65) 68)⟩,⟨Z958,Z4708,Z958,Z958⟩,⟨Z1723,Z5599,Z1723,Z1723⟩,⟨(R u112 (R u78 Z2387 78) 112),Z6518,(R u112 (R u78 Z2387 78) 112),(R u112 (R u78 Z2387 78) 112)⟩⟩,⟨⟨(R u78 Z274 78),Z3642,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1155,(R Z5011 u15 15),Z1155,Z1155⟩,⟨(R u117 Z1907 117),Z5856,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2620,Z6725,Z2620,Z2620⟩⟩,⟨⟨Z526,Z3839,Z526,Z526⟩,⟨Z1378,(R Z5222 u87 87),Z1378,Z1378⟩,⟨(R (R Z2056 u48 48) u56 56),Z6106,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨Z2806,Z7089,Z2806,Z2806⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z4312,(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨Z1527,(R (R Z5409 u60 60) u124 124),Z1527,Z1527⟩,⟨Z2207,Z6282,Z2207,Z2207⟩,⟨(R u57 Z3015 57),(R Z7470 u80 80),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3488,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u68 Z1006 68),(R (R Z4923 u15 15) u87 87),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1761,(R (R Z5644 u60 60) u124 124),Z1761,Z1761⟩,⟨(R u112 Z2434 112),Z6554,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨(R u4 Z339 4),Z3710,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1271 121),(R Z5060 u87 87),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1948,Z5966,Z1948,Z1948⟩,⟨Z2665,Z6832,Z2665,Z2665⟩⟩,⟨⟨(R u4 Z557 4),Z3883,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1415,(R Z5276 u87 87),Z1415,Z1415⟩,⟨(R u57 Z2102 57),Z6146,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u120 Z2897 120),Z7148,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R Z754 u80 80),Z4422,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1560,Z5443,Z1560,Z1560⟩,⟨Z2236,(R Z6326 u80 80),Z2236,Z2236⟩,⟨(R u64 Z3218 64),Z7527,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3538,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u117 Z1058 117),(R Z4952 u15 15),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1814,(R (R Z5714 u60 60) u124 124),Z1814,Z1814⟩,⟨(R u112 Z2491 112),Z6601,(R u112 Z2491 112),(R u112 Z2491 112)⟩⟩,⟨⟨(R u65 Z415 65),Z3739,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1317,Z5114,Z1317,Z1317⟩,⟨Z1975,Z6002,Z1975,Z1975⟩,⟨(R u53 Z2729 53),(R Z6940 u80 80),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4104 u15 15),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R Z1446 u124 124),Z5316,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨Z2154,Z6193,Z2154,Z2154⟩,⟨(R u121 Z2931 121),Z7279,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z851 65),Z4510,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1600 u87 87),Z5502,(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R u112 Z2279 112),Z6370,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3323,Z7689,Z3323,Z3323⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3335,Z7694,(R u1 Z6 1)⟩,⟨Z879,Z4556,Z879,Z879⟩,⟨Z1606,Z5521,Z1606,Z1606⟩,⟨Z2299,Z6390,Z2299,Z2299⟩⟩,⟨⟨(R u68 Z172 68),Z3568,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1076,(R Z4957 u15 15),Z1076,Z1076⟩,⟨(R u4 Z1822 4),Z5731,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R (R u112 (R Z2505 u80 80) 112) u128 128),Z6613,(R (R u112 (R Z2505 u80 80) 112) u128 128),(R (R u112 (R Z2505 u80 80) 112) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),Z3756,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1326,Z5137,Z1326,Z1326⟩,⟨Z1985,Z6021,Z1985,Z1985⟩,⟨(R u117 Z2737 117),Z6982,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u78 Z627 78),(R (R Z4180 u60 60) u124 124),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1455,Z5328,Z1455,Z1455⟩,⟨Z2161,Z6206,Z2161,Z2161⟩,⟨(R u121 Z2936 121),Z7348,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3384,Z7737,(R u65 Z28 65)⟩,⟨Z915,(R (R Z4638 u60 60) u124 124),Z915,Z915⟩,⟨(R u1 Z1663 1),Z5565,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2348,Z6441,Z2348,Z2348⟩⟩,⟨⟨(R u65 Z219 65),Z3596,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u88 Z1117 88),(R Z4991 u15 15),(R u88 Z1117 88),(R u88 Z1117 88)⟩,⟨(R u68 Z1860 68),Z5802,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2598,Z6666,Z2598,Z2598⟩⟩,⟨⟨(R u78 Z478 78),Z3800,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1358,(R Z5199 u87 87),Z1358,Z1358⟩,⟨Z2025,Z6069,Z2025,Z2025⟩,⟨(R u53 Z2759 53),Z7023,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4252 u87 87),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1500,Z5362,Z1500,Z1500⟩,⟨Z2184,Z6253,Z2184,Z2184⟩,⟨(R u57 Z2956 57),(R Z7441 u80 80),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3441,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z969 u87 87),(R Z4905 u15 15),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1736,Z5609,Z1736,Z1736⟩,⟨Z2413,Z6533,Z2413,Z2413⟩⟩,⟨⟨(R Z303 u15 15),Z3651,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u120 (R u88 Z1224 88) 120),(R Z5021 u15 15),(R u120 (R u88 Z1224 88) 120),(R u120 (R u88 Z1224 88) 120)⟩,⟨(R u117 Z1917 117),Z5890,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2639,Z6739,Z2639,Z2639⟩⟩,⟨⟨Z538,Z3868,Z538,Z538⟩,⟨Z1387,(R Z5239 u87 87),Z1387,Z1387⟩,⟨(R u112 Z2065 112),Z6117,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u53 Z2821 53),Z7118,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z743,Z4368,Z743,Z743⟩,⟨(R u78 Z1534 78),Z5420,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2220,(R Z6297 u80 80),Z2220,Z2220⟩,⟨(R u121 Z3040 121),(R Z7483 u80 80),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3498,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u88 (R u68 Z1015 68) 88),(R (R Z4936 u15 15) u87 87),(R u88 (R u68 Z1015 68) 88),(R u88 (R u68 Z1015 68) 88)⟩,⟨Z1782,(R (R Z5669 u60 60) u124 124),Z1782,Z1782⟩,⟨Z2439,Z6562,Z2439,Z2439⟩⟩,⟨⟨(R u68 Z361 68),Z3721,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1280 121),Z5074,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1957,Z5977,Z1957,Z1957⟩,⟨(R u120 Z2693 120),Z6852,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4056 u15 15) u87 87),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1422,(R Z5287 u87 87),Z1422,Z1422⟩,⟨(R u121 Z2121 121),Z6158,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2916 57),(R Z7191 u80 80),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u48 48),Z4440,(R (R (R Z781 u14 14) u15 15) u48 48),(R (R (R Z781 u14 14) u15 15) u48 48)⟩,⟨Z1571,(R (R Z5461 u60 60) u124 124),Z1571,Z1571⟩,⟨Z2241,(R Z6337 u80 80),Z2241,Z2241⟩,⟨Z3257,Z7562,Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3351,Z7701,(R u1 Z12 1)⟩,⟨Z888,Z4585,Z888,Z888⟩,⟨(R u64 Z1613 64),Z5532,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R Z2318 u61 61),Z6406,(R Z2318 u61 61),(R Z2318 u61 61)⟩⟩,⟨⟨(R u1 Z176 1),Z3579,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1098 u24 24),(R Z4966 u15 15),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R u4 Z1831 4),Z5753,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6621,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z436,Z3780,Z436,Z436⟩,⟨Z1331,Z5156,Z1331,Z1331⟩,⟨Z2003,Z6033,Z2003,Z2003⟩,⟨(R u117 Z2741 117),Z6986,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 Z632 78),Z4188,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1471 u61 61),Z5332,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2166,Z6218,Z2166,Z2166⟩,⟨(R u121 Z2940 121),(R Z7402 u80 80),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3412,Z7772,(R u65 Z32 65)⟩,⟨Z938,Z4676,Z938,Z938⟩,⟨(R u65 Z1694 65),(R (R Z5578 u60 60) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2365 62),Z6501,(R u62 Z2365 62),(R u62 Z2365 62)⟩⟩,⟨⟨(R Z250 u14 14),Z3621,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1122,(R Z4996 u15 15),Z1122,Z1122⟩,⟨Z1871,(R (R Z5815 u60 60) u124 124),Z1871,Z1871⟩,⟨Z2606,Z6682,Z2606,Z2606⟩⟩,⟨⟨Z490,Z3808,Z490,Z490⟩,⟨Z1370,(R Z5208 u87 87),Z1370,Z1370⟩,⟨Z2029,Z6078,Z2029,Z2029⟩,⟨(R u53 Z2763 53),(R Z7068 u80 80),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u78 Z687 78),Z4268,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1505,(R (R Z5379 u60 60) u124 124),Z1505,Z1505⟩,⟨Z2188,Z6262,Z2188,Z2188⟩,⟨(R (R Z2998 u124 124) u126 126),(R Z7455 u80 80),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3470,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z980 4),(R Z4909 u15 15),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1744,(R (R Z5622 u60 60) u124 124),Z1744,Z1744⟩,⟨(R (R Z2426 u15 15) u48 48),Z6541,(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩⟩,⟨⟨(R Z328 u87 87),Z3682,(R Z328 u87 87),(R Z328 u87 87)⟩,⟨Z1235,(R (R (R Z5033 u15 15) u60 60) u124 124),Z1235,Z1235⟩,⟨Z1931,Z5922,Z1931,Z1931⟩,⟨Z2648,(R Z6785 u80 80),Z2648,Z2648⟩⟩,⟨⟨Z544,Z3876,Z544,Z544⟩,⟨Z1391,(R Z5257 u87 87),Z1391,Z1391⟩,⟨(R u120 Z2072 120),Z6129,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u120 (R u117 Z2835 117) 120),Z7126,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨Z747,Z4380,Z747,Z747⟩,⟨(R u78 Z1543 78),(R (R Z5428 u60 60) u124 124),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2224,(R Z6309 u80 80),Z2224,Z2224⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7499,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3505,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u53 Z1032 53),(R Z4940 u15 15),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1790,(R (R Z5684 u60 60) u124 124),Z1790,Z1790⟩,⟨Z2445,Z6574,Z2445,Z2445⟩⟩,⟨⟨(R u68 Z373 68),Z3729,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1302,Z5087,Z1302,Z1302⟩,⟨Z1965,Z5989,Z1965,Z1965⟩,⟨(R u120 Z2705 120),Z6890,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4068 u15 15),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1431,(R (R (R Z5300 u60 60) u87 87) u124 124),Z1431,Z1431⟩,⟨(R u121 Z2128 121),Z6170,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2921 57),(R Z7198 u80 80),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4468,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1585,Z5472,Z1585,Z1585⟩,⟨(R (R Z2267 u48 48) u60 60),Z6350,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨(R Z3261 u128 128),Z7586,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3357,Z7710,(R u65 Z20 65)⟩,⟨Z897,Z4592,Z897,Z897⟩,⟨(R u64 Z1622 64),Z5542,(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨Z2322,Z6417,Z2322,Z2322⟩⟩,⟨⟨(R u65 Z202 65),Z3585,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u88 Z1104 88),(R (R (R Z4976 u15 15) u60 60) u124 124),(R u88 Z1104 88),(R u88 Z1104 88)⟩,⟨(R u4 Z1837 4),Z5763,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6637,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R Z461 u14 14),Z3787,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1337,Z5171,Z1337,Z1337⟩,⟨Z2008,Z6045,Z2008,Z2008⟩,⟨(R u117 Z2745 117),Z6993,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z637,(R Z4202 u87 87),Z637,Z637⟩,⟨Z1481,Z5340,Z1481,Z1481⟩,⟨Z2174,(R Z6233 u80 80),Z2174,Z2174⟩,⟨(R u121 Z2944 121),(R Z7417 u80 80),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3418,Z7799,(R u4 (R u1 Z37 1) 4)⟩,⟨Z943,(R (R Z4698 u60 60) u124 124),Z943,Z943⟩,⟨Z1706,Z5590,Z1706,Z1706⟩,⟨(R u78 Z2381 78),Z6510,(R u78 Z2381 78),(R u78 Z2381 78)⟩⟩,⟨⟨(R u78 Z263 78),Z3637,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1147,(R Z5003 u15 15),Z1147,Z1147⟩,⟨(R u117 Z1900 117),Z5831,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2611,Z6702,Z2611,Z2611⟩⟩,⟨⟨Z517,Z3833,Z517,Z517⟩,⟨Z1375,(R Z5217 u87 87),Z1375,Z1375⟩,⟨(R Z2052 u48 48),Z6101,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u117 Z2785 117),(R Z7077 u80 80),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u78 Z697 78),Z4309,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u62 Z1513 62),Z5403,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2196,Z6273,Z2196,Z2196⟩,⟨(R u57 Z3012 57),(R Z7464 u80 80),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3475,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u68 Z999 68),(R Z4920 u15 15),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1752,Z5631,Z1752,Z1752⟩,⟨(R u112 Z2431 112),Z6549,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨(R Z333 u87 87),Z3692,(R Z333 u87 87),(R Z333 u87 87)⟩,⟨(R u121 Z1265 121),(R (R (R Z5048 u15 15) u60 60) u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1939,Z5961,Z1939,Z1939⟩,⟨Z2661,Z6829,Z2661,Z2661⟩⟩,⟨⟨(R u4 Z551 4),Z3880,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1395,(R Z5267 u87 87),Z1395,Z1395⟩,⟨(R u57 Z2089 57),Z6138,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u120 Z2891 120),Z7139,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z751,Z4418,Z751,Z751⟩,⟨Z1555,Z5437,Z1555,Z1555⟩,⟨Z2233,(R Z6318 u80 80),Z2233,Z2233⟩,⟨(R u64 (R u62 Z3174 62) 64),Z7516,(R u64 (R u62 Z3174 62) 64),(R u64 (R u62 Z3174 62) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3531,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u53 Z1041 53),(R Z4947 u15 15),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1802,(R (R Z5699 u60 60) u124 124),Z1802,Z1802⟩,⟨(R u112 Z2481 112),Z6589,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R u1 Z392 1),Z3735,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1313,Z5102,Z1313,Z1313⟩,⟨Z1972,Z5997,Z1972,Z1972⟩,⟨(R u53 Z2725 53),Z6928,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z599,(R Z4084 u15 15),Z599,Z599⟩,⟨(R Z1443 u124 124),Z5313,(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨Z2147,Z6182,Z2147,Z2147⟩,⟨(R u57 Z2928 57),Z7239,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4484,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1592,Z5487,Z1592,Z1592⟩,⟨Z2272,Z6362,Z2272,Z2272⟩,⟨Z3317,Z7601,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3375,Z7719,(R u65 Z24 65)⟩,⟨Z908,(R (R Z4610 u60 60) u124 124),Z908,Z908⟩,⟨(R u88 Z1634 88),Z5551,(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨Z2344,Z6426,Z2344,Z2344⟩⟩,⟨⟨(R u65 Z212 65),Z3591,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u88 Z1113 88),(R Z4982 u15 15),(R u88 Z1113 88),(R u88 Z1113 88)⟩,⟨(R u68 Z1853 68),(R (R Z5780 u60 60) u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2576,Z6645,Z2576,Z2576⟩⟩,⟨⟨(R Z466 u14 14),Z3794,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1341,Z5186,Z1341,Z1341⟩,⟨Z2013,Z6057,Z2013,Z2013⟩,⟨(R u117 Z2750 117),Z7012,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z641,(R (R (R Z4242 u60 60) u87 87) u124 124),Z641,Z641⟩,⟨Z1496,(R (R Z5349 u60 60) u124 124),Z1496,Z1496⟩,⟨Z2178,Z6241,Z2178,Z2178⟩,⟨(R u62 (R u57 Z2952 57) 62),(R Z7437 u80 80),(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3425,Z7821,(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z964 u87 87),(R (R Z4725 u60 60) u124 124),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1724,Z5600,Z1724,Z1724⟩,⟨(R u112 (R u78 Z2389 78) 112),Z6521,(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩⟩,⟨⟨Z277,Z3644,Z277,Z277⟩,⟨(R u88 Z1219 88),(R Z5012 u15 15),(R u88 Z1219 88),(R u88 Z1219 88)⟩,⟨(R u117 Z1909 117),(R (R Z5861 u60 60) u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2621,Z6727,Z2621,Z2621⟩⟩,⟨⟨Z529,Z3841,Z529,Z529⟩,⟨Z1379,(R Z5224 u87 87),Z1379,Z1379⟩,⟨(R u112 Z2058 112),(R Z6109 u80 80),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u53 Z2817 53),Z7091,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),Z4316,(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨Z1528,Z5411,Z1528,Z1528⟩,⟨Z2210,Z6285,Z2210,Z2210⟩,⟨(R u121 Z3036 121),(R Z7471 u80 80),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3489,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u88 (R u68 Z1008 68) 88),(R (R Z4924 u15 15) u87 87),(R u88 (R u68 Z1008 68) 88),(R u88 (R u68 Z1008 68) 88)⟩,⟨Z1762,Z5646,Z1762,Z1762⟩,⟨(R u112 Z2435 112),Z6556,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨(R u4 Z341 4),Z3712,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1274 121),(R Z5064 u87 87),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1949,(R Z5969 u80 80),Z1949,Z1949⟩,⟨Z2666,Z6835,Z2666,Z2666⟩⟩,⟨⟨(R u4 Z560 4),Z3884,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1418 u60 60),(R Z5277 u87 87),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u121 Z2112 121),Z6149,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u120 (R u88 Z2898 88) 120),Z7152,(R u120 (R u88 Z2898 88) 120),(R u120 (R u88 Z2898 88) 120)⟩⟩,⟨⟨(R Z755 u80 80),Z4424,(R Z755 u80 80),(R Z755 u80 80)⟩,⟨Z1562,Z5444,Z1562,Z1562⟩,⟨Z2237,(R Z6329 u80 80),Z2237,Z2237⟩,⟨(R u64 Z3219 64),Z7535,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3540,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1059 117),(R Z4953 u15 15),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1815,Z5716,Z1815,Z1815⟩,⟨(R (R u112 Z2501 112) u128 128),Z6602,(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z3741,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1319,(R (R Z5124 u60 60) u124 124),Z1319,Z1319⟩,⟨Z1976,Z6006,Z1976,Z1976⟩,⟨(R u53 Z2731 53),(R Z6942 u80 80),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R (R Z4110 u15 15) u60 60) u124 124),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1447,Z5318,Z1447,Z1447⟩,⟨Z2157,Z6194,Z2157,Z2157⟩,⟨(R u121 Z2932 121),Z7287,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z859,Z4520,Z859,Z859⟩,⟨(R Z1601 u87 87),(R (R Z5507 u60 60) u124 124),(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨(R u112 Z2281 112),Z6374,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3325,Z7690,Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3337,Z7697,(R u1 Z8 1)⟩,⟨Z882,Z4568,Z882,Z882⟩,⟨Z1609,Z5523,Z1609,Z1609⟩,⟨Z2302,Z6393,Z2302,Z2302⟩⟩,⟨⟨(R u68 Z173 68),Z3574,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1081,(R Z4958 u15 15),Z1081,Z1081⟩,⟨(R u4 Z1825 4),(R (R Z5740 u60 60) u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R (R u112 (R Z2506 u80 80) 112) u128 128),Z6614,(R (R u112 (R Z2506 u80 80) 112) u128 128),(R (R u112 (R Z2506 u80 80) 112) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z3763,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1328,(R (R Z5145 u60 60) u124 124),Z1328,Z1328⟩,⟨Z1986,Z6022,Z1986,Z1986⟩,⟨(R u117 Z2738 117),Z6983,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u78 Z628 78),Z4185,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1464,Z5329,Z1464,Z1464⟩,⟨Z2162,Z6210,Z2162,Z2162⟩,⟨(R u121 Z2937 121),Z7349,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3385,Z7738,(R u65 Z29 65)⟩,⟨Z916,(R (R Z4640 u60 60) u124 124),Z916,Z916⟩,⟨Z1680,Z5572,Z1680,Z1680⟩,⟨Z2353,Z6442,Z2353,Z2353⟩⟩,⟨⟨Z225,Z3613,Z225,Z225⟩,⟨(R u88 Z1118 88),(R Z4992 u15 15),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨(R u68 Z1862 68),(R (R Z5804 u60 60) u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2601,Z6674,Z2601,Z2601⟩⟩,⟨⟨(R u78 Z479 78),Z3801,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1363,(R Z5202 u87 87),Z1363,Z1363⟩,⟨Z2026,Z6070,Z2026,Z2026⟩,⟨(R u53 Z2760 53),(R Z7038 u80 80),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z684 78),Z4256,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1501,(R (R Z5370 u60 60) u124 124),Z1501,Z1501⟩,⟨Z2185,Z6254,Z2185,Z2185⟩,⟨(R u121 Z2980 121),(R Z7447 u80 80),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3443,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z970,(R Z4906 u15 15),Z970,Z970⟩,⟨Z1738,(R (R Z5614 u60 60) u124 124),Z1738,Z1738⟩,⟨Z2415,Z6534,Z2415,Z2415⟩⟩,⟨⟨(R Z306 u15 15),Z3671,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u120 (R u88 Z1226 88) 120),(R (R (R Z5026 u15 15) u60 60) u124 124),(R u120 (R u88 Z1226 88) 120),(R u120 (R u88 Z1226 88) 120)⟩,⟨Z1919,Z5910,Z1919,Z1919⟩,⟨Z2645,Z6740,Z2645,Z2645⟩⟩,⟨⟨Z540,Z3873,Z540,Z540⟩,⟨Z1388,(R (R (R Z5244 u60 60) u87 87) u124 124),Z1388,Z1388⟩,⟨(R u112 Z2067 112),Z6118,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u53 Z2822 53),Z7119,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z744,Z4370,Z744,Z744⟩,⟨Z1537,Z5421,Z1537,Z1537⟩,⟨Z2221,(R Z6298 u80 80),Z2221,Z2221⟩,⟨(R u121 Z3041 121),(R Z7484 u80 80),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3500,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u68 Z1016 68),(R Z4937 u15 15),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1787,Z5671,Z1787,Z1787⟩,⟨Z2440,Z6569,Z2440,Z2440⟩⟩,⟨⟨(R u88 (R u68 Z366 68) 88),Z3725,(R u88 (R u68 Z366 68) 88),(R u88 (R u68 Z366 68) 88)⟩,⟨Z1288,Z5075,Z1288,Z1288⟩,⟨Z1961,Z5978,Z1961,Z1961⟩,⟨(R u120 Z2698 120),Z6859,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4062 u15 15),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1423,(R (R (R Z5289 u60 60) u87 87) u124 124),Z1423,Z1423⟩,⟨(R u121 Z2123 121),Z6161,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2917 57),(R Z7193 u80 80),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u48 48),(R (R Z4458 u60 60) u124 124),(R (R (R Z782 u14 14) u15 15) u48 48),(R (R (R Z782 u14 14) u15 15) u48 48)⟩,⟨Z1580,Z5464,Z1580,Z1580⟩,⟨Z2242,(R Z6338 u80 80),Z2242,Z2242⟩,⟨(R Z3258 u128 128),Z7579,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3352,Z7702,(R u1 Z14 1)⟩,⟨Z892,Z4586,Z892,Z892⟩,⟨(R u64 Z1616 64),Z5534,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R Z2319 u61 61),Z6409,(R Z2319 u61 61),(R Z2319 u61 61)⟩⟩,⟨⟨(R u1 Z180 1),Z3581,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1100 u24 24),(R Z4967 u15 15),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u4 Z1833 4),(R (R Z5758 u60 60) u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6622,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z440,Z3782,Z440,Z440⟩,⟨Z1334,(R (R Z5162 u60 60) u124 124),Z1334,Z1334⟩,⟨Z2004,Z6037,Z2004,Z2004⟩,⟨(R u117 Z2742 117),Z6988,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4192 u87 87),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1472 u61 61),Z5334,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2167,Z6222,Z2167,Z2167⟩,⟨(R u121 Z2941 121),(R Z7405 u80 80),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3413,Z7783,(R u65 Z33 65)⟩,⟨Z940,(R (R Z4682 u60 60) u124 124),Z940,Z940⟩,⟨(R u65 Z1698 65),(R (R Z5585 u60 60) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2370 u14 14) u48 48),Z6502,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩⟩,⟨⟨(R Z253 u14 14),Z3632,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1127,(R Z4997 u15 15),Z1127,Z1127⟩,⟨(R u53 Z1874 53),Z5823,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2607,Z6689,Z2607,Z2607⟩⟩,⟨⟨Z493,Z3809,Z493,Z493⟩,⟨Z1372,(R Z5209 u87 87),Z1372,Z1372⟩,⟨Z2030,Z6081,Z2030,Z2030⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z7071 u80 80),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u78 Z688 78),Z4296,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u62 Z1507 62),Z5381,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2189,Z6265,Z2189,Z2189⟩,⟨Z2999,(R Z7457 u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3471,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z984 4),(R Z4911 u15 15),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1746,Z5624,Z1746,Z1746⟩,⟨(R u112 Z2428 112),Z6542,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z329,Z3689,Z329,Z329⟩,⟨(R u57 Z1239 57),(R Z5035 u15 15),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1933,Z5954,Z1933,Z1933⟩,⟨Z2649,(R Z6787 u80 80),Z2649,Z2649⟩⟩,⟨⟨Z545,Z3877,Z545,Z545⟩,⟨Z1392,(R Z5259 u87 87),Z1392,Z1392⟩,⟨(R u120 (R u112 Z2073 112) 120),Z6130,(R u120 (R u112 Z2073 112) 120),(R u120 (R u112 Z2073 112) 120)⟩,⟨(R u117 Z2843 117),Z7131,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z748,(R (R Z4410 u60 60) u124 124),Z748,Z748⟩,⟨(R Z1548 u126 126),Z5430,(R Z1548 u126 126),(R Z1548 u126 126)⟩,⟨Z2225,(R Z6310 u80 80),Z2225,Z2225⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7512,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3506,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u53 Z1036 53),(R Z4941 u15 15),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1791,Z5686,Z1791,Z1791⟩,⟨Z2446,Z6578,Z2446,Z2446⟩⟩,⟨⟨(R u88 (R u68 Z379 68) 88),Z3730,(R u88 (R u68 Z379 68) 88),(R u88 (R u68 Z379 68) 88)⟩,⟨Z1305,Z5089,Z1305,Z1305⟩,⟨Z1966,Z5990,Z1966,Z1966⟩,⟨(R Z2716 u124 124),Z6892,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4070 u15 15),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1432,(R Z5302 u87 87),Z1432,Z1432⟩,⟨Z2131,(R Z6173 u80 80),Z2131,Z2131⟩,⟨(R u57 Z2922 57),Z7204,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z817 1),Z4472,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1586,Z5476,Z1586,Z1586⟩,⟨(R (R Z2268 u48 48) u60 60),Z6357,(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨Z3263,Z7589,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3359,Z7712,(R u65 Z21 65)⟩,⟨Z899,Z4600,Z899,Z899⟩,⟨(R u64 Z1625 64),Z5543,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2334,Z6418,Z2334,Z2334⟩⟩,⟨⟨(R u65 Z206 65),Z3586,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u88 Z1105 88),(R Z4978 u15 15),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R u4 Z1838 4),(R (R Z5765 u60 60) u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6638,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R Z462 u14 14),Z3789,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1338,(R (R Z5180 u60 60) u124 124),Z1338,Z1338⟩,⟨Z2009,Z6046,Z2009,Z2009⟩,⟨(R u117 Z2747 117),Z6997,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z638,(R Z4208 u87 87),Z638,Z638⟩,⟨Z1485,Z5341,Z1485,Z1485⟩,⟨Z2175,(R Z6234 u80 80),Z2175,Z2175⟩,⟨(R u121 Z2945 121),(R Z7419 u80 80),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3420,Z7801,(R u4 (R u1 Z38 1) 4)⟩,⟨Z945,(R (R Z4700 u60 60) u124 124),Z945,Z945⟩,⟨Z1712,(R (R Z5595 u60 60) u124 124),Z1712,Z1712⟩,⟨(R u78 Z2383 78),Z6513,(R u78 Z2383 78),(R u78 Z2383 78)⟩⟩,⟨⟨(R u78 Z268 78),Z3639,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R Z1151 u24 24),(R Z5004 u15 15),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u117 Z1903 117),(R (R Z5836 u60 60) u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2613,(R Z6716 u80 80),Z2613,Z2613⟩⟩,⟨⟨(R Z518 u15 15),Z3835,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1376,(R (R (R Z5219 u60 60) u87 87) u124 124),Z1376,Z1376⟩,⟨(R (R Z2054 u48 48) u56 56),Z6102,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u117 Z2786 117),(R Z7078 u80 80),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u78 Z698 78),Z4310,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u62 Z1515 62),(R (R Z5405 u60 60) u124 124),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2198,Z6277,Z2198,Z2198⟩,⟨(R u57 Z3013 57),(R Z7466 u80 80),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3477,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u88 (R u68 Z1002 68) 88),(R (R Z4921 u15 15) u87 87),(R u88 (R u68 Z1002 68) 88),(R u88 (R u68 Z1002 68) 88)⟩,⟨Z1755,(R (R Z5640 u60 60) u124 124),Z1755,Z1755⟩,⟨(R u112 Z2432 112),Z6550,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z334,Z3696,Z334,Z334⟩,⟨(R u121 Z1268 121),(R Z5050 u15 15),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1942,Z5962,Z1942,Z1942⟩,⟨Z2662,Z6830,Z2662,Z2662⟩⟩,⟨⟨(R u4 Z554 4),Z3881,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1396,(R Z5269 u87 87),Z1396,Z1396⟩,⟨(R u57 Z2095 57),Z6141,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u120 (R u88 Z2892 88) 120),Z7141,(R u120 (R u88 Z2892 88) 120),(R u120 (R u88 Z2892 88) 120)⟩⟩,⟨⟨(R Z752 u80 80),Z4419,(R Z752 u80 80),(R Z752 u80 80)⟩,⟨Z1557,(R (R Z5440 u60 60) u124 124),Z1557,Z1557⟩,⟨Z2234,(R Z6321 u80 80),Z2234,Z2234⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7518,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3534,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u53 Z1043 53),(R (R (R Z4949 u15 15) u60 60) u124 124),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1808,(R (R Z5706 u60 60) u124 124),Z1808,Z1808⟩,⟨(R u112 Z2482 112),Z6590,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R u1 Z396 1),Z3737,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1315,Z5105,Z1315,Z1315⟩,⟨Z1973,Z5998,Z1973,Z1973⟩,⟨(R u53 Z2726 53),(R Z6935 u80 80),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z618,(R Z4088 u15 15),Z618,Z618⟩,⟨(R Z1444 u124 124),Z5314,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2149,Z6189,Z2149,Z2149⟩,⟨(R (R u57 Z2929 57) u61 61),Z7243,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4502 u60 60) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1595,Z5494,Z1595,Z1595⟩,⟨(R u112 Z2273 112),Z6366,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3319,Z7627,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3376,Z7720,(R u65 Z25 65)⟩,⟨Z911,(R (R Z4612 u60 60) u124 124),Z911,Z911⟩,⟨(R u88 Z1637 88),(R (R Z5556 u60 60) u124 124),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨Z2345,Z6430,Z2345,Z2345⟩⟩,⟨⟨(R u65 Z213 65),Z3593,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u88 Z1114 88),(R Z4986 u15 15),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨(R u68 Z1854 68),Z5782,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2581,Z6646,Z2581,Z2581⟩⟩,⟨⟨(R u78 Z467 78),Z3795,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1346,(R (R Z5191 u60 60) u124 124),Z1346,Z1346⟩,⟨Z2014,Z6061,Z2014,Z2014⟩,⟨(R u117 Z2751 117),Z7014,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z644,(R (R (R Z4243 u60 60) u87 87) u124 124),Z644,Z644⟩,⟨Z1497,Z5351,Z1497,Z1497⟩,⟨Z2180,Z6242,Z2180,Z2180⟩,⟨(R u62 (R u57 Z2953 57) 62),(R Z7438 u80 80),(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3427,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z966 u87 87),(R (R Z4726 u60 60) u124 124),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1729,(R (R Z5605 u60 60) u124 124),Z1729,Z1729⟩,⟨(R u78 Z2392 78),Z6522,(R u78 Z2392 78),(R u78 Z2392 78)⟩⟩,⟨⟨Z281,Z3645,Z281,Z281⟩,⟨(R u120 (R u88 Z1221 88) 120),(R Z5013 u15 15),(R u120 (R u88 Z1221 88) 120),(R u120 (R u88 Z1221 88) 120)⟩,⟨(R u117 Z1911 117),(R (R Z5867 u60 60) u124 124),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2623,Z6734,Z2623,Z2623⟩⟩,⟨⟨Z531,Z3854,Z531,Z531⟩,⟨Z1381,(R Z5225 u87 87),Z1381,Z1381⟩,⟨(R u120 Z2059 120),(R Z6110 u80 80),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u53 Z2818 53),Z7093,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),Z4318,(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨(R u78 Z1529 78),(R (R Z5416 u60 60) u124 124),(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2216,Z6286,Z2216,Z2216⟩,⟨(R u121 Z3037 121),(R Z7472 u80 80),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3491,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z1010 68),(R (R Z4925 u15 15) u87 87),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1763,(R (R Z5651 u60 60) u124 124),Z1763,Z1763⟩,⟨(R u112 Z2436 112),Z6557,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨(R u4 Z345 4),Z3713,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1276 121),(R (R (R Z5070 u60 60) u87 87) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1950,(R Z5970 u80 80),Z1950,Z1950⟩,⟨(R Z2690 u60 60),Z6836,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u4 Z561 4),Z3885,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1419 u60 60),(R Z5280 u87 87),(R Z1419 u60 60),(R Z1419 u60 60)⟩,⟨(R u121 Z2115 121),Z6150,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u120 (R u88 Z2901 88) 120),Z7159,(R u120 (R u88 Z2901 88) 120),(R u120 (R u88 Z2901 88) 120)⟩⟩,⟨⟨(R Z756 u80 80),Z4428,(R Z756 u80 80),(R Z756 u80 80)⟩,⟨Z1564,(R (R Z5451 u60 60) u124 124),Z1564,Z1564⟩,⟨Z2238,(R Z6330 u80 80),Z2238,Z2238⟩,⟨(R u64 Z3221 64),Z7537,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3543,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 Z1067 117),(R Z4954 u15 15),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1816,Z5717,Z1816,Z1816⟩,⟨(R u112 (R Z2502 u80 80) 112),Z6606,(R u112 (R Z2502 u80 80) 112),(R u112 (R Z2502 u80 80) 112)⟩⟩,⟨⟨(R u65 Z421 65),Z3749,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1320,Z5126,Z1320,Z1320⟩,⟨Z1977,Z6009,Z1977,Z1977⟩,⟨(R u53 Z2732 53),Z6948,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R (R Z4112 u15 15) u60 60) u124 124),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1448,Z5319,Z1448,Z1448⟩,⟨Z2158,Z6201,Z2158,Z2158⟩,⟨(R u121 Z2933 121),(R Z7301 u80 80),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z864,Z4524,Z864,Z864⟩,⟨(R Z1603 u87 87),Z5509,(R Z1603 u87 87),(R Z1603 u87 87)⟩,⟨(R Z2292 u124 124),Z6378,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3327,Z7691,Z3327,Z3327⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34010 ok34010)
