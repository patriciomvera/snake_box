import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s19404 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 918836585008037946) (lf 548869) (lf 548869)) (node (lf 797232803100295312) (lf 7305631306099873546252) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 6107619407) (lf 8560118002699601379364) (lf 6107619407) (lf 6107619407)) (lf 3227913)) (node (node (lf 918828891648401546) (lf 1026932871938179148) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 105015911276699) (lf 7231862345302922264590) (lf 105015911276699) (lf 105015911276699)) (node (lf 136905372803301) (lf 7674737350748855124028) (lf 136905372803301) (lf 136905372803301)) (lf 3227993)) (node (node (lf 4228128783) (lf 140752723230734) (lf 4228128783) (lf 4228128783)) (node (lf 5973286981) (lf 1153018271696814102) (lf 5973286981) (lf 5973286981)) (lf 16175194287) (lf 14362001413)) (node (node (lf 15637749927) (lf 140754334122032) (lf 15637749927) (lf 15637749927)) (node (lf 1080978823225868432) (lf 1153035864151556122) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 66527500640313) (lf 102266258800686))) (node (node (node (lf 188423) (lf 138552156323916) (lf 188423) (lf 188423)) (node (lf 93091568025198314593337380) (lf 7231952416195958210572) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332555800609) (lf 1153024869840420902) (lf 53332555800609) (lf 53332555800609)) (lf 3260709)) (node (node (lf 3288604689) (lf 131948912312398) (lf 3288604689) (lf 3288604689)) (node (lf 34638576148527) (lf 8560136005003482988558) (lf 34638576148527) (lf 34638576148527)) (node (lf 909411) (lf 140750642446404) (lf 909411) (lf 909411)) (lf 3342697)) (node (node (lf 1335331) (lf 1022431474957811738) (lf 1335331) (lf 1335331)) (node (lf 5302231115) (lf 7674728322658879438870) (lf 5302231115) (lf 5302231115)) (lf 8892402629997261095088) (lf 17046683653)) (node (node (lf 11745452171) (lf 1044938474623098940) (lf 11745452171) (lf 11745452171)) (node (lf 1761367) (lf 6789194540624220913696) (lf 1761367) (lf 1761367)) (lf 9445854497302812360888) (lf 1026922976333217844))) (node (node (node (lf 1187975) (lf 139652339056726) (lf 1187975) (lf 1187975)) (node (lf 101717107859607) (lf 1153035863212032012) (lf 101717107859607) (lf 101717107859607)) (node (lf 107598678076771388835266596) (lf 882802290162434096) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3391797)) (node (node (lf 12215050374) (lf 1022399588180606988) (lf 12215050374) (lf 12215050374)) (node (lf 13356277955) (lf 7010456384819777716246) (lf 13356277955) (lf 13356277955)) (lf 1663147) (lf 3424633)) (node (node (lf 1026915284316102818) (lf 140752723378208) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 100344827939109294114947084) (lf 7674566195271317061658) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 9224480056518695862450) (lf 125353386082400)) (node (node (lf 130304812884133) (lf 114355853819984) (lf 130304812884133) (lf 130304812884133)) (node (lf 1108003719927611542) (lf 7231970441589584003104) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 14020088513050138345532) (lf 119852807864372))) (node (node (node (lf 13624254603) (lf 136354743648356) (lf 13624254603) (lf 13624254603)) (node (lf 66524279119897) (lf 7674539167076483022862) (lf 66524279119897) (lf 66524279119897)) (node (lf 62129454243941) (lf 1153025970560024632) (lf 62129454243941) (lf 62129454243941)) (lf 3195205)) (node (node (lf 10805797005) (lf 140752723214348) (lf 10805797005) (lf 10805797005)) (node (lf 56630687948871) (lf 720658409925640214) (lf 56630687948871) (lf 56630687948871)) (lf 15906676941) (lf 3473791)) (node (node (lf 8486322021408760414342) (lf 1022424878693253158) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 62127843418185) (lf 7674638252865355120666) (lf 62127843418185) (lf 62127843418185)) (lf 8121147479) (lf 125355869110316)) (node (node (lf 7010555477762724118670) (lf 639588119074684940) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1126020317460381850) (lf 8560181050895361425440) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 1148555360443678910) (lf 9298077847537477845046)))) (node (node (node (node (lf 548899) (lf 102261024473146) (lf 548899) (lf 548899)) (node (lf 1080961228892078224) (lf 6789140486433576091660) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 745551) (lf 7969930278730879074340) (lf 745551) (lf 745551)) (lf 3178765)) (node (node (lf 96216999387275) (lf 8855464088253328293964) (lf 96216999387275) (lf 96216999387275)) (node (lf 9224218816401005428890) (lf 7674593210272011567118) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 136904835899561) (lf 8560226102284798001212) (lf 136904835899561) (lf 136904835899561)) (lf 3318163)) (node (node (lf 4228079639) (lf 1022413882503069718) (lf 4228079639) (lf 4228079639)) (node (lf 7047159881) (lf 7674674279463350894614) (lf 7047159881) (lf 7047159881)) (lf 1974385) (lf 786439)) (node (node (lf 12416589993) (lf 1022435875017654328) (lf 12416589993) (lf 12416589993)) (node (lf 1794259) (lf 6493992592248802672672) (lf 1794259) (lf 1794259)) (lf 141303956300009) (lf 119858445107246))) (node (node (node (lf 1237127) (lf 786510) (lf 1237127) (lf 1237127)) (node (lf 1499191) (lf 8560117989505461846028) (lf 1499191) (lf 1499191)) (node (lf 843875) (lf 8560226090190170095654) (lf 843875) (lf 843875)) (lf 3211559)) (node (node (lf 10805715087) (lf 1080981565830070358) (lf 10805715087) (lf 10805715087)) (node (lf 69823216705583) (lf 7674728318260832927758) (lf 69823216705583) (lf 69823216705583)) (node (lf 1941731) (lf 972891874896052304) (lf 1941731) (lf 1941731)) (lf 3285391)) (node (node (lf 12013854883) (lf 1022408385615937568) (lf 12013854883) (lf 12013854883)) (node (lf 13758980235) (lf 7969930271034297679894) (lf 13758980235) (lf 13758980235)) (lf 2023669) (lf 981896878013235276)) (node (node (lf 33538393350181) (lf 1022425980218163268) (lf 33538393350181) (lf 33538393350181)) (node (lf 47834326425623) (lf 7305703374689027883040) (lf 47834326425623) (lf 47834326425623)) (lf 9445854496202495295672) (lf 14630469684))) (node (node (node (lf 1646737) (lf 131956025983066) (lf 1646737) (lf 1646737)) (node (lf 100617327796375) (lf 6493929531958414721038) (lf 100617327796375) (lf 100617327796375)) (node (lf 9003074085041039229092) (lf 7969930285327948841008) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3424567)) (node (node (lf 3825410071) (lf 1022408384273760268) (lf 3825410071) (lf 3825410071)) (node (lf 1613893) (lf 8559982887014198624278) (lf 1613893) (lf 1613893)) (lf 7584194637) (lf 3187075)) (node (node (lf 1368103) (lf 846766896543399972) (lf 1368103) (lf 1368103)) (node (lf 936861435992506508) (lf 1153009475872096282) (lf 936861435992506508) (lf 936861435992506508)) (lf 8389566565) (lf 1035953267681312868)) (node (node (lf 8707709976289488486540) (lf 140751447810128) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12691792317210438467608) (lf 8560136014899087638560) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 9445872513900345131196) (lf 125351037239348))) (node (node (node (lf 7453250302387237781643) (lf 136354877866086) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 136901614297257) (lf 6051252710184853962766) (lf 136901614297257) (lf 136901614297257)) (node (lf 62129454243881) (lf 7969885253729721565240) (lf 62129454243881) (lf 62129454243881)) (lf 3162439)) (node (node (lf 1319053) (lf 1022407284896333838) (lf 1319053) (lf 1319053)) (node (lf 127008023044291) (lf 7231862349700968775702) (lf 127008023044291) (lf 127008023044291)) (lf 15906480301) (lf 11543830572)) (node (node (lf 3288670247) (lf 124805710577702) (lf 3288670247) (lf 3288670247)) (node (lf 62128917192721) (lf 7674674281662374150170) (lf 62128917192721) (lf 62128917192721)) (lf 7986798647) (lf 139649520484396)) (node (node (lf 8781505959783715618958) (lf 6789077436038792790028) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 68725987057741) (lf 1153040262600785952) (lf 68725987057741) (lf 68725987057741)) (lf 141304224751857) (lf 112162668904506)))) (node (node (node (node (lf 1597579) (lf 13690847308) (lf 1597579) (lf 1597579)) (node (lf 3959873587) (lf 6789194529629104635916) (lf 3959873587) (lf 3959873587)) (node (lf 1040463) (lf 6789194543922755797030) (lf 1040463) (lf 1040463)) (lf 3326221)) (node (node (lf 95667109314694) (lf 9150621000632472748108) (lf 95667109314694) (lf 95667109314694)) (node (lf 68723570860085) (lf 7674638246268285353998) (lf 68723570860085) (lf 68723570860085)) (node (lf 9150634525732254580904) (lf 140750105575484) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3424613)) (node (node (lf 516123) (lf 1022431474689376278) (lf 516123) (lf 516123)) (node (lf 15638012103) (lf 1153022669743390742) (lf 15638012103) (lf 15638012103)) (lf 13577312605488510992432) (lf 15301927012)) (node (node (lf 3959791659) (lf 882808887701962812) (lf 3959791659) (lf 3959791659)) (node (lf 14564352197) (lf 738678305993293856) (lf 14564352197) (lf 14564352197)) (lf 141303956283625) (lf 138550143057966))) (node (node (node (lf 204805) (lf 16912449614) (lf 204805) (lf 204805)) (node (lf 34638307581975) (lf 855760901188861964) (lf 34638307581975) (lf 34638307581975)) (node (lf 1892579) (lf 1153022671488221232) (lf 1892579) (lf 1892579)) (lf 3326247)) (node (node (lf 11879456909) (lf 1144034160576036954) (lf 11879456909) (lf 11879456909)) (node (lf 140200551866543) (lf 1153035863346249742) (lf 140200551866543) (lf 140200551866543)) (node (lf 1958115) (lf 1153049061915164752) (lf 1958115) (lf 1958115)) (lf 3457393)) (node (node (lf 55528894308389) (lf 1022420480244023328) (lf 55528894308389) (lf 55528894308389)) (node (lf 1679437) (lf 1044917583902113814) (lf 1679437) (lf 1679437)) (lf 2023651) (lf 1135019265344110668)) (node (node (lf 90673421238059478307651620) (lf 140752723673156) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 135804250415255) (lf 8560081971703559094304) (lf 135804250415255) (lf 135804250415255)) (lf 1007675) (lf 16107044916))) (node (node (node (lf 1006739467) (lf 15301640288) (lf 1006739467) (lf 1006739467)) (node (lf 7010591510958326464662) (lf 7231799294908138962958) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 57731273252903) (lf 972874282710007856) (lf 57731273252903) (lf 57731273252903)) (lf 3359035)) (node (node (lf 5973155865) (lf 1022420478901846028) (lf 5973155865) (lf 5973155865)) (node (lf 11953940561512800755716) (lf 6493974572352735019030) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 8389501005) (lf 3416479)) (node (node (lf 88859811120682653817520134) (lf 1022431475628900388) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436465223) (lf 738675007458410522) (lf 5436465223) (lf 5436465223)) (lf 16712114405) (lf 1035922479140732972)) (node (node (lf 34637904994343) (lf 140752723837016) (lf 34637904994343) (lf 34637904994343)) (node (lf 16711885015) (lf 855771896305139744) (lf 16711885015) (lf 16711885015)) (lf 2089087) (lf 102266795671606))) (node (node (node (lf 9887797121270128132100) (lf 139654083887216) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16644513960) (lf 6936696425724523053070) (lf 16644513960) (lf 16644513960)) (node (lf 62129454227529) (lf 1153035866164822072) (lf 62129454227529) (lf 62129454227529)) (lf 3457357)) (node (node (lf 103364831690892) (lf 846754801915494414) (lf 103364831690892) (lf 103364831690892)) (node (lf 1035945575462789254) (lf 8560027923010472411158) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 7584211023) (lf 1105972)) (node (node (lf 3825541157) (lf 846773493613166640) (lf 3825541157) (lf 3825541157)) (node (lf 101553901350691461164236816) (lf 7674692296060883664922) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 16712130743) (lf 918828888426643500)) (node (node (lf 11215841098488869093392) (lf 8559964867118130970636) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8523620443) (lf 6789194542823244169252) (lf 8523620443) (lf 8523620443)) (lf 141304291852528) (lf 12483035194)))) (node (node (node (node (lf 303109) (lf 125358016593996) (lf 303109) (lf 303109)) (node (lf 102266796662946) (lf 792710506405560332) (lf 102266796662946) (lf 102266796662946)) (node (lf 6510288977) (lf 8560118003799113007142) (lf 6510288977) (lf 6510288977)) (lf 3244321)) (node (node (lf 5435957263) (lf 1144031961552699470) (lf 5435957263) (lf 5435957263)) (node (lf 16980091067) (lf 8560117990604973473806) (lf 16980091067) (lf 16980091067)) (node (lf 893027) (lf 936856480807256132) (lf 893027) (lf 893027)) (lf 3408231)) (node (node (lf 516111) (lf 1022405086678351898) (lf 516111) (lf 516111)) (node (lf 14564335817) (lf 1153024868766679062) (lf 14564335817) (lf 14564335817)) (lf 132506789224625) (lf 16643981317)) (node (node (lf 12550774955) (lf 1022431477239513148) (lf 12550774955) (lf 12550774955)) (node (lf 1777861) (lf 7231871362397781671968) (lf 1777861) (lf 1777861)) (lf 141303956185273) (lf 95663954706478))) (node (node (node (lf 335897) (lf 125358687682646) (lf 335897) (lf 335897)) (node (lf 101717107957911) (lf 8560172032700990390284) (lf 101717107957911) (lf 101717107957911)) (node (lf 57731139018789) (lf 1153024870511509552) (lf 57731139018789) (lf 57731139018789)) (lf 3211569)) (node (node (lf 14027202705) (lf 1080990361923141728) (lf 14027202705) (lf 14027202705)) (node (lf 139650796044462) (lf 5903651740395191353366) (lf 139650796044462) (lf 139650796044462)) (lf 1859787) (lf 3473779)) (node (node (lf 88255274414891845003001860) (lf 1022431475360464928) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 51132458639373) (lf 6493974574551758274586) (lf 51132458639373) (lf 51132458639373)) (lf 2056403) (lf 119855827910746)) (node (node (lf 103915460059301) (lf 1044959921408114758) (lf 103915460059301) (lf 103915460059301)) (node (lf 972895731106496662) (lf 7674674284960909033504) (lf 972895731106496662) (lf 972895731106496662)) (lf 2056379) (lf 981896874993221684))) (node (node (node (lf 1812062219) (lf 16912449632) (lf 1812062219) (lf 1812062219)) (node (lf 1515577) (lf 1153003977508569102) (lf 1515577) (lf 1515577)) (node (lf 9076870068535266394310) (lf 7674692312553558081592) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3522875)) (node (node (lf 14698111115) (lf 1022431474018287628) (lf 14698111115) (lf 14698111115)) (node (lf 13758963909) (lf 7231844335302459260950) (lf 13758963909) (lf 13758963909)) (lf 16980517101) (lf 3359103)) (node (node (lf 100617059360931) (lf 140752723410980) (lf 100617059360931) (lf 100617059360931)) (node (lf 1712209) (lf 6789194537325686030362) (lf 1712209) (lf 1712209)) (lf 2007269) (lf 11543363628)) (node (node (lf 105015240155303) (lf 5534662810227242549260) (lf 105015240155303) (lf 105015240155303)) (node (lf 6107586587) (lf 7674728328156437577760) (lf 6107586587) (lf 6107586587)) (lf 1153061709118619886) (lf 119858981978166))) (node (node (node (lf 112711552835723) (lf 1026932871938031692) (lf 112711552835723) (lf 112711552835723)) (node (lf 94905178115550791936065562) (lf 720654011879129102) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 108807751456828358694338600) (lf 7674701321951836094524) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3260753)) (node (node (lf 270363) (lf 1022431474152505358) (lf 270363) (lf 270363)) (node (lf 5436416071) (lf 7010555464011580047382) (lf 5436416071) (lf 5436416071)) (lf 8523735119) (lf 13690830853)) (node (node (lf 7046897705) (lf 1022435874480783408) (lf 7046897705) (lf 7046897705)) (node (lf 114912656949392) (lf 7969849208440028119066) (lf 114912656949392) (lf 114912656949392)) (lf 16577781975) (lf 981879283209945132)) (node (node (lf 97318524526737) (lf 6125039685380314759180) (lf 97318524526737) (lf 97318524526737)) (node (lf 794711) (lf 6936804524210208047140) (lf 794711) (lf 794711)) (lf 3514795) (lf 136351925076026))))) (node (node (node (node (node (lf 90119) (lf 8855355991966666555450) (lf 90119) (lf 90119)) (node (lf 1080961229026328744) (lf 7674566187574735667212) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 8523571287) (lf 7674692301558441803812) (lf 8523571287) (lf 8523571287)) (lf 3260681)) (node (node (lf 1171471) (lf 1035940071327137868) (lf 1171471) (lf 1171471)) (node (lf 9224227824150620029098) (lf 738668410388643854) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 132506789388489) (lf 1153030368875036732) (lf 132506789388489) (lf 132506789388489)) (lf 3277145)) (node (node (lf 270351) (lf 1022401787874983958) (lf 270351) (lf 270351)) (node (lf 7047028805) (lf 6936804516513626652694) (lf 7047028805) (lf 7047028805)) (lf 17114718439) (lf 14630469637)) (node (node (lf 11879653541) (lf 846777891659677752) (lf 11879653541) (lf 11879653541)) (node (lf 1728595) (lf 140747823874074) (lf 1728595) (lf 1728595)) (lf 13872496543863466164312) (lf 112161863598126))) (node (node (node (lf 319495) (lf 139651667968076) (lf 319495) (lf 319495)) (node (lf 11363716799950966136882) (lf 7305739392490930634764) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 53332555735073) (lf 7674701309857208188966) (lf 53332555735073) (lf 53332555735073)) (lf 3309861)) (node (node (lf 5436088337) (lf 139646433230926) (lf 5436088337) (lf 5436088337)) (node (lf 4228341815) (lf 1153024868229808142) (lf 4228341815) (lf 4228341815)) (node (lf 909355) (lf 7969930297422576746566) (lf 909355) (lf 909355)) (lf 3359083)) (node (node (lf 2617548835) (lf 1022435873004388378) (lf 2617548835) (lf 2617548835)) (node (lf 6107553867) (lf 882787996511272982) (lf 6107553867) (lf 6107553867)) (lf 9445818464107209818288) (lf 17046683655)) (node (node (lf 12550758563) (lf 1044959920737026108) (lf 12550758563) (lf 12550758563)) (node (lf 5973401671) (lf 6936768493214165762080) (lf 5973401671) (lf 5973401671)) (lf 9445854497302812229816) (lf 13690830900))) (node (node (node (lf 1384583) (lf 14630518874) (lf 1384583) (lf 1384583)) (node (lf 135802102669463) (lf 140746884349964) (lf 135802102669463) (lf 135802102669463)) (node (lf 134705812644005) (lf 8560172052492199690288) (lf 134705812644005) (lf 134705812644005)) (lf 3424565)) (node (node (lf 14362534022) (lf 1022401787203895308) (lf 14362534022) (lf 14362534022)) (node (lf 13624729795) (lf 7674539171474529533974) (lf 13624729795) (lf 13624729795)) (lf 9224444023323630321834) (lf 3449251)) (node (node (lf 125355601207458) (lf 1022408385884373028) (lf 125355601207458) (lf 125355601207458)) (node (lf 100344827939109294114897932) (lf 7969714100451206758426) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 8389599349) (lf 126452897726560)) (node (node (lf 6936768500368374268044) (lf 124808529150032) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1777753) (lf 7674692299359418548256) (lf 1777753) (lf 1777753)) (lf 114852565098911132447113276) (lf 6443089972))) (node (node (node (lf 10403045515) (lf 138553766936676) (lf 10403045515) (lf 10403045515)) (node (lf 94300641405253634983526424) (lf 693632414114856974) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 66527500755045) (lf 7674728341350577111096) (lf 66527500755045) (lf 66527500755045)) (lf 3227973)) (node (node (lf 12684894363) (lf 1022399588314824718) (lf 12684894363) (lf 12684894363)) (node (lf 98530627489893313900199942) (lf 8560009908611962896406) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 15906676909) (lf 3539327)) (node (node (lf 8486322024707295297670) (lf 1022425978204897318) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62128917192781) (lf 8560081968405024210970) (lf 62128917192781) (lf 62128917192781)) (lf 8121147447) (lf 131952938975276)) (node (node (lf 8781505959783715651750) (lf 5903633720499123699724) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53332555817037) (lf 936836689597956128) (lf 53332555817037) (lf 53332555817037)) (lf 141304359002361) (lf 1135007169977630774)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080966172667134010) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1466419) (lf 7231862344203410636812) (lf 1466419) (lf 1466419)) (node (lf 1040475) (lf 936838888621211684) (lf 1040475) (lf 1040475)) (lf 3195149)) (node (node (lf 783705509597364358) (lf 9150611993433217990732) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9224227823600260169882) (lf 6789194530728616263694) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9150666052579048063176) (lf 1153035866433257532) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3514795)) (node (node (lf 221207) (lf 1022418280549646358) (lf 221207) (lf 221207)) (node (lf 13490512069) (lf 7969822184643240591382) (lf 13490512069) (lf 13490512069)) (lf 62129722499121) (lf 1106016)) (node (node (lf 15637815465) (lf 124806918537272) (lf 15637815465) (lf 15637815465)) (node (lf 1728707) (lf 6789140497428692369440) (lf 1728707) (lf 1728707)) (lf 141303956299993) (lf 11677728814))) (node (node (node (lf 1368199) (lf 15435874382) (lf 1368199) (lf 1368199)) (node (lf 34638441930791) (lf 1153022669072302092) (lf 34638441930791) (lf 34638441930791)) (node (lf 811075) (lf 7231952435987167510576) (lf 811075) (lf 811075)) (lf 3227943)) (node (node (lf 11879456911) (lf 1144031961552781398) (lf 11879456911) (lf 11879456911)) (node (lf 4228309039) (lf 8560172033800502018062) (lf 4228309039) (lf 4228309039)) (node (lf 2056429) (lf 1153040265822011472) (lf 2056429) (lf 2056429)) (lf 3375473)) (node (node (lf 12013887651) (lf 1022413883174158368) (lf 12013887651) (lf 12013887651)) (node (lf 14698504387) (lf 936831192039817238) (lf 14698504387) (lf 14698504387)) (lf 2007267) (lf 112156629106695)) (node (node (lf 26941055082509) (lf 1022431477776384068) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839052823) (lf 7674638256163890004000) (lf 5839052823) (lf 5839052823)) (lf 1024123) (lf 786484))) (node (node (node (lf 1646761) (lf 136354072559706) (lf 1646761) (lf 1646761)) (node (lf 105015642742935) (lf 6789077437138304417806) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003056068993060733092) (lf 936845485690978352) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3211577)) (node (node (lf 5972893719) (lf 1022413881831981068) (lf 5972893719) (lf 5972893719)) (node (lf 11953832472922519257092) (lf 1153006177068728342) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 7584194605) (lf 3219847)) (node (node (lf 56628540203047) (lf 1022420480512458788) (lf 56628540203047) (lf 56628540203047)) (node (lf 1062963875027697804) (lf 7231862351899992031258) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 8389566517) (lf 1135033558995271782)) (node (node (lf 8707709974640019669132) (lf 140752723771472) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12691900403601495359512) (lf 1153024869437767712) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 1153060609606975676) (lf 126450683084852))) (node (node (node (lf 9887652990688889487364) (lf 139653412798566) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12416630952) (lf 6125039686479826386958) (lf 12416630952) (lf 12416630952)) (node (lf 66527500755017) (lf 7969930289725995352120) (lf 66527500755017) (lf 66527500755017)) (lf 3211591)) (node (node (lf 1548449) (lf 1022408384407977998) (lf 1548449) (lf 1548449)) (node (lf 963880284776317062) (lf 7305649325995941199894) (lf 963880284776317062) (lf 963880284776317062)) (lf 9298240007367613317292) (lf 94567060471852)) (node (node (lf 3825541159) (lf 1044959919260631078) (lf 3825541159) (lf 3825541159)) (node (lf 101553310987325458780586000) (lf 8560117997202043240474) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 17114800375) (lf 918828887218683948)) (node (node (lf 8781505959233624260750) (lf 7231799293808627335180) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1567305453124927564) (lf 1044923081460252704) (lf 1567305453124927564) (lf 1567305453124927564)) (lf 1157564759124410608) (lf 12482887738)))) (node (node (node (node (lf 1597603) (lf 117661435084876) (lf 1597603) (lf 1597603)) (node (lf 12550856883) (lf 7231916387398939181068) (lf 12550856883) (lf 12550856883)) (node (lf 6510321753) (lf 8560081975002093977638) (lf 6510321753) (lf 6510321753)) (lf 3162383)) (node (node (lf 1187857) (lf 9298194953222417596492) (lf 1187857) (lf 1187857)) (node (lf 68723570860077) (lf 1153018271159943182) (lf 68723570860077) (lf 68723570860077)) (node (lf 9150666052579047833768) (lf 1153049060572987452) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3457381)) (node (node (lf 4228046863) (lf 1022435872735952918) (lf 4228046863) (lf 4228046863)) (node (lf 14027399365) (lf 7674692293861860409366) (lf 14027399365) (lf 14027399365)) (lf 13577312605488510795824) (lf 15435874309)) (node (node (lf 3959808043) (lf 1022424880169648188) (lf 3959808043) (lf 3959808043)) (node (lf 1777875) (lf 8560027928508030550048) (lf 1777875) (lf 1777875)) (lf 141303956283577) (lf 139649654702126))) (node (node (node (lf 204817) (lf 17046683726) (lf 204817) (lf 204817)) (node (lf 93696104730989123407855654) (lf 7674728317161321299980) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1859779) (lf 7231970450385677025328) (lf 1859779) (lf 1859779)) (lf 3440941)) (node (node (lf 14026940557) (lf 1035953265466703968) (lf 14026940557) (lf 14026940557)) (node (lf 140200551833775) (lf 1044913185855602702) (lf 140200551833775) (lf 140200551833775)) (node (lf 2056431) (lf 140751984623704) (lf 2056431) (lf 2056431)) (lf 3482023)) (node (node (lf 55528894341157) (lf 1022421579755667488) (lf 55528894341157) (lf 55528894341157)) (node (lf 51132727140421) (lf 1153049058022850582) (lf 51132727140421) (lf 51132727140421)) (lf 2023635) (lf 9060483150)) (node (node (lf 90673421238057828838834188) (lf 1022431477910601798) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 118211661586583) (lf 1153018272367902752) (lf 118211661586583) (lf 118211661586583)) (lf 2072827) (lf 16643981364))) (node (node (node (lf 1812045835) (lf 15435874400) (lf 1812045835) (lf 1812045835)) (node (lf 9076653869361651925142) (lf 7674521152677973508110) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 108203214782563847118798918) (lf 1153040263674527792) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391803)) (node (node (lf 1269787) (lf 1022421578413490188) (lf 1269787) (lf 1269787)) (node (lf 13490495683) (lf 6789122477532624715798) (lf 13490495683) (lf 13490495683)) (lf 8389500973) (lf 3441021)) (node (node (lf 88859811120685952419553286) (lf 1022435873675477028) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535523106831) (lf 8560027925209495666714) (lf 44535523106831) (lf 44535523106831)) (lf 2040053) (lf 100067101294636)) (node (node (lf 26941189316623) (lf 127558583386204) (lf 26941189316623) (lf 26941189316623)) (node (lf 16711885001) (lf 8560145022098342395936) (lf 16711885001) (lf 16711885001)) (lf 14093884496544902529086) (lf 112162400469046))) (node (node (node (lf 9887797121270329483268) (lf 138555109113976) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1531963) (lf 7010483402019495477262) (lf 1531963) (lf 1531963)) (node (lf 62129454227497) (lf 1153040264211398712) (lf 62129454227497) (lf 62129454227497)) (lf 3490125)) (node (node (lf 2214813719) (lf 1022421578547707918) (lf 2214813719) (lf 2214813719)) (node (lf 1035945575395639430) (lf 7674593214670058078230) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7584210991) (lf 6442876935)) (node (node (lf 7046766629) (lf 1022420481317765168) (lf 7046766629) (lf 7046766629)) (node (lf 132505178579145) (lf 8560136011600552755226) (lf 132505178579145) (lf 132505178579145)) (lf 17114783975) (lf 9150503889449974857772)) (node (node (lf 11216124826914795094032) (lf 7674539165976971395084) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 794715) (lf 7231916400593078714404) (lf 794715) (lf 794715)) (lf 141304157634800) (lf 125356808634426)))) (node (node (node (node (lf 565253) (lf 126457528238156) (lf 565253) (lf 565253)) (node (lf 31339638579237) (lf 8560081960708442816524) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510288929) (lf 1153022670817132582) (lf 6510288929) (lf 6510288929)) (lf 3178789)) (node (node (lf 2214731789) (lf 119853210615886) (lf 2214731789) (lf 2214731789)) (node (lf 16980091053) (lf 1153022669206519822) (lf 16980091053) (lf 16980091053)) (node (lf 1007725) (lf 8560226106682844512324) (lf 1007725) (lf 1007725)) (lf 3457383)) (node (node (lf 1318945) (lf 846761398985261082) (lf 1318945) (lf 1318945)) (node (lf 15638077641) (lf 7674701301061115166742) (lf 15638077641) (lf 15638077641)) (lf 141303419117745) (lf 16644104312)) (node (node (lf 11611234443) (lf 972880880249536572) (lf 11611234443) (lf 11611234443)) (node (lf 2007257) (lf 7674593220167616217120) (lf 2007257) (lf 2007257)) (lf 141303956054201) (lf 1035923578652573742))) (node (node (node (lf 598041) (lf 131955757547606) (lf 598041) (lf 598041)) (node (lf 105015777091751) (lf 1153029266142167052) (lf 105015777091751) (lf 105015777091751)) (node (lf 107598678076773038304280644) (lf 1153025970023153712) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3260721)) (node (node (lf 1812127763) (lf 9150621013826612281444) (lf 1812127763) (lf 1812127763)) (node (lf 139650796011694) (lf 6493947550754970746902) (lf 139650796011694) (lf 139650796011694)) (lf 1859755) (lf 3252619)) (node (node (lf 125905692565667) (lf 1022435873407041568) (lf 125905692565667) (lf 125905692565667)) (node (lf 100344827939109294114947140) (lf 6789122479731647971354) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1859795) (lf 1035947770123173978)) (node (node (lf 103915728511141) (lf 140752723689542) (lf 103915728511141) (lf 103915728511141)) (node (lf 1108004270019068054) (lf 828750298540867616) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 2072701) (lf 112156629106740))) (node (node (node (lf 9597722763) (lf 17046683744) (lf 9597722763) (lf 9597722763)) (node (lf 66524279136309) (lf 5903651735997144842254) (lf 66524279136309) (lf 66524279136309)) (node (lf 9076870068535266394278) (lf 846777891189915704) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3350935)) (node (node (lf 14698373275) (lf 1022435872064864268) (lf 14698373275) (lf 14698373275)) (node (lf 15369609413) (lf 7305631311597431685142) (lf 15369609413) (lf 15369609413)) (lf 16175177933) (lf 3383707)) (node (node (lf 127005875364007) (lf 1022413883576811558) (lf 127005875364007) (lf 127005875364007)) (node (lf 53331750412365) (lf 6936768489915630878746) (lf 53331750412365) (lf 53331750412365)) (lf 2023543) (lf 117659287601196)) (node (node (lf 97318524477583) (lf 5903597691702104670220) (lf 97318524477583) (lf 97318524477583)) (node (lf 137453652033738) (lf 882793494069411872) (lf 137453652033738) (lf 137453652033738)) (lf 9445881521099734106302) (lf 12214599734))) (node (node (node (lf 11611021453) (lf 1117004865827618892) (lf 11611021453) (lf 11611021453)) (node (lf 94905178124557991190806554) (lf 8560009904213916385294) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 108807751488355205353373736) (lf 1153025970828460092) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3342673)) (node (node (lf 2214780943) (lf 1022435872199081998) (lf 2214780943) (lf 2214780943)) (node (lf 5973286983) (lf 7231916392896497319958) (lf 5973286983) (lf 5973286983)) (lf 8523735087) (lf 13690830855)) (node (node (lf 11342766245) (lf 124806381666352) (lf 11342766245) (lf 11342766245)) (node (lf 1080978823225868432) (lf 7674728324857902694426) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 16577781943) (lf 9298140892434703007788)) (node (node (lf 132503030849709) (lf 6493974566855176880140) (lf 132503030849709) (lf 132503030849709)) (node (lf 8523620431) (lf 7231952429390097743908) (lf 8523620431) (lf 8523620431)) (lf 3383707) (lf 138550948364346))))) (node (node (node (node (node (lf 548871) (lf 9298077849736501100602) (lf 548871) (lf 548871)) (node (lf 1080961229026328720) (lf 720652912367501324) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 745559) (lf 1153024869706203172) (lf 745559) (lf 745559)) (lf 3293449)) (node (node (lf 5301985295) (lf 1135019264605683788) (lf 5301985295) (lf 5301985295)) (node (lf 9224227824150620029082) (lf 8560027918612425900046) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 132506789388457) (lf 7969930291925018607676) (lf 132506789388457) (lf 132506789388457)) (lf 3195229)) (node (node (lf 516129) (lf 1022405086409916438) (lf 516129) (lf 516129)) (node (lf 5973352521) (lf 7231952421693516349462) (lf 5973352521) (lf 5973352521)) (lf 16040911023) (lf 14630469639)) (node (node (lf 12416524453) (lf 1022420481854636088) (lf 12416524453) (lf 12416524453)) (node (lf 6107619411) (lf 1153049058291286042) (lf 6107619411) (lf 6107619411)) (lf 13872496543863466164280) (lf 11677581358))) (node (node (node (lf 581639) (lf 14362001486) (lf 581639) (lf 581639)) (node (lf 11363716797751741530148) (lf 7674674273965792755724) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 53332287299617) (lf 7674728331454972461094) (lf 53332287299617) (lf 53332287299617)) (lf 3326245)) (node (node (lf 5436219409) (lf 9371927891819419615318) (lf 5436219409) (lf 5436219409)) (node (lf 69823216705591) (lf 855762000700489742) (lf 69823216705591) (lf 69823216705591)) (node (lf 109412288176133264657432618) (lf 936857580318883910) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3457387)) (node (node (lf 11208532131) (lf 124804905271322) (lf 11208532131) (lf 11208532131)) (node (lf 13758980291) (lf 8560172038198548529174) (lf 13758980291) (lf 13758980291)) (lf 974899) (lf 17046757502)) (node (node (lf 12550758539) (lf 140752723607612) (lf 12550758539) (lf 12550758539)) (node (lf 5973401623) (lf 7010555469509138186272) (lf 5973401623) (lf 5973401623)) (lf 9187586568371679461560) (lf 639028))) (node (node (node (lf 1646727) (lf 125358956118106) (lf 1646727) (lf 1646727)) (node (lf 105015642841255) (lf 5682272792713718054926) (lf 105015642841255) (lf 105015642841255)) (node (lf 128108474179749) (lf 1153029268558086192) (lf 128108474179749) (lf 128108474179749)) (lf 3473717)) (node (node (lf 117659959222406) (lf 1022405085738827788) (lf 117659959222406) (lf 117659959222406)) (node (lf 14161600707) (lf 7969687076654419230742) (lf 14161600707) (lf 14161600707)) (lf 7584194661) (lf 3473785)) (node (node (lf 125355869642914) (lf 1022413883442593828) (lf 125355869642914) (lf 125355869642914)) (node (lf 114912724033677) (lf 720660608948895770) (lf 114912724033677) (lf 114912724033677)) (lf 8121131109) (lf 131950455947360)) (node (node (lf 8707709976289488486564) (lf 114357464432720) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 66526963769431) (lf 7969840204539308245024) (lf 66526963769431) (lf 66526963769431)) (lf 141304224653501) (lf 117654187327540))) (node (node (node (lf 11476787339) (lf 139653278580836) (lf 11476787339) (lf 11476787339)) (node (lf 11511308765289750265880) (lf 8559982882616152113166) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 66528037642343) (lf 882806688208945208) (lf 66528037642343) (lf 66528037642343)) (lf 3293509)) (node (node (lf 1269901) (lf 1022401787338113038) (lf 1269901) (lf 1269901)) (node (lf 98531217821732469624815622) (lf 1153009475603660822) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16980484301) (lf 1105925)) (node (node (lf 1384489) (lf 1022431475763118118) (lf 1384489) (lf 1384489)) (node (lf 62127843418129) (lf 1153018271965249562) (lf 62127843418129) (lf 62127843418129)) (lf 8523800631) (lf 136350985551916)) (node (node (lf 8781442908838841073806) (lf 6051207673089068548108) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 68725987057755) (lf 8560226086891635212320) (lf 68725987057755) (lf 68725987057755)) (lf 141304359002353) (lf 1135007169977778230)))) (node (node (node (node (lf 1335431) (lf 1135009369000886330) (lf 1335431) (lf 1335431)) (node (lf 3691421747) (lf 7674584201973245181964) (lf 3691421747) (lf 3691421747)) (node (lf 712783) (lf 8560226089090658467876) (lf 712783) (lf 712783)) (lf 3244301)) (node (node (lf 79174434898054) (lf 9298185946023162839116) (lf 79174434898054) (lf 79174434898054)) (node (lf 1548349) (lf 6936768483318561112078) (lf 1548349) (lf 1548349)) (node (lf 9150666052579048063144) (lf 972880879779774524) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3375461)) (node (node (lf 4228079631) (lf 846759199962005526) (lf 4228079631) (lf 4228079631)) (node (lf 14027399367) (lf 828744800982728726) (lf 14027399367) (lf 14027399367)) (lf 62129454063665) (lf 15301640197)) (node (node (lf 15637881001) (lf 1044959920468590648) (lf 15637881001) (lf 15637881001)) (node (lf 14698602707) (lf 7231862355198526914592) (lf 14698602707) (lf 14698602707)) (lf 141303956299961) (lf 125356003328046))) (node (node (node (lf 1630343) (lf 16107044942) (lf 1630343) (lf 1630343)) (node (lf 34638441930775) (lf 7674692288364302270476) (lf 34638441930775) (lf 34638441930775)) (node (lf 811043) (lf 828759094633889840) (lf 811043) (lf 811043)) (lf 3260711)) (node (node (lf 14026940559) (lf 1026940568519573594) (lf 14026940559) (lf 14026940559)) (node (lf 105015911309487) (lf 8560181040999756775438) (lf 105015911309487) (lf 105015911309487)) (node (lf 1941707) (lf 1044949469739319376) (lf 1941707) (lf 1941707)) (lf 3408241)) (node (node (lf 8338730055520019054755) (lf 1022418281220735008) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14698504331) (lf 8560226081394077073430) (lf 14698504331) (lf 14698504331)) (lf 2007251) (lf 112159246516300)) (node (node (lf 33538393350157) (lf 124807723843652) (lf 33538393350157) (lf 33538393350157)) (node (lf 119311441748119) (lf 7969786161343779700768) (lf 119311441748119) (lf 119311441748119)) (lf 1040507) (lf 15301640244))) (node (node (node (lf 109962438246534) (lf 138553095848026) (lf 109962438246534) (lf 109962438246534)) (node (lf 135802505322647) (lf 6936651389728249266190) (lf 135802505322647) (lf 135802505322647)) (node (lf 9003074083391570215076) (lf 8560226095687728234544) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3227961)) (node (node (lf 3825475609) (lf 1022418279878557708) (lf 3825475609) (lf 3825475609)) (node (lf 97926681079912863791333380) (lf 6051252714582900473878) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 8389501029) (lf 3375485)) (node (node (lf 88858040197222780681601030) (lf 1022424878559035428) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1062962225558880396) (lf 7305649328194964455450) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 7852564533) (lf 11543150636)) (node (node (lf 8707709976289488437388) (lf 124809066020952) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12691900407449987383320) (lf 7674701306558673305632) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 1153060609606910140) (lf 138546787385396))) (node (node (node (lf 9887797105876965343236) (lf 136355548954736) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16644513974) (lf 6493974567954688507918) (lf 16644513974) (lf 16644513974)) (node (lf 66527500754985) (lf 936849883737489464) (lf 66527500754985) (lf 66527500754985)) (lf 3260743)) (node (node (lf 12684894349) (lf 1022413881966198798) (lf 12684894349) (lf 12684894349)) (node (lf 1035937878814244998) (lf 7674584207470803320854) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 7584211047) (lf 425989)) (node (node (lf 7046766631) (lf 140752723427366) (lf 7046766631) (lf 7046766631)) (node (lf 101553901283135817486237712) (lf 1153022670011826202) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 16712130791) (lf 7896125292435443646508)) (node (node (lf 1450033) (lf 7674521151578461880332) (lf 1450033) (lf 1450033)) (node (lf 6510305367) (lf 140748226527264) (lf 6510305367) (lf 6510305367)) (lf 141304291885304) (lf 117660227125306)))) (node (node (node (node (lf 106663500660870) (lf 119860458373196) (lf 106663500660870) (lf 106663500660870)) (node (lf 12282388643) (lf 7305703363693911605260) (lf 12282388643) (lf 12282388643)) (node (lf 6510321745) (lf 1153018272770555942) (lf 6510321745) (lf 6510321745)) (lf 3178785)) (node (node (lf 1140973581) (lf 981902372551442510) (lf 1140973581) (lf 1140973581)) (node (lf 68723570810925) (lf 6936804512115580141582) (lf 68723570810925) (lf 68723570810925)) (node (lf 9150666052578913616040) (lf 7674728344649111994430) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3506533)) (node (node (lf 188431) (lf 124804636835862) (lf 188431) (lf 188431)) (node (lf 14564270277) (lf 846759199492243478) (lf 14564270277) (lf 14564270277)) (lf 141303419314385) (lf 15436144742)) (node (node (lf 11745468587) (lf 891816086956720188) (lf 11745468587) (lf 11745468587)) (node (lf 1728709) (lf 6789149504627947126816) (lf 1728709) (lf 1728709)) (lf 136905641238713) (lf 918829986730311726))) (node (node (node (lf 335889) (lf 119861129461846) (lf 335889) (lf 335889)) (node (lf 93696104730988573316399126) (lf 7969876222341210996748) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1859747) (lf 7674692308155511570480) (lf 1859747) (lf 1859747)) (lf 3457325)) (node (node (lf 11879587985) (lf 1080989262411497568) (lf 11879587985) (lf 11879587985)) (node (lf 105015844192430) (lf 140747018567694) (lf 105015844192430) (lf 105015844192430)) (node (lf 1958091) (lf 140753058463836) (lf 1958091) (lf 1958091)) (lf 3391859)) (node (node (lf 88253503491431971867082756) (lf 1022424878290599968) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535388872717) (lf 6051252716781923729434) (lf 44535388872717) (lf 44535388872717)) (lf 2023603) (lf 981902375571374166)) (node (node (lf 103915728511147) (lf 1022435875957178438) (lf 103915728511147) (lf 103915728511147)) (node (lf 135804116066455) (lf 6936804522011184791584) (lf 135804116066455) (lf 135804116066455)) (lf 2089211) (lf 16912449588))) (node (node (node (lf 2885787659) (lf 16107044960) (lf 2885787659) (lf 2885787659)) (node (lf 9076626847213796245654) (lf 675618015605342222) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 108203214782563847118798886) (lf 140749300269104) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3440955)) (node (node (lf 6107389979) (lf 1022424876948422668) (lf 6107389979) (lf 6107389979)) (node (lf 13758931139) (lf 6936696430122569564182) (lf 13758931139) (lf 13758931139)) (lf 7315497005) (lf 3473789)) (node (node (lf 88859811120685952352403462) (lf 124805576359972) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436465167) (lf 7674593216869081333786) (lf 5436465167) (lf 5436465167)) (lf 16980549861) (lf 102266124582956)) (node (node (lf 34637770711055) (lf 17181728860) (lf 34637770711055) (lf 34637770711055)) (node (lf 136354006221000) (lf 1153025968949411872) (lf 136354006221000) (lf 136354006221000)) (lf 141304358953151) (lf 12214452278))) (node (node (node (lf 11610988683) (lf 139654620758136) (lf 11610988683) (lf 11610988683)) (node (lf 34638710399003) (lf 7231844330904412749838) (lf 34638710399003) (lf 34638710399003)) (node (lf 66527500738633) (lf 1044936275599786040) (lf 66527500738633) (lf 66527500738633)) (lf 3211601)) (node (node (lf 2214813711) (lf 1022424877082640398) (lf 2214813711) (lf 2214813711)) (node (lf 1646665) (lf 6789194535126662774806) (lf 1646665) (lf 1646665)) (lf 7449927759) (lf 9060483124)) (node (node (lf 3825606697) (lf 1022425978875985968) (lf 3825606697) (lf 3825606697)) (node (lf 132505178579089) (lf 1153024869035114522) (lf 132505178579089) (lf 132505178579089)) (lf 17114783959) (lf 9298077842039919706156)) (node (node (lf 11216124826914660876304) (lf 693631314603229196) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 6510272591) (lf 8560081973902582349860) (lf 6510272591) (lf 6510272591)) (lf 3162371) (lf 126456320278586)))) (node (node (node (node (lf 1105927) (lf 131955086458956) (lf 1105927) (lf 1105927)) (node (lf 33538930286629) (lf 1153018271025725452) (lf 33538930286629) (lf 33538930286629)) (node (lf 6510223393) (lf 7674692302657953431590) (lf 6510223393) (lf 6510223393)) (lf 3195173)) (node (node (lf 3288473613) (lf 1135026961187029070) (lf 3288473613) (lf 3288473613)) (node (lf 138551150198956) (lf 7969840194643703595022) (lf 138551150198956) (lf 138551150198956)) (node (lf 893003) (lf 1153035866970128452) (lf 893003) (lf 893003)) (lf 3211625)) (node (node (lf 1297089471455625232) (lf 1022424877887946778) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 15638143177) (lf 7969849206241004863510) (lf 15638143177) (lf 15638143177)) (lf 9445818464107210014928) (lf 16912449541)) (node (node (lf 11745452195) (lf 103360737542204) (lf 11745452195) (lf 11745452195)) (node (lf 2007237) (lf 747685505248051232) (lf 2007237) (lf 2007237)) (lf 136904835801273) (lf 1080959575597514798))) (node (node (node (lf 598057) (lf 136353804124246) (lf 598057) (lf 598057)) (node (lf 105015777091735) (lf 936825694481678348) (lf 105015777091735) (lf 105015777091735)) (node (lf 107598678076773038304280612) (lf 7305793455477668479024) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3309873)) (node (node (lf 1237015) (lf 138001326563388) (lf 1237015) (lf 1237015)) (node (lf 1597507) (lf 6789095455934860443670) (lf 1597507) (lf 1597507)) (lf 2056395) (lf 3375481)) (node (node (lf 125905692598437) (lf 124805307924512) (lf 125905692598437) (lf 125905692598437)) (node (lf 100344237589254090412032012) (lf 7010483408616565243930) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1859763) (lf 1135026961925505114)) (node (node (lf 97318390243469) (lf 972891875365814352) (lf 97318390243469) (lf 97318390243469)) (node (lf 9076770979996205891734) (lf 8560118000500578123808) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 14020088513050675347548) (lf 1026932871938015284))) (node (node (node (lf 10403029131) (lf 126459138850916) (lf 10403029131) (lf 10403029131)) (node (lf 66524279136297) (lf 6493947546356924235790) (lf 66524279136297) (lf 66524279136297)) (node (lf 9076870067985174806694) (lf 1153024871048380472) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3547567)) (node (node (lf 119859250946186) (lf 124803965747212) (lf 119859250946186) (lf 119859250946186)) (node (lf 1026932878649893058) (lf 7674566193072293806102) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 16175177901) (lf 3408255)) (node (node (lf 6715398561535624495238) (lf 1022418281623388198) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 62127843434573) (lf 7010555466210603302938) (lf 62127843434573) (lf 62127843434573)) (lf 8523817079) (lf 119858310889516)) (node (node (lf 105015240155279) (lf 7231763265011608305676) (lf 105015240155279) (lf 105015240155279)) (node (lf 137453652033690) (lf 8560172043696106668064) (lf 137453652033690) (lf 137453652033690)) (lf 1153061709118619838) (lf 138550679928886))) (node (node (node (lf 13758505101) (lf 963882476886474828) (lf 13758505101) (lf 13758505101)) (node (lf 105016045559987) (lf 1153009475066789902) (lf 105016045559987) (lf 105016045559987)) (node (lf 132506789404901) (lf 7674728343549600366652) (lf 132506789404901) (lf 132506789404901)) (lf 3178841)) (node (node (lf 4228128791) (lf 124804099964942) (lf 4228128791) (lf 4228128791)) (node (lf 7047028807) (lf 7674638250666331865110) (lf 7047028807) (lf 7047028807)) (lf 16175194343) (lf 638981)) (node (node (lf 11879653543) (lf 1044959919931719728) (lf 11879653543) (lf 11879653543)) (node (lf 131955422757008) (lf 8560172040397571784730) (lf 131955422757008) (lf 131955422757008)) (lf 16577650871) (lf 8855473077860397006892)) (node (node (lf 132503030833321) (lf 6789122472035066576908) (lf 132503030833321) (lf 132503030833321)) (node (lf 794703) (lf 7674674287159932289060) (lf 794703) (lf 794703)) (lf 3178761) (lf 139650460008506))))) (node (node (node (node (node (lf 548875) (lf 981886979388588090) (lf 548875) (lf 548875)) (node (lf 1080961229026295952) (lf 8560009903114404757516) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 8523571279) (lf 7674728330355460833316) (lf 8523571279) (lf 8523571279)) (lf 3326217)) (node (node (lf 81605370723237347941498886) (lf 8486529206778466173004) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 9224227824150619963546) (lf 6936723447322287325198) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 136904835899593) (lf 936852082760745020) (lf 136904835899593) (lf 136904835899593)) (lf 3277149)) (node (node (lf 1812127759) (lf 1022407285433204758) (lf 1812127759) (lf 1812127759)) (node (lf 7047094345) (lf 7305739397988488773654) (lf 7047094345) (lf 7047094345)) (lf 17114718383) (lf 786437)) (node (node (lf 15637749925) (lf 1022431476971077688) (lf 15637749925) (lf 15637749925)) (node (lf 1761491) (lf 6125057710773940551712) (lf 1761491) (lf 1761491)) (lf 13872496543863466033208) (lf 117659421818926))) (node (node (node (lf 1171591) (lf 14630469710) (lf 1171591) (lf 1171591)) (node (lf 11363716799950764785700) (lf 828739303424589836) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 827491) (lf 882796792604295206) (lf 827491) (lf 827491)) (lf 3162407)) (node (node (lf 9731956877) (lf 1026938369496318038) (lf 9731956877) (lf 9731956877)) (node (lf 4228341807) (lf 1153025967741452302) (lf 4228341807) (lf 4228341807)) (node (lf 1958125) (lf 1153035867104346182) (lf 1958125) (lf 1958125)) (lf 3506539)) (node (node (lf 12013838499) (lf 1022407286104293408) (lf 12013838499) (lf 12013838499)) (node (lf 14698520779) (lf 7674737329858134196246) (lf 14698520779) (lf 14698520779)) (lf 111830139851395718072385586) (lf 112159246368844)) (node (node (lf 1417261) (lf 140754334220348) (lf 1417261) (lf 1417261)) (node (lf 48934106488855) (lf 7231916398394055458848) (lf 48934106488855) (lf 48934106488855)) (lf 9445854497302006923448) (lf 14362001460))) (node (node (node (lf 1384593) (lf 126458467762266) (lf 1384593) (lf 1384593)) (node (lf 105015642841239) (lf 5903633721598635327502) (lf 105015642841239) (lf 105015642841239)) (node (lf 9003074085041039229124) (lf 8560181059691454447664) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3522869)) (node (node (lf 2214797335) (lf 1022407284762116108) (lf 2214797335) (lf 2214797335)) (node (lf 8338874188302428700867) (lf 693636812161368086) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 8389533805) (lf 3539321)) (node (node (lf 125355869667493) (lf 1022418281489170468) (lf 125355869667493) (lf 125355869667493)) (node (lf 1062963875027697860) (lf 8560009910810986151962) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 8121131061) (lf 138547525812320)) (node (node (lf 8707655931444491223180) (lf 1044959922079203408) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 66526963769369) (lf 846764697050382368) (lf 66526963769369) (lf 66526963769369)) (lf 1153060609606975724) (lf 119853210615860))) (node (node (node (lf 13624270987) (lf 131956831289446) (lf 13624270987) (lf 13624270987)) (node (lf 11511308765289616048152) (lf 1153006176531857422) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 62129454243913) (lf 8560172056890246201400) (lf 62129454243913) (lf 62129454243913)) (lf 3342661)) (node (node (lf 1548443) (lf 1022405085873045518) (lf 1548443) (lf 1548443)) (node (lf 98531217821735768226848774) (lf 6789140491931134230550) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 16980484269) (lf 11543085063)) (node (node (lf 2751782949) (lf 1022435873809694758) (lf 2751782949) (lf 2751782949)) (node (lf 62128917192777) (lf 7231952423892539605018) (lf 62128917192777) (lf 62128917192777)) (lf 7986798679) (lf 138550008840236)) (node (node (lf 8781505959783715651726) (lf 6493929530858903093260) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 68725718605901) (lf 1153035864554209312) (lf 68725718605901) (lf 68725718605901)) (lf 141304358969585) (lf 8486529194683838267446)))) (node (node (node (node (lf 1335435) (lf 1080966172667281466) (lf 1335435) (lf 1335435)) (node (lf 3959857203) (lf 1153011673955860492) (lf 3959857203) (lf 3959857203)) (node (lf 1040471) (lf 1044925280483508260) (lf 1040471) (lf 1040471)) (lf 3293453)) (node (node (lf 95667176464518) (lf 8855473095452583051340) (lf 95667176464518) (lf 95667176464518)) (node (lf 33539064504365) (lf 7010555459613533536270) (lf 33539064504365) (lf 33539064504365)) (node (lf 8855486620552901755048) (lf 1153040264479834172) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3391845)) (node (node (lf 221199) (lf 1022425977131155478) (lf 221199) (lf 221199)) (node (lf 14564270279) (lf 8560117995003019984918) (lf 14564270279) (lf 14564270279)) (lf 13577312605488510992464) (lf 15301640199)) (node (node (lf 3154485291) (lf 855787289937690684) (lf 3154485291) (lf 3154485291)) (node (lf 14698569923) (lf 7674584212968361459744) (lf 14698569923) (lf 14698569923)) (lf 136905775456441) (lf 136351119769646))) (node (node (node (lf 204807) (lf 16643981390) (lf 204807) (lf 204807)) (node (lf 31339772698647) (lf 1153024868095590412) (lf 31339772698647) (lf 31339772698647)) (node (lf 1876195) (lf 8560118009296671146032) (lf 1876195) (lf 1876195)) (lf 3309863)) (node (node (lf 10805715085) (lf 1080983764853325914) (lf 10805715085) (lf 10805715085)) (node (lf 140200551866551) (lf 1153030365788028942) (lf 140200551866551) (lf 140200551866551)) (node (lf 1941675) (lf 140751447752784) (lf 1941675) (lf 1941675)) (lf 3441009)) (node (node (lf 1351717) (lf 846764697520144416) (lf 1351717) (lf 1351717)) (node (lf 981896882577490058) (lf 1153035863883120662) (lf 981896882577490058) (lf 981896882577490058)) (lf 2007219) (lf 1035940073541779532)) (node (node (lf 33538124849165) (lf 1044959921273897028) (lf 33538124849165) (lf 33538124849165)) (node (lf 119311441649815) (lf 792721501521838112) (lf 119311441649815) (lf 119311441649815)) (lf 1007707) (lf 15435874356))) (node (node (node (lf 1138699) (lf 139652607492186) (lf 1138699) (lf 1138699)) (node (lf 135801968320663) (lf 7010438366023221690382) (lf 135801968320663) (lf 135801968320663)) (node (lf 1892455) (lf 1153035865627951152) (lf 1892455) (lf 1892455)) (lf 3277113)) (node (node (lf 5972959257) (lf 846753702403866636) (lf 5972959257) (lf 5972959257)) (node (lf 11953940559313576148996) (lf 6125039690877872898070) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 7315693613) (lf 3391869)) (node (node (lf 88859811084653856798556166) (lf 1022425978070679588) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1062963875027648652) (lf 7674584209669826576410) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 16980582645) (lf 918828887084269612)) (node (node (lf 1433647) (lf 1044959922616074328) (lf 1433647) (lf 1433647)) (node (lf 14564384969) (lf 7969849211738563002400) (lf 14564384969) (lf 14564384969)) (lf 1139548161054703804) (lf 1117019159478976564))) (node (node (node (lf 81000834017446539126980612) (lf 138554572243056) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 136351858475176) (lf 6789122473134578204686) (lf 136351858475176) (lf 136351858475176)) (node (lf 66528037642341) (lf 8560226100085774745656) (lf 66528037642341) (lf 66528037642341)) (lf 3293511)) (node (node (lf 1548429) (lf 1022418280012775438) (lf 1548429) (lf 1548429)) (node (lf 8486466154191170060422) (lf 738672808435154966) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 8523751535) (lf 425991)) (node (node (lf 3288670245) (lf 1022418282294476848) (lf 3288670245) (lf 3288670245)) (node (lf 101553901350691461298454544) (lf 7231970438291049119770) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 16712130775) (lf 8043699245025388494892)) (node (node (lf 62125695688749) (lf 675616916093714444) (lf 62125695688749) (lf 62125695688749)) (node (lf 6510305359) (lf 1153049058693939232) (lf 6510305359) (lf 6510305359)) (lf 141304291885296) (lf 119859250413626)))) (node (node (node (node (lf 106501) (lf 13690994764) (lf 106501) (lf 106501)) (node (lf 12550824099) (lf 7674638245168773726220) (lf 12550824099) (lf 12550824099)) (node (lf 6510321697) (lf 7674674288259443916838) (lf 6510321697) (lf 6510321697)) (lf 3211553)) (node (node (lf 2214731791) (lf 117654187327566) (lf 2214731791) (lf 2214731791)) (node (lf 12685107373) (lf 7231952417295469838350) (lf 12685107373) (lf 12685107373)) (node (lf 909421) (lf 140750239793214) (lf 909421) (lf 909421)) (lf 3359079)) (node (node (lf 516119) (lf 1044959918186889238) (lf 516119) (lf 516119)) (node (lf 15638012101) (lf 8560136009401529499670) (lf 15638012101) (lf 15638012101)) (lf 141303419314353) (lf 16107044869)) (node (node (lf 11611234467) (lf 936852083230507068) (lf 11611234467) (lf 11611234467)) (node (lf 16443449541) (lf 6936723457217891975200) (lf 16443449541) (lf 16443449541)) (lf 141303956185305) (lf 918829987938271278))) (node (node (node (lf 598033) (lf 14362083414) (lf 598033) (lf 598033)) (node (lf 105015777091763) (lf 882782498953134092) (lf 105015777091763) (lf 105015777091763)) (node (lf 1876069) (lf 8560136023695180660784) (lf 1876069) (lf 1876069)) (lf 3522861)) (node (node (lf 14027071633) (lf 1135032458745249888) (lf 14027071633) (lf 14027071633)) (node (lf 139650796044470) (lf 1153049057485979662) (lf 139650796044470) (lf 139650796044470)) (lf 1958059) (lf 3424627)) (node (node (lf 88255274378863047984037892) (lf 1022425977802244128) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 51132727140365) (lf 6125039693076896153626) (lf 51132727140365) (lf 51132727140365)) (lf 2056419) (lf 117656804655190)) (node (node (lf 97318390292621) (lf 124807858061382) (lf 97318390292621) (lf 97318390292621)) (node (lf 1108004270019068102) (lf 7231952427191074488352) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 2056411) (lf 17046683700))) (node (node (node (lf 5033271307) (lf 16643981408) (lf 5033271307) (lf 5033271307)) (node (lf 9076653869361651826838) (lf 8559964868217642598414) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 128108608413863) (lf 7231970454783723536440) (lf 128108608413863) (lf 128108608413863)) (lf 3473723)) (node (node (lf 12550627467) (lf 1022425976460066828) (lf 12550627467) (lf 12550627467)) (node (lf 15369543875) (lf 7010483406417541988374) (lf 15369543875) (lf 15369543875)) (lf 16175177957) (lf 3539325)) (node (node (lf 127005338443943) (lf 1044959919126413348) (lf 127005338443943) (lf 127005338443943)) (node (lf 5302181903) (lf 8560036932408750424090) (lf 5302181903) (lf 5302181903)) (lf 2072821) (lf 112161729380396)) (node (node (lf 97318524510351) (lf 140753059471464) (lf 97318524510351) (lf 97318524510351)) (node (lf 6241869851) (lf 7305793446681575456800) (lf 6241869851) (lf 6241869851)) (lf 141304358887615) (lf 117659958689846))) (node (node (node (lf 13758472331) (lf 139654889193596) (lf 13758472331) (lf 13758472331)) (node (lf 94905178124558541550665770) (lf 7674566188674247294990) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66527500738601) (lf 140749837140024) (lf 66527500738601) (lf 66527500738601)) (lf 3244369)) (node (node (lf 4228128795) (lf 1022425976594284558) (lf 4228128795) (lf 4228128795)) (node (lf 4899528773) (lf 6936768487716607623190) (lf 4899528773) (lf 4899528773)) (lf 7449927727) (lf 12483354682)) (node (node (lf 7046832169) (lf 1022431476434206768) (lf 7046832169) (lf 7046832169)) (node (lf 131955422757064) (lf 7674701303260138422298) (lf 131955422757064) (lf 131955422757064)) (lf 17114783927) (lf 94564443078700)) (node (node (lf 97318524526761) (lf 6051252709085342334988) (lf 97318524526761) (lf 97318524526761)) (node (lf 8523620439) (lf 1153018272636338212) (lf 8523620439) (lf 8523620439)) (lf 3416479) (lf 131953878499386)))) (node (node (node (node (lf 122887) (lf 136353133035596) (lf 122887) (lf 122887)) (node (lf 64325524332597) (lf 6936804511016068513804) (lf 64325524332597) (lf 64325524332597)) (node (lf 53332555800657) (lf 8560136018197622521894) (lf 53332555800657) (lf 53332555800657)) (lf 3227941)) (node (node (lf 5435957261) (lf 1144034160575987790) (lf 5435957261) (lf 5435957261)) (node (lf 1564735) (lf 846754801445732366) (lf 1564735) (lf 1564735)) (node (lf 892971) (lf 1044942872669552708) (lf 892971) (lf 892971)) (lf 3309929)) (node (node (lf 1319056) (lf 1022425977399590938) (lf 1319056) (lf 1319056)) (node (lf 1663051) (lf 855766398747000854) (lf 1663051) (lf 1663051)) (lf 9445818464107210014896) (lf 16912449543)) (node (node (lf 12550791339) (lf 124807186972732) (lf 12550791339) (lf 12550791339)) (node (lf 134154915823812) (lf 8560036935707285307424) (lf 134154915823812) (lf 134154915823812)) (lf 9445854497302812360920) (lf 12482723892))) (node (node (node (lf 79791760605869320014184452) (lf 138552827412566) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 135802505339063) (lf 8560226075896518934540) (lf 135802505339063) (lf 135802505339063)) (node (lf 107598382910851810972958756) (lf 7674728336952530599984) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3375413)) (node (node (lf 5838921751) (lf 1022395190134030348) (lf 5838921751) (lf 5838921751)) (node (lf 4765294659) (lf 6936669408524805292054) (lf 4765294659) (lf 4765294659)) (lf 2056363) (lf 3408249)) (node (node (lf 94569275629730) (lf 1044959918857977888) (lf 94569275629730) (lf 94569275629730)) (node (lf 100344827885064449117683724) (lf 7231844337501482516506) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 1728691) (lf 125351037239303)) (node (node (lf 103915728511117) (lf 1022435876628267088) (lf 103915728511117) (lf 103915728511117)) (node (lf 1108004270018969750) (lf 1153022670414479392) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 14020088513050675347516) (lf 1135019264605519924))) (node (node (node (lf 11476770955) (lf 131956697071716) (lf 11476770955) (lf 11476770955)) (node (lf 66524279136281) (lf 7010456380421731205134) (lf 66524279136281) (lf 66524279136281)) (node (lf 1908841) (lf 7674701319752812838968) (lf 1908841) (lf 1908841)) (lf 3178821)) (node (node (lf 1319067) (lf 1044959917515800588) (lf 1319067) (lf 1319067)) (node (lf 1630279) (lf 7969714098252183502870) (lf 1630279) (lf 1630279)) (lf 16980484325) (lf 3441023)) (node (node (lf 8486285992611741450374) (lf 846767996055027750) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 62128917192783) (lf 7231916395095520575514) (lf 62128917192783) (lf 62128917192783)) (lf 8121147495) (lf 11543511084)) (node (node (lf 105015105872015) (lf 7674485122781442850828) (lf 105015105872015) (lf 105015105872015)) (node (lf 137453651968154) (lf 7674737335355692335136) (lf 137453651968154) (lf 137453651968154)) (lf 1153061709118554302) (lf 139650191573046))) (node (node (node (lf 13758734477) (lf 981896875395989580) (lf 13758734477) (lf 13758734477)) (node (lf 105016045559963) (lf 6789140487533087719438) (lf 105016045559963) (lf 105016045559963)) (node (lf 136904835916005) (lf 1153029269363392572) (lf 136904835916005) (lf 136904835916005)) (lf 3211609)) (node (node (lf 270359) (lf 1044959917650018318) (lf 270359) (lf 270359)) (node (lf 5436416069) (lf 8560081966206000955414) (lf 5436416069) (lf 5436416069)) (lf 17114734831) (lf 1105998)) (node (node (lf 12416524455) (lf 140752723509296) (lf 12416524455) (lf 12416524455)) (node (lf 131955422724240) (lf 8560226083593100328986) (lf 131955422724240) (lf 131955422724240)) (lf 2039929) (lf 11677368366)) (node (node (lf 132503030833297) (lf 7231844329804901122060) (lf 132503030833297) (lf 132503030833297)) (node (lf 1040481) (lf 828752497564123172) (lf 1040481) (lf 1040481)) (lf 3211529) (lf 918836583800078394))))))
set_option maxRecDepth 524288 in
private def p19404 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b0c348465b8cb6199a344c65b0d4119ee32d867a8d0b1a2434f463d8d1218f2317c6890c5d188e34486228cc31b2c34246278d961982005c6c90015181e36486268a4f1ae4293403f8c0e00fa302c605007d17fe2ff803e8bfb17f401f42778b6209da13dc5b104f509e62d882788b7b16ac2de45c38b56170a2e0c5ab0b8110f6213843c887f109c21f4441884e11026b9c02d1b21333e0138cce9a7b009c69e4d3b886235ca68dc4e91a3532fe2dc8cbe9a4f16d46934d298a0e34a2692c5b51a4933ce0148cf2877f16cc1df4cf9805a33e266ac0af19a933660c68cd882bb00ac0ae415f8056057a0b0c02b02c1058e015816285df00b417742f3805a0bca176c02d05d90bae01682ea85e300b417845dd8b6a17722edc5b50bb5177e2da85de8bb316d42ec45e18b6a1782246c5b509190f7e2db83de87bb16dc1ee428b8b720a2a1edc5b707b50f862db83e08d4716dc35145cb8b66172a096c43502590b1e21982c68123009c048445d88621172061c0290185031601480c4811f009c047408b804e022a046c0270119030601480c0889310bc224444b885e112a22dc43108b511662188458850716e414142858b720a12143c5b9050d0a262dc8288999316ac664444d885e11322e7c5b30b9d17362d985cc8b9316cc2e445c78b66171a698c0271b2534462db8d30941f16dc69d486f805634422fac1ad0352283a005c5f50015019e03384c28f2321bc3c881ef0ecd0b161778433058a15026cac4bb097201a46864d93815a333a66bc195015a02cc0f28cd7038d364616182ec999f019c04645a9899e04cc0d844478aa2333c22345a78b4e14a42d44d8f84d616826c6c55307121502134c2690099362e021800d028515a65a28ae1020e29e227bc42909ee15a40a584549b13109c346863f087a088422f82590b41361e2a484cd0b7f16ac2df4d858c8a18d63598634998b064c6624d75855e35d26c1c2190a8136062d88193054209da6bfc2210d271a4c35986449afb1a4436186328d6f1b0c1c186b6914b0c144524d7b8266252a6bcc16712d52296452803e83af075c0ee828a9aef00fc45280729aeb13fc2ed4d7389fa116a6b8c3d1076d35be35986928c031aec300803e9aa70dbc671cd53007d22ae055804c8eab07640af46b58da21ad4293429385261d54148874c85270a4c14a879e8c17182c67181f4914b35842ff46818d021aec30cc619023922661f383e50e59100e20183ed07de0fc444c44038806228c20088aa912b22941fa889e87ef0fdc1fd88949adb210c201c403106d33d667a860a8c931b0c3244d6b8a9a35a636186b78d6e149a6b3c2210c831b443204d658d761a02309c6c90c25358e33a8d618d96182a6afc22f19f5357605b804c80f701ec0e44d5b807e04dc30e85fe9ab30f34301c03f0c061a0a6a9cd530c01355e18280cf084a0f341b88d558d02354e35d86769aa307fc026461f8d76187a6a7c0ad009932ee2d98cba9a9b066c0cb80149a970b14160839e9a9302dc08f4cbf852e32fa68ac5b50a0e345267fc5b319fd339e05a811e8d470e241ed44a5894a143c67386a29a8f06246a2c0b90099196632e86588d371acc34d4d018b620a946804d438b62084415182769a830df43664d3f8096082269ec0ab011934ee25c853b07c134e617084529a6f0b5400a4d35831209c2699c317009934c6193838907c134be2dc81a5051232e410b8d0e9a5b13642f84cb78c0600fa0d2c5b90982068c0d28cb68c9b1aec3264d2b830e124a694c5b90562177a352c6a50949349e27f85d89a4b15d42ec46cf8b72036c1ef83dd098214fc14545f78bee1b3a691c19f098534862dc819f0562141c2f085350515347e16d83469a3b16e40cf82b10a0e0a0c29a85e09a3313a468c4d1b83320a5c68cc07f03910efe2ab85ca840b0e2c00a4203840a011c10143b9877e14cc1dc4d178bca176a68ac2b10bb5344e15985da9a2310c421a815e8bf717ec35184a49a1f0cb41958014864b0ca419280149a1b10cc21a80148ce31acc3384d0b8d9e1b443564d09997a1aaa673c6db0d55174e2748ce68b5b16b42e94d07885e155426f844899fb01fc0e346d999fa1b62682c0b1040d340e03f81ca9a03084413b4cff8aae171a67ec6db0d9933ee132803f0c9e180e354860299f30b041764cf782f604940a14cf58d96185a679c0c10afa030a678c30d06f533be29a853f076d33b66768ba102f22ec2676c17502ee2ef2675c02d19d533a66748bdd05fe2f925ebcbd705f20bdc5ec4bd797be0bfc5eb4be199da2f8417b8bdc99db0bf41818bd699d70b0c1754ce9860e0c0c5ec4ce78b7206642614ce5805605fc0264ce38d9618e2670c30d06fd337e0168311009933765f7850d17cd336e21885b50ae6150266cc31b0b321454249461d8d96187266bc17b005604940b04cd5816202cc5d546698d9219a2353c31b0099194624c849f0a4e09dc35b86c30ca917e633984a50bf21a9a1bec6db0ca10dde1bb804906f9330e213854d099e330a669c42f088d33462be8540999f0c542cf4ccd81aa09ea665c42f05b61132664c54b09a60a542df4cc78dba194e3688652998b083c13b4cc382661102660c317092532fe0cc8286997b1b6c36c4cbb8aae173a65cc3e10a7e0a2265bc3e1071e0052246c5770bc1122e245804b0919) (ReplayFast.packedGroup 6 0x22e053808a9d57193c1334ea9885e10d47024ea782e605b44a149ab860e0c0c4d54ea58136028c46c408b80b6022a72bce570a2125f6752897d02d225aa752c17702da256a751c04704e13a8602582709d3f270c286897a8bfb13142fe486988c221a274ec18d04e122e621784351d0922d645a88b308de22e245ac46308ca22d231fc37d0c7d3a6e21c89349d330094010890e9d2f02846664e95925a10844c54e938a6214ec218843305da0ef2748c423138d3a3e298853d086210d40b0815f0566094a4e6ce8f084a108c4e64e8f938610844df4e8d885e10d40c381429d1700fc32d82d09d1310bc21880450086123a3a2c42f08621d0c3a084610e893a1e0598378912f103c20888969d0b06140a14e838a9a10e41104e8180ba343273fc31b0a3239f605c837e9cf715542e74e7981b2005273bc4ef0aba16b2301c603079139d625384af03cd39ce09482189ce30e4c2a04e6f99ee39ac736c4e319a50ed61da80c49c2f0ebc06243b587660ed42a0470f99e6385c06046ef8dde1b9c099870e9cd7049409f4e698aae344a141c14319ee061c22d41a3842e068c1414e6788ba36cc22c4e65889a061c669479586c60d7c3ca4e6389d2072a21dc54508753986157848c9cbf15942d646c388521b0a639c25b18e538be0b98e2e9cbb178c6894e5b8daa1a7c28746198c021862371c5710dc5379e27181c88b0711bc2c146e38b72379a32cc6590dc616b2665c559199518e604e81f100d6358431c4e598b5a128c13b4e578d221aba34ac2130505149e35085268ce719cc34a4e55830e051a729c19104ed3946092815c8bfb13bc2ae846f0bfa16b2727c32706560b72721ce430dc1393634586ac9bfb37f436f4e4b88de10f4724ce470b0910ee237843a9c8f1a2c35f4e45997a16b2243c4e1068e0d3466980b30912121c0264e438d3e1442720c54b052216fa684c0db1a2117f6684850e869f38342fe4349869e12b41a44e3f842a09aa71ec21703460a2271dc6230cc938e6228814e9c6f138c2244e35800601b2719c23108a20542706c6071c1a0532340c681079138c628185e09c5f008c00c81231ab6053c303861b0bfa11c409b4e2d8596196c3084e2b809609aa714c0b90701389e059837e9c4b0c9c3514d5b8032119c2308d5a9c47011c1bf4e2181720dfc2bdc04b040d056e2bd850502b6116a12bc171003200840648cb684a3095c29a82509c3f0f542a9856d0a810e461c883970a8138060538e009c3b049c0a14e1b875e030a70cc2430472150270bc2490a813856311860e9c27181c30d4e11845e048c0a84e0f90b6208c1f488769c1b073c0454e0b806e00f40d681f09c13016c053808c9c0f14f42988254998f16b466382769c0b060c0a14e0385261ed43b3828f0ff5380602d80809bff0e341dd4dfd8d2216126fdc4970b5937e6051809914d90db60b3836c88f71814342847a8db70c2c36d4135824604d26fbc1bd028133462dc821319a137b61098dec9beb02a40474a73820e29ca6f9c643044537c610982af1bd237aa6f7c213055e0a126f6c2ad0517067c145480b83320a5c141480390160d6c4014deb8aee0abc2ed4de9896e0a2a6f3c2130a813796099854d0879378e14886a88d6315dc28386b09bc308540af4ddf8a0e0ac42f04ddd8ad617726edc05b00292c7607980f71639376626081c89baf012408f4dd585aa0e7a6e9c5750bc1369e14b8da6838307042614dd18536173a6e7c19905050db6671836c9b9b1b742fb85bc9b9713342a485bc9b9315cc28185d89b8f13a403f834a9b8b117c6e1c3c30b0537061c4839e8db31b642df4dbf824e04fa6dec0ad03cd36ee16082ea9aaf36746ab8db9863a0f526dbc5030ae6117422c8181092936d61c3839e8113068404481e69b6706040ae4db18596196c01f4daf8a8a10ea35ec6790d79111e24384469b37137c6cd4dad80c6022a6d5c18d091d36a62a284630b09369e0cc82889b4b0624135419d83ce07a40ce81609b4718f43024da1833e0a0a6cfc0630121355e2708d5683e7181431e81f29b3b0e2416d839e9b3715546694d1f89c2347a6ccc0631a79365e031808c9b27141c6c8c56b0bb136362838d248bbf141c2ef4d8987d235de26885bc9aeb13842ac8d5785b6334a69cc4df19fd345e056808e9a2713942e34d0382ea33ea66bc18b091d3336302863d03e933161c683da9973062c24947558156023a36dc2c105dd1b462a68d888d97005c6bb465183f2335a24dc49b0ca1111e21784468d93028c6ab46c38ace34e2360c5b919711aee2d88ccc8d7316dc6c646b38b6a35d2358c5b51a25075e2dc81d68d5316c466246a580561d5234bc4e91a051a3e2da8d168877109c21d44538852114a09bc019026d04e600c8138826b006409a42cd80360b32165c01b05950b3e00d82ce80df005c0374071802e01c2035c01700d501b600b806c80e7005c0394087803e021a0a7c023029d05460118150829b008c0a6415580460552168c01b05a1054e011815285cb009417242e3804a0b8a173c02505cd115621484548d171b4434746798db61a5a316c6a90c59188635486208c771aa431d466d8d5219e2331c6a90cd9197635d86628c571aec31546478cba191a31bc65d0c6d19ce34586728d431acc352469f8d661ac2348c6c30d81190e36186428ccf)) (q (ReplayFast.packedGroup 6 0x318235ac5ab0d6a35a436e86d31bf535f6218848b13ad331e6be85a88d2704cc6f28693044d18fe1078191026609e431f82268d67179435942a9855213ec0c98cc69f0f132c2648770880f101c414468d86fa1a327c2c47d0a3d3e0e25b81c89f0313740e3432b8a7e3de419583e09bf737ec2de4f1f871e3c7c1ed4f7f882220a2196c0d9065a0f827bec4dd039122ce23788b2854f0a9c6f14f7b824e15027bcc21500293dde66284b51a4915562aa84489ee712d47b94f7589b217942e34f73871a0f827b8cba515f203ec5474f6f8a6a1782696c5cb1a5a173a722ce450d99396632a86df1cb13db61ba8ce49147228c208840b1135228e458840911453dae5518103179508060be82009a4716d42838d229ed30c9c662457b809215ea0d2c0db03492f465528b1f01f62f42733c1fb032a3462355c6ab1ccd397e0cc8e5e88b3140c22c45f98bf20cea7b3c4df08993d962ba83b69ec716045e44f618d0a11e2166c43905993d7e18386009ebb14bc29a85a49eb70c843504f598982071a6b1cd6306d5398606d8f2c9bd3084c1578de91cc1157e157855e8cf319e42884f5789e214427aac0131b053d4e1ae833a9e9f13c47a74f51944a0ccc5104525899604cc2378da1087a14946bf4f4f86ba143a72bc43b1c9b3934287468b898a11bc72b868a9e9b140c2b9845a9e9729ec08a8ae29e9312b426081ca9e8f38c4245448d8a0e0acc24641498292116a7a2c103151d3d0e26484c511193d066368335144d3cfe2bc8d3a9e7b02c40404f3b9672042c5684f3994e2045456a4f3794f204545704f3581fe040c5264f339e662b4c08a8a6e9e6703fc0818a4a9e632cec0858ad29e5f040c524445582961152725ce4b17410a1e158819f050d3cb61ee83df0a7e13041444e4b81f22d62145c2b1051536862628e4a962b13cc288456d8ada116a54fca9f178e03ec58a42ad855a3682634c45f025e1122355c02d05d2005233cc6790d552c2e58583ab18d11af605c820883c7078c69e81ea8d2b03041e0455f8d2a12dc24644558abe13b423284550d7a161209fc44d1cca04fa2fdc5fb0d553cae25185ac8a9313342a4843c9e530e3c793ce7907be3c7e1968014871f0e3c19583da9cc70c9c03f84e90699390e262846f1ade1a7c21d83330a1d35062df8d411a8537f62378dfd1ced381627784c51cee11bc7214deb9bd612dc72f46d78a0206540fd84dd03c633dc0e2468b8a9a11bc761463789d2398c70281c889ef1314230868b09ed063e14a818f03de33242d486370dad1b6636c85ac9bc739046a08de289ef118427b4e53841e0a3c7294ec384b6158c2c24d5b88d2356a243c551090d387e2188e1e9b9b131c6e64ebb85ee3b0a70ac1671c293ace0b68eba8cb3010c7594001804a0002162c02d058915962b286589e270c24789415382da054a763c09b1d8d38ce0b68e329aaf15646ab43cd86120f326aec0291ab938e60b68e389b53157c6d44ee381623c7a758c18d1dc5111618b8444826b059c09a443b898a10ea361c4a91d6113d627a86c29bef060c6fb4df9814a37e26cec5591b391a960be86a48d1f13fc34746b38aee1aca728c17b1ca138c62b98e309e4b139465d4f23861a35ca67cc30b19f1196615286591a013c2623f847d0be1397e15786949b9b373472f449f8ad63c2224bc497093e331a790c18900993c7e0c181bd0411112e2ac844a9e3b13942e74f1b872a0e742a04f198042032c3004f1782da10e409181369e2b02b46cb4f1382f2034430043cd81a216041e64f11803619743008005800a0b2a787c0ab1b5933d667a811c9b6f36dc24546a783161a9a786c0b707013c2e056837889b7136c2614f098bce349a783c0d71a190cee190833a9a17342c2894f05861a0bb2781c4d919fd07a602483d483c307a425b81e09e03153c3d94e7b89be39ea220c6d51ade11026d0c2131b413bfe2638e409dfb129c2f04efb847a030277ccd611db13bde26b84489deb10e43d64ef3866e3bbe0288eee99971384665415383aa054a778c047023d3bbe04a806c9ddb048c0a64eeb80360bfc65b4ee9861e0132773c50906ed054e22881529c5b0cd47168edc9dcb0dd416e41cd815a02320e1c1c3095e0732771c59d04dd19ae172866b059d3b8609f8e6d02853b7e18882ea9dbb027c19a806c9db70cdc76cc05300d93b5e0c6804c9dab2a34769c0a9023d3b46057811e9d9f120426b851e847f3b1c11f424d848e09342a0423f8c2e047211bc23f046e1502766c18719bd3b1e6b086271d8d17762bb85dc9d970e241ee4ec986320f52763c3390596001c0364ec5867201b2761c025057e36c245bc18d0921018644088ad07ce22da02fc05f00c2130a222c44505b939ae0bd8e6a9d830e1c1e04ebf86320e0275ec2f7057e0b8c165866b8c4e19aa70ac0711c2a04d2221c44319ed3aee01182fd08a2181431781509baf375c1ea466382ce048c09c40018cc632dc00082e29d730dfc1bc84db069936ee1858dba8d4f02e4353469980360c0465b468b887a1a2c34c485390a211844294eb780c63432758c4bb1d613ad6014802b1c0d357e0668d5e9d67009c02081eb040d23e604b88f89d63072c75481c89d5f143449c4dd189ce14ac6e84ea788ca21724d7c461112126ae4d589af05fe271a6bccea71af2255a756c24102c1) (ReplayFast.packedGroup 6 0x1286425846f1089111e2a884ff0ad6111a24dc1011569121618782ee846b3b2c35180e7046912062728f2501de0d32223c4d709023b3c223851d1a8e168203dc4dd00f502d605a82088907018c06e447586363b5a1ecc4d90bd20a821c1c55908910ca61c383d107750aee2b585e08543153c2e3427b816208220a5c27b10ee052c3fe8563053239ec4328545197617dc23b84d90ed221c42aa8da0834b0694194427b8afe08a413685f704f616ec2bf85ed1c1e31da13dc27b0ed2150c2fb87b7041a0a5466486d30c86088409781331996219213dc14b0ffa066414b8697025e150c3928563045217dc112886504f63684438427b852e066468c86970306399c70e81b2844b13a40cc82970d2e01fc16d813b064a0d320d9c2bb101506c634f86568297088c0d8814b0f260a8411185430422158c26a87b704f6378c32a84cd093613443488865070613bc411414b8362088c10885630afe21dc3c9855708ee0a840d98d2d0bee1edc14686a90b06052c32a886b0c8611f4683812f07b106c611181b10a86135423a822503f6137411181b10e4a16ec280857f0452134c43285ed0a46147c25084850906194402644d384461edc0d884d50bee150c1088df31b0d11d63b484d3032235020d8c2250a12073c11182110ac615fc43b855708ee216c69687690bee1edc14681910a8e11d40d8886510820f142c386c50d7e1a6c3208221025e341c22f847d10d613d44194225844608440d985430bee13543db88711be63bfa0d9c2230bee14bc31987690f6e21dc4328191051e06cc2a38191051e08442b1858508be341c09782250caa350a319c2230bee158c2a286351b421da42aac1330f6d14be111847710ed135614887b688d710bc6be42cd86060b3221dc4c71e850f1e2678de4869f049c74243298532036c144852f06521b0213bc023069d06c6111827710ee088c2bf8229036233fc1df8d3909b217dc13683c7087621921e3cc77067203bc51541b18aae073c11185630afe1b7c696828d0bee19140c886cd036216140d9c6bf0ca6350a0d8c4d50322088c26c85f70afe155c696828d0a1211dc2b1821108be1adc39187210f6e21942aa812f1cd608941108f3f0c66191c43581b103661b1c235846d013a07cc1e385868d9b064411185f70a12073c2b182110d6e11d6391872108ea1eda35bc22310b5191611184770ed110ee11185f70ac618d42378e49087518d611188708b5b133c6f281331afd09de31a85ad1cd209da31ac6b704461b3441144778536139c65d4475899e04cc11086450c8e35bc31a86c71bca16a40d9858708ee11d404e83c703e51b36111887704461b7c37086cd0f6e0a8c2c146cd9e1235d235bc5ad04461adc43b86df0446158c10885f70dc21b7436687b7070e1b5a366c2230bee1edc43286cd0ed11b8614d8e668dbf15fc2f846dd844621aa36bcccb09de04bc6b386be8d9b133c2318de51c8e36a235bc877051a3c920a5c211029609ea2fcc4a71a4917de12d87b68b5b088c41144598ae611622c1c22310ca1adc3b444fb853e1a3a100c1d9040113e66b98cc4892f0c842fc433b86b60cea194c4ad0b9d0ade278835f0a1d0a963d8877f03de1d3213dc2111b0109de111887684bf064c13b425d8aae34b211ac4ad1975088e1528563044616b427c83ff1051088e12e82350dba194c3708d6f0dbe088c15285630422155c2d88cbb09be136412f85830ec6394c3d8425f8ec2394c3d6425d846a139c1118cba846b09cc366849705261b3411a849705220fc43d542358d9a09ec24b82910422158c15286df0c9208d436e85f70dc2088c2e8827304521eb43d48427099a372c1c484fb0efe0adc3d8825f04b90ade15b86d684f7125c14885430dbe1a4415285630422138c3788cbd04f61e8c66582db00fe13bc09d834d0652081265ec563092e0a442a186df0d2232f46e286dd0bee1ea46ce87a31b121eaa65ec55909c6112466986f10f5204ec16b8f2698c30b0416e476f8ab239b2366c2a504e615fc2e885ed04520adc2bf822904da31843da469986be144a112c643044917f61f283e90edd13be2ac8d7505b6117c6e1839e84bf39dc36f86910bfa107c2bc42358046008411a425d8a86373473b86df0d221b846b784ef0ac638146fe85fd087615e472180a504be097434c868707d512662688f5a87b3151c110427b87ce35dc24c83d90d9a32f41be827a89f713ec18f83da8b071a442c14de7896a0d3227dc5b109f6064c35046b78a8a084412d81331ca60a3c7c486548b07109c2a286b70b0521e62a38ec28f8716c40c884cb0d41160e21d857905920f0c1cf45798a8a160a27ec35f06c621e2111c28d09fa125c3da828d054a08442b18e590c86096c2a38222892f158c2a1849689fb15e42a384fc8af30a3415282110ac6396432184fd04b6088a27ec4fd05361d322b2c3f1104d13f614681910aca13e41ff87c2894734e42e384d910bd125e10882a5092e16fc25184fc8a0b15e4282845a84f73cac13d4d0180ee0ca41a546d98332379a35acf731a4913f624b86d889471b34251837d1a01128627e8f8489331ad424c84a11c8a16f27c5c4b503c9395e2378e568293140c2b981489f13190c1104df39be61b4a0a5c14b0caa19241194f8589ae3e126fdc31b06f137362778dcc9ad310244144c6184b6))) (q (q (ReplayFast.packedGroup 6 0x24fc49c8307124e05cc00c880d196e1a0c411892d079a107c49e4823927e249c4948019101a048c0c4804d061624dc759822904d520361cc893b01a224b40c4804d061626ec16c8431127a0cdc40d4807925a24fc298852b078616042d288068e7722e4496893f0e7614c421784350a560e646e2893b0b4a16044038df70e4603c2403c4b109521b7c290886c8e7722e421784350e761f060d381448e7724b41cc80708e6b02743654071885e10cc18982dd06622474462893d1276371448c805300e218346b284130799054e02881531281161e2178435034e161c67e40d5862e12e421784a90866035233ac431004e00ac47b88ff11fa23ac228873a82a73b4c48040d585ba03a41a540518ef201440a980d48c27131472b41538ef2020c0a983148797271c1a989b883cf0fec45141538ef224740418d7b0ef20e642188cf9075612e429d83db0a620ef404188670e6e0fbc39a40d5886233e449b8353127210bc219831305ba0cc448e88c51dde18346b2891d118a025400b8313085e10d41cc893b05f6035448283a71e32032c0b283cb028615fc49385f702e624fa06ac62b118a025400b8083085e10d4014877f0d8603040a280d50452249c49f808703ce24ac494816f03a63bb2028c779086201440a98cf9126d184625c84a90695054e3bc89350106054c487802910cd054e08380df123d01660168d9480a3020c3bc805900a2352418a4087885e10c43084051885e10c421989390626247416e88c50662005c028809500da18343048613010e073c0a988231252074c49586118a32335a0a9c93f01aa0e6449d40d585fa18ac00f8f13125a22e449381731e3224140608efb0452090449981531251016602c893d0ef2020c1ac831480b3020c1ac82f90ef2016406a831581d212e421784a908660d2c16e804510cd035648c80e501320d6425c842f095210cc1a588c505ba014419b806d062a184449d867b083e0daa02cc41501060164219842f06620b7402280d50efe219c49840d58a7612e406983e1097614f4254852b051a0a242e78675101a035444e467587ce201c14887c080b314ec25c80d307c20be425d853d00b20a3414487eb01aa209a02cc09900b20dac33a8d6100da25344988ed111a1253607780eb118924d62188cf88ed3275c3b489ca923b10bc219831314550fde1fb8d6c87570eac1d183a5121d0eae4da83ab122523d60148e8091ab165c24548b5861e25fa456c7750bfa1dc2316c62d10ad1cee39d874307ca1d2a3e3c51b1c5118b6217843111690536064822f029a0994316864e8ef326b447a891d07ae12e429d83db085e12a421a852b0f8e37442e7814501d6253449a84170ef11f1e25c84a91b960d3446a89ad11ea24741eb853b07b610bc21a8dcd028a25343bc8417126a03ac4c981af0bfa1dea3bcc8ad0f8e04cc3bc4dcd91ea24746e586c301d603e449a4dcb935a23d448e83d7097214ec1ed80e9126a105c42148f59b8a23d406f8103126937160138eb6893b10c4219849c9b8705f40ed886e9b5306ac035c053013a01aa6cec1dd1b5936160e78d9e9b0310c42198f049aff07743aa4d7d804605b42ff4d7b81be00a46ca414d82d608bc0a64d77908a04cc3ae41e7896212ec6a181e7104523b604b80a111d9359e231846110d9351e6a380f301ea238a2d1c531085e10c429585a30b41353e218843502fa05826a3c905020e239a6a1c431086a06040b049bb937624da4e7c2fd05f6273a4ddc92908a224fa4b6c96d13ad26a64d48439129d25b64b684511375350619c86ca8d7b062435e49b18b3609b243ac9d7136210e44ac414b829621d243bc4bb0a7a21da346c3c70d1a394a696c31d031617da683c92b035224c20c6c42f086206346834d1591a2264c19a89989a0f0c5c2484cfd918a24ac0d589269207240c47280fb123132f618e85f69967079415c4cab8092011c2fb4973929625cc0d588d0994f25ec4aa81ab11b923364b789470356233263bc17102ea251255ac175014207d2515c34505b925fe2188433075e0bba4b0c9430872258244fc2951af52256217843306263b9413448779e0e0a22438c5310a7a10c421a82530d4a381a435ce9b124d219e07480df1b29219600c81710c310d0e25c84a906851e4e21a84330f2521064ac897f03562382411c18110dd1f7e21784310f6f0124023848e89ab14ec295839e826b098c26a81348f2739e4507477f81ce03bc6ca47698a1a25fa391c42f086a06ec0c181408dc33a7c4e946df927e3abc49541e78496079a2d4c20f0a9a064409985a91b0a088236ec955087226b22d1c5a3063a335a36bc31d091d1b3618c837e8d8f0c646a746c58f1207bc3ae46bf97da1074657442597da32cc2128cae8d6f0e1c2ab8cd08d53108c2108caa8d372ac41ab8ca68d2b15d41c68651805200b41e046478a6a1a52322c57d042a1502320c82d07fa215231ac5710d7118ce11781508c4300b4774449d861a0bba1a1c07706990cf61a1849d067917de218842f0921116e26385be8587117422d82c31dbd17a626f85f28b7711dc2f9426f831a09ba2c3c1870281161658c80fb1545160e68a82028aab100c44a414b82961f7a269c45d09a6116a297c46f08c6219a27ac5090be513be2748cfc89bb0ff444f44d58c42193a269c311030e1252266c3191cf9) (ReplayFast.packedGroup 6 0x114400e842f08621c8c463843910b9054e0ee8d16806b00d40a98207804e016c6864035886a0c5404b843106da00d435288f3040e23d407b88e4840f23cc07e88e2806b025c1b683b71b0223dc00e8315010e23fc21a842f1bee23a421c8037006a024c29884310a5623ac22883cd040e22ec23c859f0d3a146c30e86bd034e3c5a103c189096212ec2bf89010a361af4103826d1ba207ac15985ea879b23ec47f8531085e10c429585a511de160445d43b7812e0db46c088f7003a0c5404388ff086a10bc6fb88e90872024c2188319079a238c1db88eb08a21d24790887111de08bc3f343cd8632007404b836d1b0223dc15f8315010e23fc21a842f1bee23a421c8037012600a4790804d11de05f44758451079a199416743cd824600dc01a862f0c461a140a8866304b611e21dbc02b1a9e3c8443843ab803a0b244d4845112c10db602d8d3d0629021e18d808686a70afc1714315900e3824476417f82ee05e40b9817f12dd0be621784310a2a235216ec0a1023900763bc8399003907d617c8cb6831b10bc21a897d1bee35e20bfc8b91289053e0558d9c82373be42ff4089896212ec218843502fe057c0b08ce5047602e46de408382f205cc4c388b912a101c60148d0c80b315343494051860a0dac6aa83c8803b01443bc842f086210cc038831705ba0cc47468083123a039403e83cd00b217dc2478cdf0052009c00e802b0afe14243be8153011226fc4a989b511f6259c17c801906a60db2044c6c9124203cc488408380e210cc3bc842f1d1a0c5c16e8051097212a41a583ab010e201c041811b12f225ec4a280cf0842053c6a1808902ce256a0a7ce8d0ef20c5c254842f08660b7425c834b010e251425d81c7029e06343a086f502661baa044c317010e25e42188d430182256c749890900461b6c0448974829f1de418b84a9085e10cc16e84b90696021c0288807066210d475a8015009e33d4036411b810601440388779062e12a4217843305ba12e41a58087100e3a341988435062a053c01480c1002a013c036860d0c1e3584326863d0c2e06341db82291d1a19d408d81f50a2a06ac4ac418d862e10bc2188dab112a06320fac11b0a1207d208dc229085e10c4245857f023604741328e948ceb10bc2188953035619d44c48ab504ca14242bf848a829f1de40388317085e10cc16e8e8d095212e41a5831501060144043880707560cc42188e930efa1b6c0a7891312a606ac039860f0c7a19d44c48ab503e2142407d80f3039e1f7c47d8dad124519d62188cd913a10c56043842f0862059463b816f02d2123c4a38f6d1285053e74c814f03562554483894f084202220a7ce990d9601cc17d8d61136e185c210811c810701440388779062e12a4217843305ba12e41a588db11ba1084041408985f619d2041c779062e021c4658e8d118e05bc1d58051019e1de418b8087100e10c467c88d7004a0bec30c407180e21de40a78313085e10cc16e891d097610d433b8083011205146c5877f0c6d0226028809708621de41898e930db61f3c3be8e99123a0eac04488df11b6237446088d7118e10841d381730c0502263bc891d0756014404b842f08660c4c16e8331096210c421a8eef0c1a18040b28d79062a00ac0b08015009a02e404480fb18ee08ec485467788621de40a783131d261b6c48e8051085e10d439a8dc501ce19dc39dc6c302891cd60288779123a0c4c2188e930db61f3c39a842f0e7619dc6c58d948e77014404d801708621de41898e930db63a64217843305ba0cc448e8435004e02b400a804d009e059439d4735917e23046e28734900f028404d88ca8e771df439d47cf939e26d418489b88efb033c06389128e7717fc6b0806d11821cd607988c28cef0eac74c88ff11f623f447488bf11c623dc18480cf084205cc04d8675874e180a315c0250046258a2c3c29310b10f36025804300b1050e217843502850ede06780cd13110eae00c8017118d0c560b2886f1af1054e05188f8829f1de449a805100e227341d585310a760ef441b40718ef224d403840d5885e03546b3881881ab10bc218888f112211bc44340718a6214ec1db80c280b310bc254843305ba3404686405180e23b4c06a807100a212a429580eb01be283c07485cf10ce016433a40d580e2054c3bc80d5062a219c28a8e8881ab1de403880d500e202a40a98779062e14541bf407182a601443bc88e7085e10cc038831705ba009c25c84a9086a053c6ed834a829f10cc2178071073224ec18b82dd066210c448e851519f2336404388c5091e24dc496892b0b0e059401282fb01a21cd2038c027079a0c4c056814f1e420e6449d843119f2053c6e189bb0e76249c49f8531085e14ac49685a50b0201c445d81330f9d053e48e88c51256027439d8cfd127e10c467c842f08660c4c16e8331015a249c0b983991b8a01c448c892d00a601b4672860d125226ec3158123029e073c68b43cd927e1cec49381730032009c25884bb095210c421a8939060e0e6449d83cd12561b7c2908807014a19dc78c89051a1a016c67e81c70efa20340bf8eac901b10bc254843313760c2c68082dc8cef02941cc893b004e19dc49e841f06e2343419b805b11890f3649c8027086a10cc1e6809f10190f3639d8dc30156009c21a8433079a20366ed88c4879b24a401183991276)) (q (ReplayFast.packedGroup 6 0x11fc1764795895612f41a5478f83de1e3a0d0cb8117ce03cc59740678342019c0f246bb86c60d7441444d18a121e5435d8796887f1e6c28481ef09a210fa474c5970be5239e7048a5280bf13ac02f479b8f361d7a1b0c36106ce205a472c0a1014a2f92471c1ab00e51e363b081ef0f19236e2cd85f291af2ccc07d8ab691ab02dc36648d381e62c22465c75f03de1e2a464c09306fd001600d82670c96193c3138005196d231e0ef810714f5230e05983808aa317cc2f88efd1975138e271855119a5137618783af07a912fe1f984dc89670304125824719e603a46738029023e037c0548d95062a16e425984bf0b6a32ca0dec1bd1e792306011801f14d522fe45f88c102ee05a460c48c1917e30440b68c2e917f05ac0bc8175182522ee60d8169186122c60b68179172922765cf816b177921960668864911f05e47af487b81de2932438c0fd01f628c40a789e0901f21b41b1835f10f5200e5608b3d01f6297a2f5c5eb021a03dc0848a468bd717ac07a80f3149d1f3e1d687ce900303e4307c801021e183a400ca5b022a2ae23cdc3630ead1e663cc879b14860ccc51d47ff8bc6153c3cec0eb0b951e6e19a833719411e6664e8a41067232ba349c35506a22aba2fac2ff0d91179e34985f510e10cee164833a888f179c22345d3864a174a23ac0b708e91b1e01386c68f0712342f8451993fe06ac5c6437b8172146418d837a83c737b40cf82b30a0e078a3bbca5d167203ec55d4735801e08620b0c12902c115a605e856901e603ec5314013858a004c177470786c61c1a390ca69159a041c59a471d894e117238cc46111051c5e015818100991c4e093814486fb083c147837c8acb223c2b2470d89e613c4276879a88070a3c20146bb8f3a0d743cc42118422064435d470786ba1dda33cc1af08721d82229c67908a50ca62b783288caf18f4401880e8c7b1cd4400835f0ffd169e5b28b810a1a2e122b2cc03035628b22aac01b0032005c5054403841e1a34729845f0cae19542d38d6f0c86096431e43f788060fda009c0130431079e0f3856487ef0fdc2aa88b088f710e4181847a8e07048c0a647018256130a2eec2af0bb91bf60ba86188bf70c842fd41e383c6018c0f546f983521bb610e874c8dcb06240c281c28d4f136427f85e50a3919ce00b809d196d13461ae8784887f20740f7878287f700ac0928f2887eb0c3478543bd86321a9a1adc49f10ad017e02f8080867f07bc58a433d802e006c51c8a210b0228d216ac7130e0e1c641fa870105aa1c1c19e870307de1bf219ec3f50e021c1c19f871d07b23da437e87070e2e0d7c00b86f906ee0cf451e870d01de39ea19fc6fd002e006c7b486f9064213441ad833f0ce21b5437642d58ade1b94389801b003a0fec38e83e507d21c0c37c838d0d720c9c2a983d107be0e7c67c80d905aa0ef47bc80c087f710fc3868d390bc61c841fd86fc887f0f6438b843f0cce1abc23084c509da1054287433d887e19cc00b801b06790fd61fa87068ddb36242a586ec890f0b6c24343f587ea1bf244ac31306f522460c2826a887f131400c801b08c210fa19ec36306791fa63f482910f4519d6448867518960cd46204675867219d2448ca19142e0ccc509488f835a06a45064871945e06ac6024677863235120fac02503e905360b5814c8c8f14fc3234059899e0162166c191059916a614785a88ba300a43bf41e78ba2079a161c4b50585191621a86448c7f0a3c31f435385ee0d4a2d6c5e50ced14962a38524893316ac24c454d8a9a16b231fc54d0c7d15162a28da090df006c75d465980561962411c4c91ea51b2619a8f110c1a01b400180070d9107d605181f4901b20345ea811914f920360828103154d20261ff83fd10651b0606d86c0900f153c2e747e7853239ea392c7e70e4907c60b48da303e11f9e37f83fb0e151f7e020811e8f9f091c2a045019d46047a26dc0ad06fd01ae0d6806a80cb34c4047808d06fe0de4032850109b5046e00b811a8f8f0afc17b82ce8efb0bfc00d80a3019a17fa3bcc5710b491d061c3856f1ae1192606f8eca84a709446f082528af30c643e342338ac20f142bc41498d2219242b1825b10f208cc22f8148844f0a3c10781330a9a1b4c321822680f313a40cd8079038d1cd61b1835d10111bae0268f2103161682353c0b90d4e3c842d046d180520132364c01b066a0bfc6d846bd898e0a9a352c45f1e991a76080811315a10df6729813306fa1b42349cc39143a06bc5fb45db8bb6129c2e3467789b213fc28f4675866e30fa326c3e906c632ba110c25b041a088231ece83198518961b18e5a8c3f109c6b545c1898e1702307c10b148d17ae59e8a7315ad13562ba8dfe859b0f1c1478cc680df02740d58f170c4a187c32d860d059a001c037436d815a33c2185c30b18c107c60e981f0862b0e4c1cd854082a700d40a980e901ca081c6a3891882a70074164853b0a560e7c0a9836d013e00d418a893882a7024c00e82c90972054a247c4b909520d32228c67d07910f3600e82c909a90ede18782ec86db00d446283158126047a0a9c3191d7100d604d8035012e22fc0138eb7006a026c18a8097117e370c4648ea5010e237c6c088d708a212ec29e843111860db446882890fea09d40a988d286db00d404d8315012e22fc6e188c91d4a021c46f8d8111ae) (q (ReplayFast.packedGroup 6 0x10e41818e8a8027073c01b8097027207741288013043204840a6843905a21eb4332821d0c5e30746408e3318f105360a68c2482731c0c54440998a12002404c8138826b08bc09a41398b6a154c2cb858b07260e643e6844b07a6142409c8e7d171d04e62848e7d17ca2f8c5ec8a03069210e419c88188133166c1e9859701623b8c44e894507320394077813115ba2f945c78bd908722ee45cd812317860264117821d00b6383430d8138826302c41bf40999682041c53b400986b2178c2c5859b07a60f442cb85530afe16d41c983990f9a112c0048099015622ac4a281651e9a38241a485550262098c13b8b0f08a627a213bc2ff0146008406386c91dd600fc51386870cf609da131c3590692319c5108c65066e108c38c888082630d641a48f4d0146112c066826306ce04c2131c0cd0aaa028c010826305fe1b243be803f0cc219ec13b80f310e227d2131c0210aaa0d641a480a304c6327c61383071abd098e01080cd0aaa028c1b24257843a3bd2098cb2304c62c9204cc0090b6a1f34225835901320d2412b83eb08e604c41b58b0488e72ffc0b98c748263108c19987bb110211cc0988c0087d705c40bc8af101f62a1212bc3590692112c12b83eb161e27a4582845395ce2c3419b8439084622021f5c55501460d6401080c706d60bfc364803f1412289c514865b08723d44168436b81f62a5a12bc55506b20d24051844b019a03fc12b836785fe1b244f889e513de10e421183331101095e52889eb164a2c8c00f825686cb108c1b0861884ef0bfc051842306660fac204836a84af223c3068ef2813300242da87cd0a12039405881bf128a02640b2818d04f634140268541036e141c143800d0cb207d61598218813302c4225809903ea29fc5738bfb17fe007c063801b04ad07d60fa8a4b01ea2af20fac019128a3d3401080c703ea15a412bc0a305fe095a0facc6704c6319204cc0b1128a3d34225809903ea2bc457782638846214a0fac02103ea098c54180f516a1098e05180cd05fe006c12bc4230c3107d60798b4a813314240df80b1013207d410e887b01ea2afa0fac0cd014607d417f87ab06c600120fac7c51645026600c8021013208740fa8a9f05fe028c211886483eb03cc5b740998042033475580a303ea0d9c65b40098b6a1f342258359013202ac44e89451e9a00241a48257177627f45de8b8b176e0cdc21c84fd1101095e22587bd0aaa0d641a48ce90896095c1b2826304ee278c3648ad886cb27dc5c6809f0d9109de0108359069233a410e82631182181401f86010c5e196c30683651782039c13b43658d920ccc4fc82d1140e1184708427793fe3b6c59f4263813e0da41b28a0713fe10e4440425786b20d24390825706d20d943dd400981560d64674844b01de00245dd8bbd17162e545db8bb508720ccc16886650c46198c78b829510c5002613180c90011098e1ac8ce915c22b8c22989428013016c1ac8ce90896098c229802109da2e445c98b8d170e006c199822f10a60da413b80091b6113b602d835919d208745e48b97178e2f04117812308720ccc706865f05a1098e1ac8ce90f96095c5718acd159e2b6400c81231afa10e430e813884af008412b8b8d170e3bac37a425780420d64674801904ae00fc327865b04c62e7c5ce8947173102662da87cd01321bcc276817102f22e4a3e6cea903063dec77044ed8f9a112c37987bd09d91f3601089188de70d646748bbb13fa2ef43798b8b176e0cdc306843912391ef61ac834901922b844f18ae3159a2b6419b8439103113b62aa8359012a33a401f86010cb6183427688c10f7a1f3436489f6918328143648bda8f9b251c3dec9ff1de629d2390c35906922b844f18ae3159a2b6419b84390f79026628480e501623b8c0df889d128a1f34229809912122cea04cc8c106b233a4064893b01321c8400c821d007e2f245e38bc10cb6251e21c833305a124ee534821d14e11f363e6893a928b00ac0be804c8f9b0d6467487cb0f9a03245708ae312872b345678ad9024610e419981391c760b4249dcb3b15a624260838a6e8f9b23041ac8ce90e4200643e6860515c62b3c56c86230872198a3e6c2570c9e098c5358107166d1f2e1b487aa8f8b108c3d546f58c9e098a379cbbb13fa3bcc53744ed97d629ec7798a0688a72b34569821d15a907d60f686f50de61f343e2804d098e05940be8cb703ea3d3418387cb09da159c229489d82ca242444e41bf837e080c13d829d0a0e05f40cf82b103d504360868b5d02262aea49bca9316ca041c580410d821a041c57c4935923a1832499cbb3152603ec5804923976603cc580491f866a3b74364860d08e6247632e82d09233007c5234913958a03f45bc48eb86d2028c4588bb09167142447588b19166215a44ec8b11139244606486c89157009c455490f81260254013804c921300ac0264803989a0c0c61f45eb8bd6200c08080fd1489098e1178262920f041c57e49019202026c0518a16920327ec04f8baa812b240404a809f0132276a04aca03012a29da480c09b0146025c4ef48fb87ae0faa47ccb4914fa041c57248f5822a2b72479cab101f62cba477c417083a312a476c027014e01323bbc8010eed22ce23288b291d7203c23784fc8f2f29b408a8ad088ff0c2c32683e510290c2e40b83e710850b0618b82c10616) (ReplayFast.packedGroup 6 0x141cc800d0a120f4c01b800900ee04d40098ae30a1a0ddc56e401399da14240f580c900260ddc5dc41eb8042142436481af06ee2f8a0d7c01b0c02183419c8ec502bf001c6d841358a12281c2868377140501de2848bdd0a1a0ddc5ec405f845e2e6201bc0930142029404e837f140500361cc80050012162c2cd83d307a2165c2a98509072600dc09a8077069235d419885530b6a00340f5815f00be12746758541069a13a438981f10606286c57f8bf50416039c61b81af0dd9082e0798b6283e3284c57d8c4317e611c43b081af1866039c0798b5e82bf16d40f580cd02be006c788886f0c1a07c46d882bd000e01b41758a1483e30084001806d13cd057e00e8a1315f61504010815f0d96039c0d38c330e2606bc5f941eb93f62e9c5688bb1125600840648303003215043658b89034e1c4a01bc399000a00242cd83d30b2e154c284803703d601de5088ba118562bd46178c2d002e008406383031d8e01dc2ff41eb8a120f4c0048005006e0e642cd85970aa600341bb81a8836b0c2c42c41a98cea053406681a9036a07ac00d8f111b621834003806d143209dc50b41eb988209dc61f41b58352008400189e715fa2bfc48f8afa835306d4401415f9426046c5af414d93f62e9c5688ce912222eaa03bc17300ed04f63068e34826b23241a44077836e2fc202fc05f18860bdc623405f86060bf461e403781260e04480400d836e067a002c0090b16166c1e983d10b2e154c2bf850907260e6407280ef000a003401b805f1c4e04d202fc50d161e03cc5b5403795ea03cc5ac400d8afe154c2cb83d107a6166c2c585e300120e4c1cc80e501de00142da8509035204f40068077118600dc00d805f06060534596405f814205d4066857f02be069c2718cf700be2bcc01181f111cd057e7008e6b00be2b0c07a8a5280bf033401080f319f608bc5aa4037806e2c82006c0a102ea0334225800d066201fc03e805f02be07ac37c837f181907ae1bf8c8882bf21bc0af81eb15da338457541eb81e62d3c6708b4c82bf1bbc00c405f86fe07aa006c8c300be32246068cad043a003202fc20b02be017a105cb1301e62dc20f5cc070df231f209ec5530b6a07d40f580779aea01fc03b813c83d7143405081750afe0d840f5801b0416138c67b826316620ccc13bc423102d098e066802101e633ec1178b56841716d4105825f8e26051412bc4350a81082e7358e0119a6129c25781e5087d07d6286825700fe07d437c820a84af07d4105821d04a31eac1b187a284172bc40798b5283eb2dcc0798b1683d72c940798b7c8353002407281a8836f059473788be836b0bfc1838c42835338243bb419f82e205e45fa40b385fe1862002c5b50a1233b4002801317722e845de8bb7125a2ed40598541070235d403f8713171610e404cc1a90ec100162848099000a389c098413d9b161c4c686854082632b740858b40800b0d64052850d19d22fac5e48ae3168e2f7419980210192006c67d8005045208bc116821d173e2f4c5c988c71ca102662da850915a22ec44958ba7175e2e8c01080c90a8202645d58cd5070235d403f871304ae2e2204ccbb1174e0c0c00d8333013200fc4378db10032196c5d482bd17120b441778127086e140c141409997462ec46fc836911da02640bd8f4d10a635d409e8e0081332e9c5d8844b171210e410e87c880272e842868bbc801b1eac3da83e90f4500262c5859b07a6165c2a9850900120264009800d02620e640cf8e7d161231646378c6317fa28946368021018e06bc1818173013635020cfc0e71cfa2c246378c6317fa28946368b690042031c181817301360ce408d413187a6166c0728131026b234c5b440138b6a0e641c987cc801b026400485e30b16166c1e985970aa615fc28483930732004c73e800c82431cd406e400d8aaa112c066800d15da302c5068c07181a008404d830302f23b1c2ff400d869216d4284800d02fa25147478541026a04846568c89147e326c10e83390f4504860b88349019a04840afc21d0f461eb43da87ab087204e61f48c98826b05f409480e7026a0a5c0fc821902be091471841358406348414e400d819a3d340068139165a322451f81af026904e60b880cd027204865898021190e28b463e809b036d00360b88349019a142414680e70242069c14b81b5001a2cac5908b2d13da2bcc18183390136008c365400d9e9a00340a6c0f316fd003601081a702e20d2421d80cd03da067c04d81eb029a07e400641eb803a270c0dbc3390031053604d85b5029a15020cfc0f313e5053607e80cd0416008438685130d5a194c0a6810b16a905360918e2f1ab6097c3fa400d834e16d40e7850703ee22ac026890f03d6003471782b312ca360a090c203053a13ac283828b033e0ac429e81eb1a4602ac66740138b2e0e642258393013200242f1858b0b360f4c1e885530afe142407280ef0262004c02fcaed01e62d3a009c0b1128a1424009805f16422cb412b8b1280bf017c079892080bf16d42a0805f024104d60b88c891852087409a4121811603ec0904139843a1ebc23087ac824303cc530405f836e02c44a2850703ee0a1c476804d03d600340fa40139e9a02c42da82030a0e0a1c0908b13133232242a0805f0662004a090c21d05261ed2009c02102e203340098019006f03cc5bd40198032))))) (q (q (q (ReplayFast.packedGroup 6 0x15d40f481311b2e39d2098c50909160914465878d02be0372009cce903b205342868bd914062b7404e8012824322c428688ee80cf38c402e80030a120e6403383191d9215d476085e11ae60ddc253834c80cf01741cc8509000638c4245834904ee11dc0d481310242019a0d4c2030a0e17842ba818183d234fc1ea412183ba020206ec41d082e32b2033c509091623bc45881a880bf099402e80030b6a14242ea82770aae11dc06e805f063a12542458db7008e062c0c084311b720e1c1748cdb06fe019c1cc8235069204846cb848d039a1e5c21f826280cf16d402e85d501ba11dc2eb80f11d960e642e2834900ce0d24047860f048a10fc04040678b6a12340338219065e1c0206ec557053232ec07884a907260a042a0405f84ee142402f80e71e4a0ddc2da85d5072609dc2ab805f01ce32ec25485411e4a08d41cc847700ba142406e812100c61234101827b039b0734122427b83b205342868262848b0d2433a88ef102d05366768901029a2e8202fc0030baa09dc2ab83930732067c284805f1d923b04791848106ed067e7a68cdb026b04a4122821880bf01741cc82770692000c1328477026a04c4040805f033e077628681a981f203fc564419f8692392c0cf81a88263076479d850d026107666748bb117ba281c57188e5002504d6284820303ba07647a684cd0c1e200409a8081083a22c213bc509000617ca133c559089611346dc84a71ba509962ac80030a120e64118c5e9089908b6239817102f2303a115c22b18be2c6c1178c22845708b4584822b15e508b61168231182d098e47a8a7684a7105c4e1420b8a1618f426881ef0e0e1dd4153874e83eb15dc12941f188663d520afc46f10d104d60818a6480bb000c02e826d0a123a842f985770b6a155c1ea838701de32ec2a884a9046d017602e80030a1217cc2ab80ef1e3902fe02583d4810303e409a405d9c120e640018509017e0124025831d063217cc23b8d9b04f602040a3805d0c1e03bc0af41eb9cd61dbc67b417d8206291205fc0e50a12000c2f984770aae02fc1cc8ecb02fa06dc2b9850307aa3b040778457197612bc0f28777039b232c1f986c4836f124c24581871ecd05f6284800302fa03bc1ea819d8aea15420bec60f0a12000c2f983991b3611dc2ab88c3017e16d42ea839301de32ec25485410e26057e79988010eee07d409a40bf817e03940abc5eb0c1d02fe2848003017e04e623b84f4826b03fc56140b38036028c05940bf8baa09ec79e818b02fa00447a682ed1d820f5203bce310a0e12340ce405f814a23aa01bc0f91575003607c8abc80130a4c3c840059cf623a2001c5090afe154c2cb83d107a6166c2c585e3001200141cc800d006e04e403b834900be02fc09a800306062c3c07d84db1531000e1a48d75066216d4284815700062c3c485807315ce0e4c0db85408007006c28480c70005055e00d89e90042031c6d8886f057a0bac51141359aea0cc46338a21160a04d407d8156826b031c01086cb023606b45b380e718ad02fe1a48d75066204e428480cd026a02fc43780030606057c0e6810309b6295a0e6c3490a1203ec26d8d750b6a2ab4675834d09d20734542871319ee3d3416241cd956606ac37c875f0ece2a841f2829d1a121d720afc0ff13e1000e788860d039a01b4001815e839b03fc26d820a817f35d405f81eb03e22c940e68b2283e30d2428480fb02ae136c55541578692119c238885d1e9a116467b8ceb069a13a43b0878d0356055c3638a8083d735d451c8a37039b11c420b8850817f00746ba8135019a0cc42da81cd017e2c8c0f581a703562ba43898e7083d70cc436586e70e121c7c73183e50e0902fe06680210d9619cc67d84cb0356193c05f8267107e20e42a584411991073607f89ea826b155409a82d480bf0d246ba83310a1200dc2da805f176e24b44fe8bbd072615040398b8b036f388c70e4073860610e449a88e280bf0d246ba83310a1200dc2da805f00e62f841818ceb15c6281c5f5834d09d206dc3258d6100da3bbc02781cd14f506de01d8d7504ce09941178b9f19ee2e4c71281ab1aee1d7c1f2876680e706dc48289e3072615040f5865d0c1a01cc47181a70e262b320f5c2cb057a0afc1758ada827b3c4409e81ae836f006c01080c910de36c478882bd000e183403682eb1401017e1988ad917ba017c5f0846708e233ac1a684e90ec2146442e813599ee3d3202fc0c9004227fc00b86cb034e1464735805f19f501de2a985970b3600241cc800d027214241e98005006e04d403b413982ee05bc0ba81b7180104d62f1858b0b360f442cb85530afe142409a813905fe0c0c1bb8a3f195a0ce420b8816827314240f8850906ee07ac09c801d007616d41b083930a8203ec5548263008e09dc079826516f6193c073863b18fa36147054277845208bc1168c25192a04a40ef815c84c703ec55480f31b2e2dea09cca390a1a28ca09ac509026a03fc1bb81388417040c4ec41398272082c587850d1611082e06686c904161bec19c8b2a8417033436481af165504e64f6850d13e104d62848135027207c6592850d06ee2c8209cc0170a120ddc09c81eb98c614346334139818e008430c8cfb017e204c41f8363027104d628489eb147214345198ebf015a03ec4ee40778a120e642cb807706ee33a203bc5970b36) (ReplayFast.packedGroup 6 0x3872133c26311ae22cc104426397de22cc5f342578352235c499850d0411082e105820884a30a2c410420b841624ca104c8f317cd02c6058807f041106162848184848b351c481422b89d2072210fc4a71bcd08660b58c1e83eb1d7c14a87aa83e3168411b8d8e83d704d439883e30e7907961f1877a826b1cb43a383e70e7104ae09a8219025607920ecc0b11a0a010c37541d18a9e172a0e0c0b10dd506860d485a701e606840e0850d1665023e6578c550a1a32d202fc05f03522eac501859d002e023a07ac8f901ea299c07d8aca81eb03d40798a58839702ac37541c192462d920dcc6bb10220d7c40b41a999ba2eca089cae1022629e20cfcbcd15ba04245a0418f974a042459c418591961e441f286c482c7040c07f8a5682c32e8c07f8af682bb12a425c834680df0c9469b806e827f142413184d10cae1af40e6403781fe00da09cc18b115504c625484bb0395048625484bb039103762568dd8815f129c7c1407d88de11944434073861e0bc2034c1b903810026274834a800b1e3c3b24003800600142cd8500800b00242ba83cf07a20e1c13d80dd000614241cd839901d2037c00285d703b23b04328811f19ce17cc0e18047016e02a473d8f251976219c24a84ad095e01a403986b71c7a0a1c355813102c501ce284811f008e125405b8ce701d2070c1cc839b0b6a067c17681f1056604c40c2400580120f4413d850900e600147a340738a12000c06e827b00120f442ba839b01d238c42dd8399070e16d408f8ce70be6352402380a91cf63c9465d814d1cea07d4090818480cf156471b40098006019c0048f4d058a047c02383d304f616d41c980df1c3e04a40398def050e0572039c06700120b142818553033e0aea004c003058a1ffc2c585530272019c13d80dd0732047c05b80af015201040238ce70b6a14241c980df10ce15046df844b001205840c782871a5e01f403981a9027e1e342b2879108c2099c3a8407d86920944268807d087e19d40e88245043e08741538270831f047c0238dbf089602dc05783490152339c2848219025607ac15a818f045601cc149825683d7141c0f2418f823e02dc673818e80130d242848def091a07ac0398009035107ae10581eb03a10b166eb80028273000c033827b0b6a0e6c1c9839901d21dbc36181390b16047c6738541008e38740e142a7912613dc446428b87c62132141c7bf0f720f943dd427b81d6000a13ccb61120e2a4213bc7d306c61f6a118c3251b8d01f603e850d046109c63f2835f0fc5099e14a875f0eb60fb43ae42578f2219d43f04245852a1e6a0c7c39901d20d240c7423195322c3c0838b6a833f0e4c0cf41eb8526098a0eec4ad1eb107465ad810f1519063e12884d1087e098c1328675031e1d5a0e6c7a506be1eaa0d4cafd02162d82090c5090406048412884d109e6099421f868b03b90616074816380e6017409fcc0d18de1be46264073945a32246018c7d190e30d404e8072826322cc128843f17ea30dc10e8c2e8243203c42b40dd84e2000c08f81e9076212cc28480eb0aa101f65ac810f151501be00a8205058d019e2cb8db88007019c00185b50a1201f413b80dd03d63d341cd839300dd037618e8597030e12542ac80c3070e04fa03ec067000616d42848e3107360e4c1cc806f81860f441d885f308ee095c12f4067800614240c2839900ce0c741cd80c3075e08c46db406780ce000c0c283990896175428485f300fa030423b80c3073616d4125848d0f9e080c25484b9003a32ec24080ef06ee23644b289c312ee25444e3833900dd01f6060835908ee030c1cd84dd08b216d4284848d0f9e080c25481cd1976048407780dc80cf0e640c285091c62019c133848a80cf0e640c280030a12019c1e783b10bc2129c25a807d000638c42f085070b6a0e4c1cd84b10a82058c2848377089617cc2a8847701de06a40984163849204a40b140dd848a037446541318262074213bc2c9003a0e5c2da85d501861f3c060427187a2030a132c4fd10a1098e410836310b101f61a6834700fa0dfa0c2c3d100cf030c00140138a96116a001c0030026019c0c2827083bb19d43e9406783ba004c001850904c6019c07385f30aa211dc2ba80bf028d06ee0dd820284c70e6400985090006077471882631b3617ca131c31d1a55095e6cd831d036d07761cc8013000614241cd839303b317542da813f0b76097a09fc5d50b6a10bc2a081270be611dc26f813e829b3b8470e825680bf053402f408f811e2f5c5ef8bd917c6280c5dc8add057e0ce40ba80c91b6106c60d880f701e62be20d8cb5d01fa2aea0afc2510c7a134410784f3032614440d88278811f00940108b2680bb057c75388608027004c02e808f03b10746284837700be07445d58be317ca280c5c78bd900e70ce403941d1916613445e98bb103a22e7a0ecc0030a1209b42bb8550811f000c4d88ea3091a023c073815680bb000c0098e9d1d423a8c6728f4d00ba0e64225826d091a16d474e8d3504da3a8c750850911b60f542ab8477070e08dc36686df048a232c06e812104a50736284843109161b7a0cec3390279018e03181df01210536050890080bf2404052809d1405004e132805f00ce000c284801301ce0674764401384ca017c0338509000638c4245805d04ee11dc0d483990692004c0738cbb0aa2)) (q (ReplayFast.packedGroup 6 0xb242178380803f007c6e1862a872f04c400e842f072d029601a8939014a24aa00fc025003e23da1d8c9c3083a24f21cfc1870dad0e5e4938931118a19e449f438b8e221c6c2318714870321d442087608363011402185f6819306c449680c9120906c606380cd1215044e08988ba831f06c40c78ad08013002402f437f90e61ed412d87dc843305e410c417382f205cc5fc436b90ae0dac3d54005800a21b2134c2690ef10df620c8bac86e314341b843758046007c543437386aa2a7206ecdd101b90dae12d87da86d3207c12d87d286cf0c14301415f82be20ba06ec19909ce02bc06e84c285e732941d38b2a85e3117c178407380e60bca1b2c6c510910206262808086c3209c1ae881486971ea43ec825b10950bce6a582f2840b154c10286e2868f07bc3c34149841a0522195c38b1ba90c2e2ab8dc085df11bc1e342eb91962152105c4011141067e209820a822705ac0ba8c1480bb017442f852f10d903de07b819e8213044c5a18bcf02122b7a0d6c09d02ea01ae0d6860b00d50ba625684b50a410b5626c85cc85430a842f742c78b2a163c2a042b9848e031207bc2b901ee03cc58d42b996ee03f456142a78a3617ba089cb1d12250406080811317a10a8e28d8e7c8417314420d8bae83cb17f40f288ac833714cc1cf419789d2037468c834d0336065c69b40578b2216242a0405580ae0154350420984160822150c5cd100e17c214dc4ad07b5088e111842484e3154c6e042679012225c42d426386ea0dcc026425182e611ea118ce190ef1088e3548be9083e2f9a10fc40710b5082e209841717890826646841b178d07f614887a883ef21643f882910f55006600e801910de253a0a5c14b0fde1f64111884a83e3007419c833311b107664aa898b02e2007449e88dd03e20cbc4e141d7803a0b2403f848e839717cc2c14065815a01920dfc25107ca0fa440a4101820203f407d8aa482032c7c0808a5483770c6478541b7803a0c0c17b89b882bf1f5412d87a4821b07f46a840ab899e0df2034c96d0e91019e2fc85c68013039c00483d1041201a4284829b040636341054011804e072a004c50907a217cc1e781b700d207b41468ce7002204346c68d251b9206fc0dd8203096a076414b800900ce10ec131805d01f2057c6584011804e02ac69e8d990eaa04e44a2801103ee1414176829d0546075a086c06919ce0f4428485f3079e082c392880d04fe0432105c06919ce06dc76588a30d7e105420b8be6836f1424266806883530a8479b417d898e342c2e0410d853a07dc15c40ed821a0baa047c30b0c1e03fc0be4079865a0caa034c509068e01a4218842f00f21da41e8848a80f301a400e82c9068e142418c83d100f203b42478f0c80f314244ea894108d6105c316406f85d20b1a034c0ef01ce0f441a5806900f201bc1e783b1075a0d1c07583dd09ba14241cc839b011e1e6413382ee811f16cc67f81b70e1e1c7203cc0e7068e01a41a5808f07a213741d683dd0b4e0f5c0d48ed305aa0a9c20a889a80df0f441a5806909ba0d1c0778e6907620eb401483490f2a0e5c1c882a301821914118829c80d314241bb85090632389c1e8834b0a120d1c26e8271075a00a41cc820b043e03041cd8cd10c8a0a74037832500d201e21a5c0eb068e039c05841a9835203e42d3434787a2082219fc3f307fa209a197c09f0be90c3e79a8f388617034c40042a38426191a108c2a304210bf6265833e85e3131c15b416782ce384208dc09b02350bbe5f680f917050bae5478a4902122972162cf710d3a292407e8a6c854303fc0818a54852b03e40818a628527228c0f3c1e7097d0a2e37180c084f73d145d242719cd20dda133c47f1041095e20b88fa841712ac25e834c8413142400185f08103393421e407d80fa02020fccf51066e0ce463141f783f207dc02641f1819a031c58641c9852a0a3c40241a19a1e0f7a0c0c81908c2206a09fc0b71d7d03d607a80f901fe2b1a07acb4502162b82058c0b11692042c57240bf815a36b2058c0f9052502064d7888a80bf017c28480bf01ea02c407a8003018602fc0408e09073214246e4805f03b2099c0c040f58732000c6e4805f017e01cc76482c506921e6416a8810817f017c764800300be02046dc80c303d206846cb82568103375c02fc0030a12017c0408d930ad60e6c05f40818006017c67380c31b2614242bd8d91094e0a8416284b11bba15ac2da839907360e4c10f85411cfa03d4140820880bf000c02f80c301d2382407280f480bf030c00181f100be364425b84a70b6a12c42b580e7039237746c98d9f05420e641cd8393043e1504140820a80bf000c6c881f1094e0a8406184b11b2637742b58dc900e616d4284839907360e4c10f854106ee03c413e813f0102017a0f8c0031b2212dc25385b50ad612c407581c90a120e641cd8393043e15041bb81f104f609c414541f187260e6c0018d91096237742b585b5023e011c0f841d9863a32e205fc3d303b102c605f80b085d3040c07f8a5885ab1a4c34d42d1813601b20b1c1631e950b1e572811514f9099e18c8e288303099c0c042c59afe177c3aa42678ede099a15dc79701fe3cba105c50906ee082a153c10f15610a4e07f8aca806f00dc79d428b8f32179c3b6840d0ed50a1e2c28bca84f712246df844c841304fc1044271830e) (q (ReplayFast.packedGroup 6 0x1e4c22f801d095214ac07780750b9e21dc00f81e5009e24e4498833303920a0a027c52b0952173c2118e031331007e21a842f028a14ac25485cf0b0e007c030402580320f3400e84350866009418c8071127e00d400a804f1d0e237c19c806d0c1a358432e861700fa105c01a811c80fb007401d80c70596245c15f88b5137101c6012807d1bf500961e680190022007425d842f095210c421a8433004a24fc49c8d2d00fa0c7406a871705fe0ccc05288b702ca061c494892d124e008c3c98015009e01c44628cfd038e06bc70a82610ee501c6254852b01de01d42e78d071159009600e82c9086210d421980251356271c2118015009e01c446f8e2d057e0edc4dc4071895214ac07780750b9e04c44d14025802210bc2188d2d063a035445b8165030e00940f880710846094a038c4bb0952071c008801d085e215c39588810ee21eec4668261026602cc4a840258f2612a429580ef0b9e060200cc3cd00220074164893d00320cc40ae848f1d923a04492802501e62452012c3a1003a22d403889b700b63af41ab88fc80330f3400c842f086a10cc0908135004a03bc00a809900ea051209ac57913a90096090801d079a00644e98303127a00d400d842f086a25ec0bf80251172262c0668143008e05ec75f89690a12008c3e08ccc804b007416486dd004904c643b858682430f3400c893d076200744e98303006a004416484b1085e12a431685211d5234d436e895513161cfc432411b8022215c21784311102118c4414019927a00d4008801d003610bc2188d2d091601f418e80d512f6142445b871702ca061c4c58969019a008c08d8ccd03e6329c0e7808b0031046e00e82f705fe26dc6c089c281ab004465e4027804e00b400e82c902ba00440d889c711fe0ccc1e5872681a7004406a40c98f06080a03ec011195501a63088011003a0b2421784311a2a007c4d1807d1111004600887df00d1022609a81eb11320fa4394408781d23ae2034c0691a920042034c01119ce1e4c03484a9100e0f3400880870112165c43b80c9003a0b24298853b0a6e10bc2958ef10299032625484b10a420a8400e82c902ba12ec21781c50132380c4cc801f00060ccc4444089803a0b240ae84a9100e004425d8121038a03a44ea81f10bce22b2043c3cd0b3a166c00888b901d20e02034c0eb0021009625d842f0952071c6538760803325ec4b481d311f900460128069079a021c2cb80110056022401480c91d520064198857901a603940f881d881a7009c0148244803f00744a58439134500461e68087004a004418c82a28023009475480110952201c1e680870b2e01a400e8877003e1b0c1cb8e03130a268c4cc817311a20334197401f802200941e684a9100e21dc00e82c902ba3aa4043859700d215fc00d842f086210d421983d1090a005400f80751c0624c44c2894b1346266401a80cd087209941284089811205e40b6895c811326340b5896a810f0094298852b00d216840438089079a007416483d102ba27541eb802d003a10c439b87430e661cb417083331365022601285310a5601a42d083cd063a168c00884a90b92043443b80d280d300941e685310a56166c2ce81891172046c18c80b901120ef4310801d059210bc218887500d1046e1e6859b0b3a04c41e6859d0b3622e4008852b004a14c41e9811a8263250425884a90a3a275c4e589d508461d1208dc1c10262007421789a513ae238433c89588033054c00e843108660f44437848513723a6400c4025879a009400e82c9091e03941e882070235048629884b1085e12a4218852b0a460e7c2d040d39c062692012c011085e10d409083cd002212a440380250b2e12ec0e2809901a606fc0da4099897612a40e2801d059210bc4cf897b13a6255436e8098824305146c5812100ea343208dc0c3048900961e68531096212a429580250a3e168445c811b0632230c1c0411b802214c429580250b4222e41e683d1095214ac2e484b10a3e1da425d81c50a7a27541c080e5141e0a24701811b1262108c4cc4025802212a429585c9079a0f4401281811d1a034e25d84a9038a034a012c0250799034e25c84bb085e283c3c986c101a61bdc38886f10c7e1ba20dac42f0f562164428889f0ebd06060df81b4804b24f4012897a823722a410588ae80230074164822f079a0f4400883e70236178c1fb411b879a06040088723086210cc1e88485003e03bc2cd85970af206dc08d81f1050606fc391828d085e10c43968881110621f4442887f0efe361c2b385ab070a370c36983ab0c3e263410d89568237039c00e893d1386262c11688dd124a033419a811a802306041e685310a56039c1e980110ba209120c0c01d059208bc07783cd030206ee18c801d059212e475c81bb00821dfa117c0ef091d009600e8431086612144db82f7004a00d42bf801b0b3a262c0668d030452350c4b480c5045e24520c0c01d059212c421784a9086205741ea852107be03bc0f8881d102e1b7c0c08e9087cf039c50743df87aa007416489ab014a10c421983cd07a212142bf801b085e10d449e89b712f61b844e9802502ee27542cd898b019a094474b87c112a90f5600e82c902ba10c41e684b1085e12a42cb85230dae061c4ea80ef03e20f541ebc9410846272a1eac4bb0952071c4208770870312ec25481c7003a) (ReplayFast.packedGroup 6 0x265a019c429084e16040bc830908f100c601c8031130622f40b5803312bd00e611488bd085a10a42138399132200cc4af81510c52189c3e38e1b132900ce124824f009d00c645e80a4805f22f4017892f019e0334063899b1306243404e802f125e031c48680cf133600ec2158429084e031470b83a1073226543358990805f037c48d8039006600c4017842d085603a44ce88cf00a6030448680cb017607844cd4039806600e42168429045207444cd80cb01a224344c180df04720904121891b12be05443148d61117a03a44ce88cf00a63b14021899083a307444868033006200bc216842b01be03a44ce891b119e02ec02981e18016182476281d9873226420ebc0e9119d074e06f891a83a300ec01c88bd085610a40618e1b19e60e844ca82e50cde18bc0e8895f0492013a0e8c42d0852054411480c083930724087810b149d072652f81151581071e1c383bb07820f3c17641c586d63cca0c9c1930c7107062f187ff035e002411141bf81460d44000419583f606547c041bb85de199c35782fc836f152c2a187b2836b104441341b38bca1ac20d8c12f19ee1a942a441af8bc607420a9c2030051003e0a9800e810f054c04341ad82a635320d2c15308e900460a980108347054c243410d82a6043200ac153002906860a981a080cb054c032419f82a63b5a0cdc153088d065e0a981a4831b054c7bc418982a63c7a0c1c1531e5105fe0a98d3282f7054c192404d82a601320b9c37718e1057620e8c48826b04d45d541538dfe1c940a983fd0e721a54206873682a70fbc385406d80da09ba0a6c0db1d950096712838d0b6e0f442a983290e8200941608270828b32a413880c31b760bca0a1c4f10d31003679880ff0019050623e8f4c827f1794781413d827a312a00cc01918a2105c5d6413d8826312209ac41d06f904c63d387d704b620f2090c1f702420ff4418412182420a443f583fd03ed04860fb83fd0f49046e14c85f280d7033405086fc80cf0e1c2ab85b30aea019c0018db51eca0eec060806b1c6233e2002c0050051044e1e8805e81f314a40cd40b3860a0344302402981f202cc5d980291da624da07cc0b301f100a606f8b6500523b4c54980eb1872044c61d8275018209241098c1503c207543c04113848e0302014c11b1862260401480c119e603a4027824b143a314c62a8c15022603440118017023e352404980a9189e2a4c4528ef28053315461d80df16ca00a407480eb18720a141df827503ee380c3fd819707d21fa208dc0df16ca3bec0888c3a81f3037c5d940ef86361c5a059c0b301fe2c02059c0b3130203bc62980f9083604145b28c3b1df6030406180e50afa092c1238a1d0226005c04d87090c320c040218c4481df041461d898101ab0304069ccf3048e013a059c981019e03340638c5318622c04052c0c1013b030c121823907360eb401540898742030a01ac3a51615003e14b80890346066434b8d1b0306003c05c8677009a098c186857b055a0ac406083b904cd003e01a8089001e066414b8e3d1a3616e469e8697024e01fc1a480df008633cc037403588ee0a5c0448d1b0b72068c0cc8697024e01fc04e80350baa02cc71080a4816701fc28d80a580860d2201ac4771a3601fc2dc81b30bde17b415381ff0a2e154c2b88349006a0b64134409d852e399c15885ee8133106c635408983320a5c03f82250c6d021e06d81a0804b0094060408389923d3a03ec56f0aa60e1c0154079884e11bc2524075808209b2038c0c304a90046008820480db0044163406b8022093202bc01100ad01a600883b480cb00442e9406180220192027c0110629011600886348087004478d4041802208da01ac011072100b600886b8805700442a0402780220e1c2a9828b065100960088230803f0d1c3ad401d860e0dc200cc3c3033d005629f8078802314ac25484b9003a0b2400a8011003203ac06f80e90b9e283c1a68088802300541e6801d059212e400880b70632021a008c01f0022005425884a919ce148200fc015095214ac012801f01d6173a012c01511aa0f3200fc7930022006400a801d059210bc21a815d01d603a4361887703e222b40a28283039201a2008c015079a006400e80e900220ce40f882f911c1004600e82c9097212a400883cd002a03a41a680eb10ee14ac2e786c30f2603540c38d2d00320a0c45681c912e5006600a83cd003e274c012850901d6037c074892519ce0062012c01f13a6005400e82c9097212a4074834d11ba04fc06983351385007e00a8011085e10c42458d2d063a14244bd88b7131603ac06f80e9133e24940d688dc803323744cf897b02fe0274035401580220074164842f086210d400a8043005600b40d88019127a26ec49f87430e9221ac0a08dd10e960fa40eb872e80330054008842f08620e2c0088015036200b40148153008200ac022801d059212e44e989171372009c06383791d720cc40c6886e802b007416480150686343200ac42f086a009422f80350032005439d8396802b00d41e681bb0029006600c8417006a005400c80250f26117c1e681bb10ee1b0c00f4035879a005418c8e86802b0064012845f0022007416484b1085e12a400a81f101a6046c2908d351d5200d44358818806b07c400e8303006a108c04188d9130e033409e4015886a10cc00c8025002a)))) (q (q (ReplayFast.packedGroup 6 0x176193803280b714fc10a8188803f007c014401d803a2c2c1d18b0680af09ec08c810514d9014e5ac810b15e9005e0458f0f002d002e147800b0f8501466e3807f03b9013e7248dae809b34440738f2480830ddc654403f8812102c419403d8392045c08c8111148900ee07480179cc20a4c003c199000e14d414480df000e397c0cc8535051215d406285730ad634747be86d9002d001e0cc8f7d000e1b640e180af1cbe347472884d3007600f414480df0182005e6cf848b00ba058a003ce5f000e1b941354007815e06640e186d9007600f414480df0db202bc00b81990456070c68e8e5f1ca200ec2ec803d051200fc2b685b900ae117400380db0302367c0d4403f815e06640e186d9007600f414480df015e06640e186d9002e08ac7be8e5f007600f41448d1d007e1edc0608dad035200b40c0403f8b72154c01583930b4900f61408e1d1de203c201dcf6f1b9d00e67b18bc4806b32142c08c88806735d416d84e11a3e0d3418d8e2680630c9c0d140239cd636fc0384021886e06c200fc01f1075007605e80348037151c11040178b720372003c5390a5a01a2000c0071546005c5ba8001020e2c62003ced3000d005e06f8007800e28bc648801b191e03c45e584210136005c0008b19018e00844d380fd050e31ec78a814f191600a419b830500d631740118c7f073a0e540208031192605dc671801c80632f2c04d801700022c640638021134e01b413782811ce615fc61081691ab1008e04d823e803732445e58001134e006c2118c8b06320184143401b945e0e6463f8393073603c400b800116322f2c0638021134e03f41438c7b1e2a053c645802905fe0cbc035817718ba324c0208eb0800f001c5e5800101e62c62003c0e516e90006061800718fe00046458033179600e4647841b019e028c00d83a100a20ccc648400180662f2c0008c8300460fd40818aa28047008c0198bcb0072323c20d80cf0742001c63f8301079219fc33083311922039412b8b74804700cc5e58039191e106c06783a1000e31fc18083c90cfe28bc7638c90800f00cc5e58039191e106c1d0801b000e0cc40118c8b068a03c478a8f6a8047033c0518050800f00cc5e58039191e033c20d83a10036008c64580a300a2001c7048a2f066e3242011c00119060fd4003c0331ed500060198bcb0072323c067841b0742006c16f82fb079219f433f86691ac20d4c1718c7f000e00ec645802300021d0442b402397960cc41a282d1145d000601d8c8b074200e464782fb003600cc5e580cf08360f2433e866905c60af41a98c7f05ce1a0c01880010142026c04b8c39145e008c551403182ca11b40188c93005211140b78c0480770e8400d8039191e0bec0198bcb019e106c1e4867d0cd20b9c227835318fe1a0c33682df19de269c05181bf06de05942348509192601f4660403980662f2c4d3810501aa31ea00dc0331796006c019803919163dac0198e091e2a03c201cc0c3074200cc5e580a306a2320c1d78c8f019e0c1434040338066323c0618d491916106406f803906a20d546418aa3076602a46fa8ccf07c2030435888a28073037c5ba8033191e35246458305083203a46488a2f066e027c6b18ed8806703044d380d301be31ec0888b74805f092c06040239c02069c02d80a7037a3014045837b039e07ec0ed8c93112a0db46108c7f1906048c78b8e131c71006e20b8c908017002c01781d30036264400583130046243445e810700c223c2017c039125d002e005899b00360762005c997007624bc019899d007a0c14017841f0016114201ec01703ad00ce00d8991004600cc486403b804603fc486403387420e9c019401b803610ac213803b13420c0c167403b803610ac21382cf085a109c01e82ff05ee265c4ca8e7f12e200e4497803b016e18a4766861d129204dc0d581d68073008c48680f301f6246c78a88f08037008c48686650c5e00e4497801b05ea00f417f8303132e268401f80ad01f623c201fc023121a10b4214819f0e2e260c319895e803700e4497865b0036008c4868021005e03cc07d80fd123623c44c7814f12e2028401f817502d205dc0b7898312be26844a481250476077c6d9403b8046243421482ff06060bdc4cb89a1132a02dc07781a51d9a257c4c18167129100e632f801b0017008c4868021085a10ac07480df119e246c02980bb0015008e01180c0806736ec4ca4031862602e43684023806226440118243047222f40214031804608f44c7803912be00c44cd8229085a10ac2148427060200ec0b68169134225c416786650cbe18bc334815503aa23c409c8311132a022417240238062266c4c18229085a10a401c895f02d6054431886890066268430386150c52358401d8991062e2674027892f01be03a448d88cf002e008c0c5818712e236a44a44023845210b4214803912be05ac0a8862f004600c44cd804d1aba024c0598996809f00bc21082dd023a25c4049818b02fd00ee114842d085200e44af81510c52189c018899b0856109c18082ce807300c44cd88bd0856109c1208249049e260c021899106020b3c33286850066268401c844300560e1c06140398062266c1208983084e10ac124824f117a010c4c88301059e199434280331342092c4c7894902e200e4082892e807300bc074899d119e0674197809301de) (ReplayFast.packedGroup 6 0x19a04fc5750182071a01dc297007502761fe878481372db45df80f31621007e2608f8a800b011400f83c5000901ee0ff807a802f34740d4801701e900ee673803a81330a545a2810f14f1025e3128d88810f142404340938102377a02bc0e101c602ba008c0570d620ab46f681e30236035c0ac801081230abc109880b1bd637c407180d701b6080c048804f00d600a417583e517da126c64b408383ea006a02bc2af0426202c101855f0d9e37a407180d70122015c17583f306c902060418081011310344144087808a0012041c3f9010302042ba8836810315d41fe8824803f011400f40798b7e361c2a587a080ef05ec1a6400d8b4a00342cf40099cc20022027c04f02a501462788d6f0d3e10f42878f57025e0d640f6805080130024090406d80120dfa033c00903950186004818080b300240c2404f80121e42022c0090be5010600485ee807b0024418402d80120a7200ec3fd07f2209200cc217010d00362cd82710b1a00b4006804b1c560b4c71f801901b20682006c389001a393c1ed400d871200342c9859905361122006c593001a166c06c88911b82011400c82d7069d003600688908037002442c4015803a0ee4409400584060012004c01508ee00243a64015801201b400a857f009e00f40338040802b00240368061046a155c03b80590f52132c3d387b3007a006c6da82c90f4a073427880790c2606443d687e7002901e600487a509e20c8c0e682c9009e16bc03c87ad05b61e8c1bb83e31382125a02cc05900ef155c7ba803c80db102c03640719cd6395469d406d846a00243d4401f8406007a034c13508360572033cf011cba1eca030c04f001208d41f687a880b300243d84053827a106420a8c50809f00243d5404180120f641bb81c10f610056004879e801b00540224009801a0104004804f001a01042b585e30a9e176c14f83bf0532002409f8d1308ee0ddc0e0876301561fda027c54f0bc6344c1ec84a306ee0702004c4770ebe003402085e30ad6153c1ec81af1a72176c42a82990012214414f84030fe1010611a803d008206d2026c1e71085010601e83f1043d00f642d823503cd00660c68044801b08d4006885707e6212a006c019001a008e7bf885a801b006409f8855004600642a3800d01be006401180670a8e0034061813f1a923bc423b80b5007a1234465811f015206e413c403d8afe00642a38023001a0dac09f8d490b66019c061803d1de211dc05a8501046a03a40758053023e32ec73d82eb0152129c02c8ddf00ee04ac021840500e2204a01ec5570f3a047c2ea80a9007900362bf8067027e11dc026800d091a232c1018040809b15fc03384771f0e006c02684df00c2156c2b98577018203e436d88b104da0dac164801d009e229a030c23500ce030c0308ddf091a120c13681c480c311dc03380c3027e232c1018060809b039c65d40239e4a039c2bf801900ce008c026800d84da0dac062800c809b008c2bf801900ce39a409f8477091a03244658041818600da011c0eb1e490066036809300ce006200dc00900060efa00cc0190afe0104036801b0aee0134011840500b1008e23b84e50aae008a00cc0411e4a0a34272806d003615dc2ab8019012615fc23b875b0a4a20e4011cd751d3a008a020c01b012601b42a383f9102611dc1b1875b008220e42378133010213cc2468786808339ec034809880370064049806d0afe09b400d83f900be1424409847706c61d6c02081970fda0ddc1478c5901d60222020c09706ee31b200dc5570032024c2728f25051a0fe43eb8477009a0a643ad88350fda149410888390036195200cc09300da15fc00c8131018a010402684050695010623b825b0ea6132c2bf81310ac20f1402f85090a8e09dc1b483ed0696057c0cb830b09e20c843e883771b7616c41078191137a2ca465183a90a4d006600c84e5010601b42bb847704b215fc2ab802307e60162011c2db1996399401140198106006402083c501330fcc41a4041812601b402f850907f2204c1b180408033020c04b83c50032101440a4019810601b42bf809307c6016469c8e7b08ee017c28480eb0186039c08482b301921b1400c409790260f8c41a408388ee024c28481970106013404b83c5083e10843f6875b071201a414783dd06ee037c5e14097812e01a473d409780da024c0268557071215dc23b805f0a1216cc1ee825f03720ddc604821d01ce3212041c19708ee024c036804d00be14240dc8377138a32a44e083c50b02204c3f6875b104a020c264819109e217ea049c06d027e0ff4416408981322ee2036c3ff0afe09741f9884f00d3039c765405981120a4c4228133034e212c02c87ef00d20d2c3ec820d0ac61514424806d08c6024c2b9884680db17942a6828d05a901a60d3884510961acc2bb80691092024c0dd878880b302240d3884b108a0164036834b0aee01a404982cd0d1a13ec1b24093908a212c22f84a108c6212442385ad0d1e1a9c69d80b9040101b6422828f041e16a42a681ed08be12842d6884880d3133c42181b300d221241e386670d5e0adc413405990960a3c10782730296213c036805900d3117c2318068811311dc3ae407183f23d04632406d8aba0a3c10782a90f1101ae1018365005100e601c8bb480d3056c423401b8d22190c43c8c690035018601b8d9f0575)) (q (ReplayFast.packedGroup 5 0x11400b8011003e38240468029143e07a462d8c59066e0052018c5b5071200142ac802b00b60e3c003809e805f3da401840058306003c3248ecb01ce002407283890b6a011c1d08d251ba6331401d84c100963bec06080d5005e0124123848d1eca08247a4805900d6014c0218d9f009e3b3400282f506ea0cf401c809500ae00d410c80cd06ce0dcc6a9405782062a52025c3890b6a13541cd864500ea01b45da80ff1605012666284c1001e374c2da80c101aa00bc1238f65025a051c034804b09f1011e1c486491d96039c06183db001e178401d8009061e365c0a78f1500c60124023805705861242014c27d031a049c01680670569001e014800707060fec032401d80be0072038c3f31ad100fe01f884e80df01fc2748ccb05b604ec03b406d86d60ff40af4009851a0022001c509000501ae03d864080d301c4320405d8a120172019c5090065019e0ca864080cb050432040599efa190202bc2e90c81014e0868640809f0d6c32040459dee1902020c19b0c8100ee24f8640806f349c320402988fa1902013c509008900762848040802f145c32040118a2a1902007c4ff0c81001e26b8640800b146c32040038126000c04e878a8007073c00382030006339c00880c1052e036c0078061002d000e00381cf0022080c060800519ce15ec02286411b4e3694047813900063d72003c0070076190401381ef039e0bac0a68052800f19040138037000a175c0f781cf003a0a0413e8f2d0052001c1fe8758800f3cb410b800700ca022c0308098805320a42048842803b013c014801d009f16e4002807d008900de027803680a71d741f78758806f00dc0138641039e055c06d810100b2003c0304037839e345c320802703de361465f80f705d60d7c3ac40278022030401b80eb0c82001401b803b0006009c6a48053010500de0028057039e19040278037057609fc05f808b000e0584041800300d1015e008805700ce0304162406780ae00440e780c11b3e063a02bc1cf1bea013c06f80ec809f0044060402795ee058408a8ed4800b001401380299052103441b4027803a00160138005009e073c04085d90bba00a401d80c5016100a60628d9f00de339c02b40058c82013c02f81cf010e019c01481ef05d60a94048800504da31cc3a9404f809e036c35a404f839e0244136804f06d601ac41480851536367c060809a80d7073c6fa8a9b010a20a2027c09104da073c320804f104e01ac1a580a2809f02441368641039e028401e804f00da028e1af800f02e5028632084c707ca06dc2de83ef0da620bc3ea815f0f4a0aac0a48455105502466948090806300c46ab40678102) (q (ReplayFast.packedGroup 4 0x8c000c003000200144218d6900070004002833e800301c4004800100060132000c00f1c4a0a4c00884c70002002403887a91c821b54007882709e2001c3ae802d044e002c422831f0065001e34f8d6f002201c43d4854b001e131c037884500a2128423085530226211c4218021028607b400340099c4a003a000c00f00e21fbc6888009001a1fb400a80e70001003600884c700e21fbc007805d001201e436986910daa1a7c3f887f3081e08cc3fe87f9022615ac2a987eb05e20032007c0131ad2003a009c3f3001f00640018013001e004426387a90fde07f42a5882706c213c403088431dce170c04b86d5002e05f200cc0190026102c0da4019802600fa00bc17706ba0c8400884c70ce2208c1a08303002e109c214842b13920b3c01386650afe3d8200bc32109e2131c2d587c3093201540c94013801e00440098ee7002a3ddc3268022802700240078011098e005c41b87a707d2004c36a86710032009c00e82710676209200cc00f1dce193200bc00f00223b9c0dc808907d21934013801d028900560128026802300f41fe801a801f20441fe8816800f0cac0d684ee800b02042da8389000a156401580190062001401785b5071215640158041001e178401b805b065a1a8c0c1838f0572001c15a8127025201cc03a800900da) (ReplayFast.packedGroup 0 0xc00088088007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19404 : (runProg 6 (evenMask 217) (s19404,get4 s19404 0) p19404).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6659 := (m.poolC false [39, 45] [60] 0 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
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
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h47 h64 h74 h78 h79 h96 h103 h106 h110 h112
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u73 := (R u106 (R u78 (R u74 Z473 74) 78) 106)
  have u76 := (R u106 (R u78 (R u74 Z479 74) 78) 106)
  have u90 := (R u106 (R u78 (R u74 Z485 74) 78) 106)
  have u14 := (R u78 Z652 78)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s19404 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5525 u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1229 u96 96),Z6786,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u47 Z2412 47),Z7520,(R u47 Z2412 47),(R u47 Z2412 47)⟩,Z3353⟩,⟨⟨(R Z277 u66 66),(R Z5687 u112 112),(R Z277 u66 66),(R Z277 u66 66)⟩,⟨Z1485,Z6951,Z1485,Z1485⟩,⟨Z2703,Z7748,Z2703,Z2703⟩,Z3727⟩,⟨⟨(R u15 Z713 15),(R Z6098 u64 64),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u4 Z1833 4),(R Z7237 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2836 117),(R (R Z4433 u32 32) u96 96)⟩,⟨⟨(R u68 Z1006 68),(R Z6492 u64 64),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z2082 u112 112),(R Z7387 u64 64),(R Z2082 u112 112),(R Z2082 u112 112)⟩,Z3072,(R (R Z5222 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5596 u32 32) u96 96),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1310,Z6831,Z1310,Z1310⟩,⟨Z2467,(R Z7596 u64 64),Z2467,Z2467⟩,Z3493⟩,⟨⟨(R u4 Z351 4),(R (R Z5734 u103 103) u112 112),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1564,Z6999,Z1564,Z1564⟩,⟨(R u53 Z2726 53),(R (R Z7814 u64 64) u110 110),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3800⟩,⟨⟨Z811,Z6270,Z811,Z811⟩,⟨(R u53 Z1874 53),Z7266,(R u53 Z1874 53),(R u53 Z1874 53)⟩,Z2908,(R (R Z4465 u32 32) u96 96)⟩,⟨⟨(R u117 Z1065 117),Z6561,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2189,Z7423,Z2189,Z2189⟩,Z3100,(R Z5334 u90 90)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5624 u32 32) u96 96),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1375,(R Z6873 u64 64),Z1375,Z1375⟩,⟨Z2585,(R Z7663 u110 110),Z2585,Z2585⟩,Z3564⟩,⟨⟨(R (R (R Z540 u73 73) u76 76) u79 79),Z5962,(R (R (R Z540 u73 73) u76 76) u79 79),(R (R (R Z540 u73 73) u76 76) u79 79)⟩,⟨(R u65 Z1689 65),Z7179,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2751 117),Z3860⟩,⟨⟨(R Z913 u66 66),(R Z6346 u64 64),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨Z1948,Z7301,Z1948,Z1948⟩,(R u121 Z2945 121),(R Z4652 u112 112)⟩,⟨⟨Z1120,(R Z6657 u110 110),Z1120,Z1120⟩,⟨(R Z2241 u111 111),Z7445,(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R Z3182 u64 64),(R (R Z5365 u90 90) u103 103)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z5640 u32 32) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1410,Z6926,Z1410,Z1410⟩,⟨Z2667,(R Z7704 u64 64),Z2667,Z2667⟩,Z3633⟩,⟨⟨(R u78 Z680 78),(R Z6026 u64 64),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1782,(R Z7198 u110 110),Z1782,Z1782⟩,(R u117 Z2785 117),Z3884⟩,⟨⟨Z967,Z6418,Z967,Z967⟩,⟨Z2042,Z7337,Z2042,Z2042⟩,(R u57 Z3002 57),(R (R Z5121 u32 32) u96 96)⟩,⟨⟨Z1176,(R Z6727 u110 110),Z1176,Z1176⟩,⟨(R Z2346 u110 110),Z7472,(R Z2346 u110 110),(R Z2346 u110 110)⟩,(R Z3263 u111 111),Z5452⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5535 u103 103) u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1234 u96 96),Z6795,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u47 (R u15 Z2416 15) 47),Z7552,(R u47 (R u15 Z2416 15) 47),(R u47 (R u15 Z2416 15) 47)⟩,Z3372⟩,⟨⟨Z310,Z5694,Z310,Z310⟩,⟨Z1498,Z6965,Z1498,Z1498⟩,⟨Z2707,Z7757,Z2707,Z2707⟩,Z3756⟩,⟨⟨(R u15 Z717 15),Z6186,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u4 Z1838 4),Z7242,(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z2859,(R (R (R Z4443 u32 32) u96 96) u112 112)⟩,⟨⟨(R u68 Z1013 68),Z6514,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z7399,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3083,(R (R Z5239 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R (R Z5601 u32 32) u96 96) u103 103) u112 112),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1341,Z6837,Z1341,Z1341⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7621,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3500⟩,⟨⟨(R u68 Z365 68),(R Z5798 u112 112),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1568,Z7010,Z1568,Z1568⟩,⟨(R u117 Z2738 117),(R Z7833 u110 110),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3823⟩,⟨⟨(R u65 Z851 65),Z6298,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1907 117),Z7278,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u121 Z2930 121),Z4484⟩,⟨⟨Z1087,Z6602,Z1087,Z1087⟩,⟨Z2204,Z7427,Z2204,Z2204⟩,Z3104,(R (R (R Z5344 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5628 u32 32) u96 96),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1381,Z6905,Z1381,Z1381⟩,⟨Z2608,Z7673,Z2608,Z2608⟩,Z3575⟩,⟨⟨(R u4 Z554 4),Z5978,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1712,Z7186,Z1712,Z1712⟩,(R u53 Z2756 53),Z3866⟩,⟨⟨Z917,Z6361,Z917,Z917⟩,⟨(R Z1972 u110 110),(R Z7306 u64 64),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u57 Z2951 57),Z4676⟩,⟨⟨Z1126,(R Z6669 u64 64),Z1126,Z1126⟩,⟨(R Z2264 u42 42),Z7451,(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3206,(R (R Z5397 u90 90) u112 112)⟩⟩,⟨⟨⟨Z225,(R (R Z5644 u32 32) u96 96),Z225,Z225⟩,⟨Z1429,Z6932,Z1429,Z1429⟩,⟨Z2673,Z7713,Z2673,Z2673⟩,Z3642⟩,⟨⟨(R u78 (R u74 Z689 74) 78),Z6046,(R u78 (R u74 Z689 74) 78),(R u78 (R u74 Z689 74) 78)⟩,⟨Z1805,Z7207,Z1805,Z1805⟩,(R u117 Z2789 117),(R (R Z4140 u32 32) u96 96)⟩,⟨⟨(R u4 Z976 4),(R Z6434 u110 110),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2050,Z7347,Z2050,Z2050⟩,(R u57 Z3014 57),(R (R Z5126 u32 32) u96 96)⟩,⟨⟨Z1180,Z6753,Z1180,Z1180⟩,⟨Z2362,(R Z7482 u64 64),Z2362,Z2362⟩,Z3301,(R (R Z5509 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5587 u32 32) u96 96) u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u57 Z1248 57),Z6818,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u47 (R u15 Z2421 15) 47),Z7567,(R u47 (R u15 Z2421 15) 47),(R u47 (R u15 Z2421 15) 47)⟩,Z3380⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z5699,(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨Z1507,Z6976,Z1507,Z1507⟩,⟨Z2716,(R (R Z7765 u64 64) u110 110),Z2716,Z2716⟩,Z3778⟩,⟨⟨(R u47 (R u15 Z721 15) 47),Z6210,(R u47 (R u15 Z721 15) 47),(R u47 (R u15 Z721 15) 47)⟩,⟨(R u68 Z1854 68),(R Z7247 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R Z2881 u64 64),(R (R Z4448 u32 32) u96 96)⟩,⟨⟨(R u53 Z1032 53),Z6537,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u106 Z2164 106),(R Z7407 u110 110),(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3089,(R (R Z5245 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z149 4),(R (R (R Z5606 u32 32) u96 96) u103 103),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1358,(R Z6852 u110 110),Z1358,Z1358⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7642 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3506⟩,⟨⟨(R u68 Z372 68),(R Z5822 u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1594,(R Z7026 u64 64),Z1594,Z1594⟩,⟨(R u117 Z2742 117),(R Z7842 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3829⟩,⟨⟨Z879,Z6310,Z879,Z879⟩,⟨Z1924,(R Z7288 u110 110),Z1924,Z1924⟩,(R u121 Z2936 121),Z4508⟩,⟨⟨Z1098,(R Z6626 u64 64),Z1098,Z1098⟩,⟨Z2225,Z7432,Z2225,Z2225⟩,(R u57 (R u53 Z3123 53) 57),(R (R (R Z5348 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R Z5632 u32 32) u96 96) u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1388,Z6909,Z1388,Z1388⟩,⟨Z2623,(R Z7678 u110 110),Z2623,Z2623⟩,Z3589⟩,⟨⟨(R u4 Z566 4),Z5990,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1738 u42 42),Z7190,(R Z1738 u42 42),(R Z1738 u42 42)⟩,(R u53 Z2761 53),Z3875⟩,⟨⟨Z941,Z6378,Z941,Z941⟩,⟨(R u47 Z1982 47),(R Z7316 u110 110),(R u47 Z1982 47),(R u47 Z1982 47)⟩,(R u121 Z2974 121),(R Z5083 u90 90)⟩,⟨⟨Z1134,(R Z6686 u64 64),Z1134,Z1134⟩,⟨(R u106 Z2271 106),(R Z7457 u110 110),(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3211,(R (R Z5418 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z253 u14 14),(R (R Z5649 u32 32) u96 96),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z6936,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2678,(R Z7722 u64 64),Z2678,Z2678⟩,Z3675⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z6061,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R Z1816 u103 103),Z7213,(R Z1816 u103 103),(R Z1816 u103 103)⟩,(R u53 Z2809 53),(R (R (R Z4264 u32 32) u90 90) u96 96)⟩,⟨⟨(R u4 Z984 4),Z6453,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2056,Z7356,Z2056,Z2056⟩,(R u121 Z3029 121),(R Z5131 u112 112)⟩,⟨⟨(R Z1203 u32 32),Z6762,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u47 Z2404 47),Z7501,(R u47 Z2404 47),(R u47 Z2404 47)⟩,(R (R Z3315 u96 96) u112 112),(R (R (R Z5514 u32 32) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5592 u32 32) u96 96),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R Z1282 u73 73) u90 90),(R Z6825 u110 110),(R (R Z1282 u73 73) u90 90),(R (R Z1282 u73 73) u90 90)⟩,⟨(R u47 Z2459 47),Z7586,(R u47 Z2459 47),(R u47 Z2459 47)⟩,Z3471⟩,⟨⟨(R u4 Z341 4),(R Z5724 u103 103),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u78 Z1536 78),Z6990,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u53 Z2722 53),(R Z7804 u110 110),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3786⟩,⟨⟨(R u47 (R u15 Z725 15) 47),Z6234,(R u47 (R u15 Z725 15) 47),(R u47 (R u15 Z725 15) 47)⟩,⟨(R u68 Z1862 68),(R Z7256 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,Z2904,(R (R Z4457 u32 32) u96 96)⟩,⟨⟨(R u117 Z1058 117),Z6546,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u106 (R u74 Z2177 74) 106),Z7415,(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,Z3096,(R (R Z5261 u103 103) u112 112)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z5619 u32 32) u96 96),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1370,Z6861,Z1370,Z1370⟩,⟨Z2576,(R Z7651 u64 64),Z2576,Z2576⟩,Z3546⟩,⟨⟨(R u68 Z379 68),(R Z5843 u112 112),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R Z1603 u79 79) u96 96),Z7173,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,(R u117 Z2747 117),Z3839⟩,⟨⟨Z888,Z6326,Z888,Z888⟩,⟨Z1942,Z7295,Z1942,Z1942⟩,(R u121 Z2940 121),(R Z4624 u112 112)⟩,⟨⟨Z1107,Z6646,Z1107,Z1107⟩,⟨(R Z2237 u111 111),Z7438,(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u121 (R u117 Z3149 117) 121),(R Z5355 u90 90)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R (R Z5636 u32 32) u96 96) u112 112),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1394,(R Z6916 u64 64),Z1394,Z1394⟩,⟨Z2660,Z7691,Z2660,Z2660⟩,Z3596⟩,⟨⟨(R u78 Z634 78),Z6006,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u106 Z1749 106),Z7194,(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u117 Z2781 117),Z3880⟩,⟨⟨Z954,(R Z6398 u64 64),Z954,Z954⟩,⟨Z2030,Z7332,Z2030,Z2030⟩,(R u121 (R u106 Z2980 106) 121),(R (R (R Z5116 u32 32) u96 96) u103 103)⟩,⟨⟨Z1160,Z6714,Z1160,Z1160⟩,⟨(R u47 Z2308 47),Z7462,(R u47 Z2308 47),(R u47 Z2308 47)⟩,(R Z3258 u111 111),(R (R Z5435 u32 32) u96 96)⟩⟩,⟨⟨⟨Z264,(R Z5657 u103 103),Z264,Z264⟩,⟨Z1472,(R Z6942 u110 110),Z1472,Z1472⟩,⟨Z2690,Z7735,Z2690,Z2690⟩,Z3692⟩,⟨⟨(R u47 (R u15 Z709 15) 47),Z6078,(R u47 (R u15 Z709 15) 47),(R u47 (R u15 Z709 15) 47)⟩,⟨(R u4 Z1825 4),Z7229,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2820 53),(R (R Z4421 u32 32) u96 96)⟩,⟨⟨(R u4 Z990 4),Z6474,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R (R Z2078 u103 103) u112 112),Z7365,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,(R u121 Z3039 121),(R Z5165 u112 112)⟩,⟨⟨Z1211,Z6780,Z1211,Z1211⟩,⟨(R u47 (R u15 Z2408 15) 47),Z7512,(R u47 (R u15 Z2408 15) 47),(R u47 (R u15 Z2408 15) 47)⟩,Z3337,(R (R Z5518 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5528,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1230 u96 96),Z6787,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u47 Z2413 47),Z7525,(R u47 Z2413 47),(R u47 Z2413 47)⟩,Z3355⟩,⟨⟨Z281,(R Z5688 u112 112),Z281,Z281⟩,⟨Z1495,(R Z6955 u110 110),Z1495,Z1495⟩,⟨Z2704,(R Z7753 u64 64),Z2704,Z2704⟩,Z3729⟩,⟨⟨(R u47 (R u15 Z714 15) 47),Z6170,(R u47 (R u15 Z714 15) 47),(R u47 (R u15 Z714 15) 47)⟩,⟨(R u4 Z1834 4),Z7238,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2843 117),(R (R Z4437 u32 32) u96 96)⟩,⟨⟨(R u68 Z1008 68),Z6493,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2083,(R (R Z7394 u64 64) u110 110),Z2083,Z2083⟩,(R Z3073 u64 64),(R (R Z5235 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5597 u32 32) u96 96),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1311 u10 10),Z6832,(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2469,Z7599,Z2469,Z2469⟩,Z3495⟩,⟨⟨(R u4 Z352 4),(R (R Z5737 u103 103) u112 112),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u15 Z1565 15),(R Z7000 u64 64),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u53 Z2729 53),Z7818,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3801⟩,⟨⟨(R u1 Z814 1),Z6274,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u53 Z1885 53),(R Z7268 u110 110),(R u53 Z1885 53),(R u53 Z1885 53)⟩,Z2909,(R (R Z4467 u32 32) u96 96)⟩,⟨⟨(R u117 Z1067 117),Z6562,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u47 Z2194 47),Z7424,(R u47 Z2194 47),(R u47 Z2194 47)⟩,Z3101,(R (R (R Z5340 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z5625 u32 32) u96 96) u112 112),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1377,(R (R Z6880 u64 64) u110 110),Z1377,Z1377⟩,⟨Z2601,Z7665,Z2601,Z2601⟩,Z3566⟩,⟨⟨(R (R (R Z541 u73 73) u76 76) u79 79),Z5966,(R (R (R Z541 u73 73) u76 76) u79 79),(R (R (R Z541 u73 73) u76 76) u79 79)⟩,⟨(R u65 Z1698 65),Z7182,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 Z2752 117),Z3861⟩,⟨⟨(R (R Z914 u66 66) u90 90),Z6350,(R (R Z914 u66 66) u90 90),(R (R Z914 u66 66) u90 90)⟩,⟨Z1950,Z7302,Z1950,Z1950⟩,(R u57 Z2947 57),(R Z4656 u112 112)⟩,⟨⟨Z1123,(R Z6658 u110 110),Z1123,Z1123⟩,⟨Z2242,Z7447,Z2242,Z2242⟩,Z3183,(R (R (R Z5366 u90 90) u103 103) u112 112)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z5641 u32 32) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1418,(R Z6928 u110 110),Z1418,Z1418⟩,⟨Z2668,Z7706,Z2668,Z2668⟩,Z3635⟩,⟨⟨(R u78 Z681 78),Z6034,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1787,Z7200,Z1787,Z1787⟩,(R u117 Z2786 117),Z3886⟩,⟨⟨Z969,Z6422,Z969,Z969⟩,⟨Z2044,Z7341,Z2044,Z2044⟩,(R u57 Z3003 57),(R (R Z5123 u32 32) u96 96)⟩,⟨⟨Z1177,Z6749,Z1177,Z1177⟩,⟨Z2350,(R Z7475 u110 110),Z2350,Z2350⟩,Z3291,(R Z5462 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5538 u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1235,Z6798,Z1235,Z1235⟩,⟨(R u47 (R u15 Z2417 15) 47),(R Z7553 u110 110),(R u47 (R u15 Z2417 15) 47),(R u47 (R u15 Z2417 15) 47)⟩,Z3373⟩,⟨⟨(R Z328 u79 79),Z5695,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1499,Z6971,Z1499,Z1499⟩,⟨Z2713,(R Z7758 u64 64),Z2713,Z2713⟩,Z3763⟩,⟨⟨(R u47 (R u15 Z718 15) 47),Z6190,(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,⟨(R u68 Z1848 68),Z7243,(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2875,(R (R (R Z4444 u32 32) u96 96) u112 112)⟩,⟨⟨(R u68 Z1015 68),(R Z6518 u110 110),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7400,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3084,(R (R (R Z5240 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z5603 u32 32) u96 96) u103 103),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1346,(R Z6838 u64 64),Z1346,Z1346⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7635,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3501⟩,⟨⟨(R u68 Z366 68),(R Z5801 u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u15 Z1570 15),Z7014,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u117 Z2739 117),(R Z7836 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3826⟩,⟨⟨(R u65 Z854 65),Z6302,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 Z1914 117),(R Z7279 u110 110),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 Z2932 121),(R Z4487 u112 112)⟩,⟨⟨Z1088,Z6606,Z1088,Z1088⟩,⟨(R u47 Z2207 47),Z7428,(R u47 Z2207 47),(R u47 Z2207 47)⟩,(R u57 (R u53 Z3110 53) 57),(R (R (R (R Z5345 u32 32) u90 90) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5629 u32 32) u96 96),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1384,Z6906,Z1384,Z1384⟩,⟨Z2610,(R Z7674 u110 110),Z2610,Z2610⟩,Z3582⟩,⟨⟨(R u4 Z555 4),Z5982,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1734 u42 42),(R Z7187 u64 64),(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u53 Z2757 53),Z3868⟩,⟨⟨Z935,Z6362,Z935,Z935⟩,⟨(R Z1974 u110 110),Z7312,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u57 Z2953 57),Z4704⟩,⟨⟨Z1127,(R Z6670 u64 64),Z1127,Z1127⟩,⟨(R Z2266 u42 42),(R Z7452 u64 64),(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R Z3207 u110 110),(R (R Z5398 u90 90) u112 112)⟩⟩,⟨⟨⟨(R Z249 u14 14),(R (R Z5646 u32 32) u96 96),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z6933,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2674,Z7718,Z2674,Z2674⟩,Z3644⟩,⟨⟨(R u78 (R u74 Z690 74) 78),Z6050,(R u78 (R u74 Z690 74) 78),(R u78 (R u74 Z690 74) 78)⟩,⟨(R Z1813 u103 103),Z7208,(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2805,(R Z4164 u112 112)⟩,⟨⟨(R u4 Z978 4),Z6442,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2052,Z7351,Z2052,Z2052⟩,(R u121 Z3026 121),(R Z5127 u103 103)⟩,⟨⟨Z1181,Z6756,Z1181,Z1181⟩,⟨(R (R Z2370 u14 14) u42 42),(R Z7484 u110 110),(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,(R Z3312 u96 96),(R (R (R Z5510 u32 32) u96 96) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5589 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 Z1274 121),Z6821,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u47 Z2455 47),Z7576,(R u47 Z2455 47),(R u47 Z2455 47)⟩,Z3382⟩,⟨⟨Z334,Z5700,Z334,Z334⟩,⟨Z1509,(R Z6981 u64 64),Z1509,Z1509⟩,⟨Z2717,(R Z7768 u64 64),Z2717,Z2717⟩,Z3780⟩,⟨⟨(R u15 Z722 15),Z6214,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u68 Z1857 68),Z7251,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R Z2883 u64 64),(R (R Z4449 u32 32) u96 96)⟩,⟨⟨(R u53 Z1038 53),Z6538,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u106 (R u74 Z2166 74) 106),Z7409,(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,Z3091,(R (R Z5246 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R (R Z5607 u32 32) u96 96) u103 103),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1363,Z6857,Z1363,Z1363⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7644,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3530⟩,⟨⟨(R u68 Z373 68),(R Z5838 u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1597,(R Z7032 u110 110),Z1597,Z1597⟩,⟨(R u117 Z2743 117),(R (R Z7845 u64 64) u110 110),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3830⟩,⟨⟨Z882,Z6314,Z882,Z882⟩,⟨Z1935,(R Z7292 u64 64),Z1935,Z1935⟩,(R u121 Z2937 121),(R (R Z4528 u103 103) u112 112)⟩,⟨⟨Z1101,Z6630,Z1101,Z1101⟩,⟨Z2230,(R Z7433 u64 64),Z2230,Z2230⟩,(R u121 (R u117 Z3136 117) 121),(R (R (R Z5349 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R (R Z5633 u32 32) u96 96) u112 112),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1390,Z6911,Z1390,Z1390⟩,⟨Z2634,(R Z7681 u64 64),Z2634,Z2634⟩,Z3591⟩,⟨⟨Z599,Z5994,Z599,Z599⟩,⟨(R u106 Z1740 106),Z7191,(R u106 Z1740 106),(R u106 Z1740 106)⟩,(R u53 Z2762 53),Z3876⟩,⟨⟨Z942,Z6382,Z942,Z942⟩,⟨Z1984,Z7318,Z1984,Z1984⟩,(R u121 (R u106 Z2975 106) 121),(R (R Z5089 u32 32) u96 96)⟩,⟨⟨Z1135,(R Z6694 u110 110),Z1135,Z1135⟩,⟨(R u106 Z2282 106),Z7459,(R u106 Z2282 106),(R u106 Z2282 106)⟩,(R Z3233 u64 64),(R (R Z5431 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z254 u14 14),(R (R Z5650 u32 32) u96 96),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1447,Z6937,Z1447,Z1447⟩,⟨Z2679,(R Z7726 u64 64),Z2679,Z2679⟩,Z3677⟩,⟨⟨(R u15 Z706 15),Z6066,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R Z1817 u103 103),Z7221,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u53 Z2810 53),(R (R Z4287 u90 90) u112 112)⟩,⟨⟨(R u4 Z986 4),Z6454,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2068,Z7360,Z2068,Z2068⟩,(R u121 Z3036 121),Z5135⟩,⟨⟨(R Z1207 u32 32),Z6773,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u47 (R u15 Z2405 15) 47),Z7504,(R u47 (R u15 Z2405 15) 47),(R u47 (R u15 Z2405 15) 47)⟩,(R (R Z3316 u96 96) u112 112),(R (R Z5515 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5593 u32 32) u96 96),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1290,Z6827,Z1290,Z1290⟩,⟨(R u47 Z2461 47),(R Z7587 u64 64),(R u47 Z2461 47),(R u47 Z2461 47)⟩,Z3488⟩,⟨⟨(R u4 Z345 4),(R (R Z5725 u103 103) u112 112),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u78 Z1546 78),(R Z6991 u64 64),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u53 Z2723 53),Z7806,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3789⟩,⟨⟨Z758,Z6253,Z758,Z758⟩,⟨(R u68 Z1863 68),Z7259,(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z2905,(R (R Z4460 u32 32) u96 96)⟩,⟨⟨(R u117 Z1059 117),Z6549,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u106 (R u74 Z2178 74) 106),Z7417,(R u106 (R u74 Z2178 74) 106),(R u106 (R u74 Z2178 74) 106)⟩,Z3097,(R Z5263 u103 103)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z5621 u32 32) u96 96),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1372,(R Z6862 u64 64),Z1372,Z1372⟩,⟨Z2581,(R Z7659 u64 64),Z2581,Z2581⟩,Z3548⟩,⟨⟨(R u1 Z398 1),Z5854,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1604 u79 79) u96 96),Z7176,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,(R u117 Z2748 117),Z3854⟩,⟨⟨Z897,Z6330,Z897,Z897⟩,⟨Z1945,Z7296,Z1945,Z1945⟩,(R u121 Z2942 121),Z4632⟩,⟨⟨Z1113,(R Z6650 u64 64),Z1113,Z1113⟩,⟨(R Z2238 u111 111),(R Z7440 u110 110),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3158,(R (R Z5356 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R (R Z5637 u32 32) u96 96) u112 112),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1398,Z6917,Z1398,Z1398⟩,⟨Z2661,(R Z7693 u110 110),Z2661,Z2661⟩,Z3613⟩,⟨⟨(R u78 Z635 78),Z6010,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u106 Z1755 106),Z7195,(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u117 Z2782 117),Z3881⟩,⟨⟨Z961,Z6402,Z961,Z961⟩,⟨Z2032,Z7333,Z2032,Z2032⟩,Z2999,(R (R Z5118 u32 32) u96 96)⟩,⟨⟨Z1161,Z6716,Z1161,Z1161⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z7464 u110 110),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,Z3259,(R (R (R Z5436 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u78 Z268 78),(R Z5660 u103 103),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1473,Z6944,Z1473,Z1473⟩,⟨Z2692,(R Z7740 u64 64),Z2692,Z2692⟩,Z3696⟩,⟨⟨(R u15 Z710 15),Z6082,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u4 Z1827 4),Z7230,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2821 53),(R (R Z4423 u32 32) u96 96)⟩,⟨⟨(R u68 Z999 68),(R Z6478 u110 110),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2079 u103 103),Z7371,(R Z2079 u103 103),(R Z2079 u103 103)⟩,(R u121 Z3040 121),Z5170⟩,⟨⟨Z1212,Z6781,Z1212,Z1212⟩,⟨(R u47 Z2409 47),Z7514,(R u47 Z2409 47),(R u47 Z2409 47)⟩,Z3341,(R (R Z5519 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z5530,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1232 u96 96),(R Z6789 u110 110),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u47 (R u15 Z2414 15) 47),(R Z7530 u64 64),(R u47 (R u15 Z2414 15) 47),(R u47 (R u15 Z2414 15) 47)⟩,Z3357⟩,⟨⟨(R u15 Z301 15),(R Z5691 u112 112),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1496,Z6957,Z1496,Z1496⟩,⟨Z2705,Z7754,Z2705,Z2705⟩,Z3743⟩,⟨⟨(R u47 (R u15 Z715 15) 47),Z6174,(R u47 (R u15 Z715 15) 47),(R u47 (R u15 Z715 15) 47)⟩,⟨(R u4 Z1836 4),Z7240,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2845 117),(R (R Z4439 u32 32) u96 96)⟩,⟨⟨(R u68 Z1010 68),Z6494,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u57 Z2095 57),(R Z7397 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z3074 u64 64),(R (R (R Z5236 u32 32) u96 96) u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z5599 u32 32) u96 96) u103 103),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1312 u10 10),Z6833,(R Z1312 u10 10),(R Z1312 u10 10)⟩,⟨Z2472,Z7606,Z2472,Z2472⟩,Z3496⟩,⟨⟨(R u4 Z353 4),Z5795,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1566,(R Z7005 u110 110),Z1566,Z1566⟩,⟨(R u53 Z2736 53),(R Z7819 u110 110),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3806⟩,⟨⟨(R u65 Z840 65),(R Z6278 u110 110),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1903 117),Z7270,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z2922 57),(R (R Z4468 u32 32) u96 96)⟩,⟨⟨(R u117 Z1069 117),(R Z6566 u64 64),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u47 Z2196 47),Z7425,(R u47 Z2196 47),(R u47 Z2196 47)⟩,Z3102,(R (R (R (R Z5341 u32 32) u90 90) u96 96) u103 103)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z5626 u32 32) u96 96),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1378,Z6901,Z1378,Z1378⟩,⟨Z2602,(R Z7666 u64 64),Z2602,Z2602⟩,Z3568⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z5970,(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R u65 Z1700 65),Z7183,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u53 Z2754 53),Z3862⟩,⟨⟨(R (R Z915 u66 66) u90 90),Z6354,(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,⟨Z1963,(R Z7303 u110 110),Z1963,Z1963⟩,(R u57 Z2948 57),(R Z4660 u112 112)⟩,⟨⟨Z1124,(R Z6659 u110 110),Z1124,Z1124⟩,⟨Z2248,Z7448,Z2248,Z2248⟩,Z3199,(R (R Z5383 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z5642 u32 32) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1419 u32 32),Z6930,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2671,(R Z7708 u110 110),Z2671,Z2671⟩,Z3639⟩,⟨⟨(R u78 (R u74 Z683 74) 78),Z6038,(R u78 (R u74 Z683 74) 78),(R u78 (R u74 Z683 74) 78)⟩,⟨Z1789,(R Z7201 u64 64),Z1789,Z1789⟩,(R u117 Z2787 117),(R (R Z3922 u32 32) u96 96)⟩,⟨⟨Z970,Z6426,Z970,Z970⟩,⟨Z2046,(R Z7342 u64 64),Z2046,Z2046⟩,(R u57 Z3012 57),(R (R Z5124 u32 32) u96 96)⟩,⟨⟨Z1178,Z6750,Z1178,Z1178⟩,⟨Z2351,Z7477,Z2351,Z2351⟩,Z3292,(R Z5492 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5540 u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u57 Z1239 57),Z6800,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u47 (R u15 Z2419 15) 47),Z7555,(R u47 (R u15 Z2419 15) 47),(R u47 (R u15 Z2419 15) 47)⟩,Z3375⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z5696,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1500,Z6972,Z1500,Z1500⟩,⟨Z2714,(R Z7759 u110 110),Z2714,Z2714⟩,Z3775⟩,⟨⟨(R u15 Z719 15),Z6193,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u68 Z1851 68),(R Z7244 u110 110),(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2878,(R (R Z4445 u32 32) u96 96)⟩,⟨⟨(R u68 Z1016 68),Z6526,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u121 Z2121 121),Z7403,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3085,(R (R Z5241 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z5604 u32 32) u96 96) u103 103),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1347,Z6842,Z1347,Z1347⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7639 u110 110),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3503⟩,⟨⟨(R u68 Z367 68),(R Z5817 u112 112),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1590,Z7020,Z1590,Z1590⟩,⟨(R u117 Z2740 117),(R Z7838 u110 110),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3827⟩,⟨⟨Z859,Z6306,Z859,Z859⟩,⟨(R u117 Z1917 117),Z7281,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u121 Z2933 121),(R Z4488 u112 112)⟩,⟨⟨Z1090,(R Z6614 u110 110),Z1090,Z1090⟩,⟨Z2219,Z7429,Z2219,Z2219⟩,(R u57 (R u53 Z3116 53) 57),(R (R (R Z5346 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R (R u68 (R Z174 u66 66) 68) u76 76),(R (R Z5630 u32 32) u96 96),(R (R u68 (R Z174 u66 66) 68) u76 76),(R (R u68 (R Z174 u66 66) 68) u76 76)⟩,⟨Z1386,Z6907,Z1386,Z1386⟩,⟨Z2611,Z7676,Z2611,Z2611⟩,Z3583⟩,⟨⟨(R u4 Z563 4),Z5986,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1735,Z7188,Z1735,Z1735⟩,(R u53 Z2758 53),Z3873⟩,⟨⟨Z938,Z6370,Z938,Z938⟩,⟨(R Z1975 u110 110),Z7313,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u57 Z2955 57),(R (R (R Z5075 u32 32) u90 90) u96 96)⟩,⟨⟨Z1128,(R Z6674 u110 110),Z1128,Z1128⟩,⟨(R Z2268 u42 42),Z7455,(R Z2268 u42 42),(R Z2268 u42 42)⟩,(R Z3208 u110 110),(R (R Z5401 u90 90) u112 112)⟩⟩,⟨⟨⟨(R Z250 u14 14),(R (R Z5647 u32 32) u96 96),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z6934,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2675,(R Z7719 u110 110),Z2675,Z2675⟩,Z3647⟩,⟨⟨(R u78 Z692 78),Z6054,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R Z1814 u103 103),Z7209,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u53 Z2807 53),(R (R (R Z4261 u32 32) u90 90) u96 96)⟩,⟨⟨(R u4 Z980 4),(R Z6446 u64 64),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2053,(R Z7352 u64 64),Z2053,Z2053⟩,(R u121 Z3027 121),Z5129⟩,⟨⟨Z1182,Z6758,Z1182,Z1182⟩,⟨(R u47 Z2402 47),(R (R Z7485 u64 64) u110 110),(R u47 Z2402 47),(R u47 Z2402 47)⟩,(R (R Z3313 u96 96) u112 112),(R (R Z5512 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),(R (R Z5590 u32 32) u96 96),(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨(R u121 Z1276 121),Z6822,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u47 Z2456 47),(R Z7577 u64 64),(R u47 Z2456 47),(R u47 Z2456 47)⟩,Z3469⟩,⟨⟨(R u4 Z335 4),(R Z5717 u103 103),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1518,Z6982,Z1518,Z1518⟩,⟨Z2718,Z7770,Z2718,Z2718⟩,Z3782⟩,⟨⟨(R u47 (R u15 Z723 15) 47),(R Z6218 u110 110),(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,⟨(R u68 Z1859 68),(R Z7253 u110 110),(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z2902,(R (R Z4452 u32 32) u96 96)⟩,⟨⟨(R u117 Z1053 117),Z6541,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u106 (R u74 Z2171 74) 106),Z7412,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,Z3093,(R Z5247 u103 103)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z5617 u32 32) u96 96),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1367,Z6858,Z1367,Z1367⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7646,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3531⟩,⟨⟨(R u68 Z377 68),(R Z5839 u112 112),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R Z1600 u79 79) u96 96),(R (R Z7033 u64 64) u110 110),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u117 Z2744 117),(R (R Z7851 u64 64) u110 110),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3835⟩,⟨⟨Z885,Z6318,Z885,Z885⟩,⟨Z1937,Z7293,Z1937,Z1937⟩,(R u121 Z2938 121),Z4592⟩,⟨⟨Z1104,Z6634,Z1104,Z1104⟩,⟨Z2235,Z7434,Z2235,Z2235⟩,(R u121 (R u117 Z3142 117) 121),(R (R (R Z5350 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u1 Z181 1),(R (R (R Z5634 u32 32) u96 96) u112 112),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1391,(R Z6913 u110 110),Z1391,Z1391⟩,⟨Z2635,(R (R Z7684 u64 64) u110 110),Z2635,Z2635⟩,Z3593⟩,⟨⟨(R u15 Z615 15),Z5998,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u106 Z1743 106),Z7192,(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R u53 Z2763 53),Z3877⟩,⟨⟨Z943,(R Z6386 u110 110),Z943,Z943⟩,⟨(R u47 Z1986 47),Z7326,(R u47 Z1986 47),(R u47 Z1986 47)⟩,(R u121 Z2977 121),(R (R Z5102 u32 32) u96 96)⟩,⟨⟨Z1146,(R (R Z6698 u64 64) u110 110),Z1146,Z1146⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z7460 u64 64),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,Z3244,(R (R (R Z5432 u32 32) u96 96) u103 103)⟩⟩,⟨⟨⟨(R u78 Z262 78),(R (R Z5651 u32 32) u96 96),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1450,Z6938,Z1450,Z1450⟩,⟨Z2680,(R Z7728 u110 110),Z2680,Z2680⟩,Z3690⟩,⟨⟨(R u15 Z707 15),Z6070,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1818,Z7227,Z1818,Z1818⟩,(R u53 Z2818 53),(R (R Z4288 u90 90) u112 112)⟩,⟨⟨(R u4 Z987 4),Z6466,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2072,(R Z7361 u64 64),Z2072,Z2072⟩,(R u121 Z3037 121),Z5136⟩,⟨⟨(R Z1208 u32 32),(R Z6775 u110 110),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u47 Z2406 47),Z7510,(R u47 Z2406 47),(R u47 Z2406 47)⟩,Z3317,(R (R Z5516 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R Z5594 u32 32) u96 96),Z88,Z88⟩,⟨Z1299,(R Z6828 u64 64),Z1299,Z1299⟩,⟨(R u47 Z2463 47),Z7591,(R u47 Z2463 47),(R u47 Z2463 47)⟩,Z3489⟩,⟨⟨(R u4 Z346 4),(R Z5730 u103 103),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R Z1548 u90 90) u96 96),Z6996,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u53 Z2724 53),(R Z7807 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3794⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z6262,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u68 Z1864 68),Z7260,(R u68 Z1864 68),(R u68 Z1864 68)⟩,Z2906,(R (R Z4461 u32 32) u96 96)⟩,⟨⟨(R u117 Z1062 117),(R Z6553 u110 110),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u106 (R u74 Z2182 74) 106),(R Z7419 u110 110),(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,Z3098,(R Z5294 u112 112)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z5622 u32 32) u96 96),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1373,(R Z6870 u110 110),Z1373,Z1373⟩,⟨Z2582,Z7660,Z2582,Z2582⟩,Z3550⟩,⟨⟨Z493,Z5914,Z493,Z493⟩,⟨Z1659,Z7177,Z1659,Z1659⟩,(R u117 Z2749 117),Z3858⟩,⟨⟨Z903,(R Z6334 u110 110),Z903,Z903⟩,⟨Z1946,Z7298,Z1946,Z1946⟩,(R u121 Z2943 121),Z4644⟩,⟨⟨Z1114,Z6653,Z1114,Z1114⟩,⟨Z2239,Z7442,Z2239,Z2239⟩,(R Z3179 u64 64),(R Z5357 u90 90)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5638 u32 32) u96 96),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1403,Z6920,Z1403,Z1403⟩,⟨Z2665,(R Z7696 u64 64),Z2665,Z2665⟩,Z3620⟩,⟨⟨(R (R Z651 u73 73) u79 79),(R Z6014 u110 110),(R (R Z651 u73 73) u79 79),(R (R Z651 u73 73) u79 79)⟩,⟨(R Z1761 u66 66),Z7196,(R Z1761 u66 66),(R Z1761 u66 66)⟩,(R u117 Z2783 117),Z3882⟩,⟨⟨Z964,Z6406,Z964,Z964⟩,⟨Z2033,Z7334,Z2033,Z2033⟩,(R u57 Z3000 57),(R (R Z5119 u32 32) u96 96)⟩,⟨⟨Z1163,Z6723,Z1163,Z1163⟩,⟨(R (R Z2344 u110 110) u111 111),Z7466,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,(R Z3260 u111 111),(R (R Z5441 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u78 Z269 78),(R Z5673 u112 112),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1474,(R Z6945 u64 64),Z1474,Z1474⟩,⟨Z2693,Z7742,Z2693,Z2693⟩,Z3725⟩,⟨⟨(R u15 Z711 15),(R Z6086 u110 110),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u4 Z1828 4),Z7232,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2833 117),(R (R (R Z4425 u32 32) u96 96) u103 103)⟩,⟨⟨(R u68 Z1002 68),Z6486,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R Z2080 u103 103) u112 112),Z7375,(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,(R u121 Z3041 121),Z5183⟩,⟨⟨Z1221,Z6782,Z1221,Z1221⟩,⟨(R u47 (R u15 Z2410 15) 47),Z7516,(R u47 (R u15 Z2410 15) 47),(R u47 (R u15 Z2410 15) 47)⟩,Z3351,(R (R Z5520 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z5534 u103 103),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1233 u96 96),Z6791,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u47 Z2415 47),Z7540,(R u47 Z2415 47),(R u47 Z2415 47)⟩,Z3359⟩,⟨⟨Z304,Z5693,Z304,Z304⟩,⟨Z1497,Z6961,Z1497,Z1497⟩,⟨Z2706,(R Z7755 u110 110),Z2706,Z2706⟩,Z3746⟩,⟨⟨(R u15 Z716 15),Z6178,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u4 Z1837 4),Z7241,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2847 117),(R (R (R Z4441 u32 32) u96 96) u112 112)⟩,⟨⟨(R u68 Z1012 68),Z6510,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z7398,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R Z3075 u64 64),(R (R Z5238 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z5600 u32 32) u96 96) u103 103),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1313 u10 10),(R Z6835 u110 110),(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7608 u110 110),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3498⟩,⟨⟨(R u68 Z361 68),(R Z5796 u112 112),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u15 Z1567 15),(R Z7008 u64 64),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u117 Z2737 117),(R Z7822 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3808⟩,⟨⟨(R u65 Z845 65),Z6294,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1905 117),Z7272,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z2929 57),(R Z4472 u103 103)⟩,⟨⟨Z1076,(R Z6568 u64 64),Z1076,Z1076⟩,⟨Z2198,Z7426,Z2198,Z2198⟩,Z3103,(R (R (R Z5343 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5627 u32 32) u96 96),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1379,Z6902,Z1379,Z1379⟩,⟨Z2607,Z7671,Z2607,Z2607⟩,Z3570⟩,⟨⟨(R u4 Z551 4),Z5974,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1706,(R Z7184 u110 110),Z1706,Z1706⟩,(R u53 Z2755 53),Z3864⟩,⟨⟨(R (R Z916 u66 66) u90 90),Z6358,(R (R Z916 u66 66) u90 90),(R (R Z916 u66 66) u90 90)⟩,⟨(R Z1971 u110 110),Z7305,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u57 Z2950 57),(R Z4668 u112 112)⟩,⟨⟨Z1125,Z6666,Z1125,Z1125⟩,⟨Z2261,(R Z7449 u110 110),Z2261,Z2261⟩,(R Z3205 u110 110),(R (R Z5390 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z5643 u32 32) u96 96),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1420 u32 32),(R Z6931 u64 64),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2672,Z7710,Z2672,Z2672⟩,Z3641⟩,⟨⟨(R u78 (R u74 Z684 74) 78),Z6042,(R u78 (R u74 Z684 74) 78),(R u78 (R u74 Z684 74) 78)⟩,⟨Z1790,Z7204,Z1790,Z1790⟩,(R u117 Z2788 117),(R (R Z4139 u32 32) u96 96)⟩,⟨⟨(R u4 Z973 4),Z6430,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2047,Z7345,Z2047,Z2047⟩,(R u57 Z3013 57),(R (R Z5125 u32 32) u96 96)⟩,⟨⟨Z1179,Z6752,Z1179,Z1179⟩,⟨Z2356,(R Z7478 u64 64),Z2356,Z2356⟩,Z3295,Z5494⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5568 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u57 Z1242 57),(R Z6805 u64 64),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u47 (R u15 Z2420 15) 47),(R Z7562 u110 110),(R u47 (R u15 Z2420 15) 47),(R u47 (R u15 Z2420 15) 47)⟩,Z3378⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z5698,(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨Z1505,Z6973,Z1505,Z1505⟩,⟨Z2715,(R Z7762 u64 64),Z2715,Z2715⟩,Z3776⟩,⟨⟨(R u47 (R u15 Z720 15) 47),Z6206,(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,⟨(R u68 Z1853 68),Z7246,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R Z2880 u64 64),(R (R Z4447 u32 32) u96 96)⟩,⟨⟨(R u53 Z1027 53),Z6533,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u121 Z2126 121),Z7405,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3087,(R (R Z5244 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R (R Z5605 u32 32) u96 96) u103 103),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1349,(R Z6847 u64 64),Z1349,Z1349⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7641,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3505⟩,⟨⟨(R u68 Z371 68),(R Z5819 u112 112),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1592,(R Z7021 u64 64),Z1592,Z1592⟩,⟨(R u117 Z2741 117),(R (R Z7839 u64 64) u110 110),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3828⟩,⟨⟨Z864,Z6309,Z864,Z864⟩,⟨(R Z1919 u103 103),(R Z7282 u64 64),(R Z1919 u103 103),(R Z1919 u103 103)⟩,(R u121 Z2934 121),Z4496⟩,⟨⟨Z1093,Z6622,Z1093,Z1093⟩,⟨Z2224,(R Z7430 u110 110),Z2224,Z2224⟩,(R u57 (R u53 Z3122 53) 57),(R (R (R Z5347 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨Z175,(R (R Z5631 u32 32) u96 96),Z175,Z175⟩,⟨Z1387,Z6908,Z1387,Z1387⟩,⟨Z2613,(R Z7677 u64 64),Z2613,Z2613⟩,Z3585⟩,⟨⟨(R u4 Z564 4),Z5989,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1736 u42 42),Z7189,(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u53 Z2760 53),Z3874⟩,⟨⟨Z940,Z6374,Z940,Z940⟩,⟨(R Z1976 u110 110),Z7314,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u121 Z2973 121),(R Z5076 u90 90)⟩,⟨⟨Z1129,Z6682,Z1129,Z1129⟩,⟨(R u106 Z2270 106),Z7456,(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R Z3209 u110 110),(R Z5409 u90 90)⟩⟩,⟨⟨⟨Z251,(R (R Z5648 u32 32) u96 96),Z251,Z251⟩,⟨(R (R Z1444 u76 76) u90 90),Z6935,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2677,Z7721,Z2677,Z2677⟩,Z3649⟩,⟨⟨(R u78 (R u74 Z695 74) 78),Z6058,(R u78 (R u74 Z695 74) 78),(R u78 (R u74 Z695 74) 78)⟩,⟨Z1815,(R Z7211 u110 110),Z1815,Z1815⟩,(R u53 Z2808 53),(R (R (R Z4263 u32 32) u90 90) u96 96)⟩,⟨⟨(R u4 Z982 4),Z6450,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2055,Z7354,Z2055,Z2055⟩,(R u121 Z3028 121),Z5130⟩,⟨⟨Z1186,(R Z6760 u110 110),Z1186,Z1186⟩,⟨(R u47 Z2403 47),(R Z7488 u64 64),(R u47 Z2403 47),(R u47 Z2403 47)⟩,(R (R Z3314 u96 96) u112 112),(R (R Z5513 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z5591 u32 32) u96 96) u112 112),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u121 Z1279 121),Z6823,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u47 Z2458 47),Z7582,(R u47 Z2458 47),(R u47 Z2458 47)⟩,Z3470⟩,⟨⟨(R u4 Z339 4),(R (R Z5718 u103 103) u112 112),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u78 Z1534 78),Z6984,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u53 Z2721 53),(R (R Z7793 u64 64) u110 110),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3784⟩,⟨⟨(R u47 (R u15 Z724 15) 47),Z6226,(R u47 (R u15 Z724 15) 47),(R u47 (R u15 Z724 15) 47)⟩,⟨(R u68 Z1860 68),Z7255,(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z2903,(R (R Z4453 u32 32) u96 96)⟩,⟨⟨(R u117 Z1056 117),Z6545,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u106 Z2176 106),Z7413,(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z3095,(R Z5251 u112 112)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z5618 u32 32) u96 96) u112 112),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1368,(R Z6859 u110 110),Z1368,Z1368⟩,⟨Z2560,Z7650,Z2560,Z2560⟩,Z3534⟩,⟨⟨(R u68 Z378 68),(R Z5841 u112 112),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z7036 u64 64),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,(R u117 Z2745 117),Z3837⟩,⟨⟨Z887,Z6322,Z887,Z887⟩,⟨Z1939,Z7294,Z1939,Z1939⟩,(R u121 Z2939 121),(R Z4596 u112 112)⟩,⟨⟨Z1105,(R Z6638 u110 110),Z1105,Z1105⟩,⟨(R Z2236 u111 111),Z7436,(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u121 (R u117 Z3148 117) 121),(R (R (R Z5351 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u1 Z182 1),(R (R (R Z5635 u32 32) u96 96) u112 112),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1392,Z6915,Z1392,Z1392⟩,⟨Z2649,Z7689,Z2649,Z2649⟩,Z3594⟩,⟨⟨(R u78 Z633 78),Z6002,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u106 Z1746 106),Z7193,(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u117 Z2780 117),Z3879⟩,⟨⟨Z950,Z6394,Z950,Z950⟩,⟨(R u47 Z1995 47),Z7330,(R u47 Z1995 47),(R u47 Z1995 47)⟩,(R u121 (R u106 Z2978 106) 121),(R (R Z5115 u32 32) u96 96)⟩,⟨⟨Z1158,(R Z6710 u64 64),Z1158,Z1158⟩,⟨(R u47 Z2299 47),Z7461,(R u47 Z2299 47),(R u47 Z2299 47)⟩,Z3246,(R (R Z5434 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u78 Z263 78),(R (R Z5652 u32 32) u96 96),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1469,Z6940,Z1469,Z1469⟩,⟨Z2681,(R (R Z7729 u64 64) u110 110),Z2681,Z2681⟩,Z3691⟩,⟨⟨(R u15 Z708 15),Z6074,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u4 Z1822 4),Z7228,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2819 53),(R (R Z4372 u32 32) u96 96)⟩,⟨⟨(R u4 Z989 4),Z6470,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R (R Z2077 u103 103) u112 112),Z7364,(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,(R u121 Z3038 121),(R (R Z5141 u103 103) u112 112)⟩,⟨⟨Z1209,Z6779,Z1209,Z1209⟩,⟨(R u47 Z2407 47),(R Z7511 u64 64),(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3331,(R (R Z5517 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5595 u32 32) u96 96),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1301,Z6829,Z1301,Z1301⟩,⟨Z2465,Z7595,Z2465,Z2465⟩,Z3491⟩,⟨⟨(R u4 Z347 4),(R Z5731 u103 103),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1553,(R Z6997 u110 110),Z1553,Z1553⟩,⟨(R u53 Z2725 53),(R Z7813 u110 110),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3799⟩,⟨⟨(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),Z6266,(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112)⟩,⟨Z1871,(R Z7261 u110 110),Z1871,Z1871⟩,Z2907,(R (R Z4463 u32 32) u96 96)⟩,⟨⟨(R u117 Z1064 117),(R Z6554 u110 110),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R u106 Z2183 106) u110 110),Z7421,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,Z3099,(R (R (R Z5327 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5623 u32 32) u96 96),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1374,Z6872,Z1374,Z1374⟩,⟨Z2583,Z7661,Z2583,Z2583⟩,Z3563⟩,⟨⟨(R u15 Z512 15),Z5954,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u1 Z1663 1),Z7178,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2750 117),Z3859⟩,⟨⟨(R (R Z911 u66 66) u90 90),Z6342,(R (R Z911 u66 66) u90 90),(R (R Z911 u66 66) u90 90)⟩,⟨Z1947,Z7299,Z1947,Z1947⟩,(R u121 Z2944 121),(R Z4651 u112 112)⟩,⟨⟨Z1116,Z6654,Z1116,Z1116⟩,⟨(R Z2240 u111 111),(R Z7443 u64 64),(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R Z3180 u64 64),(R Z5361 u90 90)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z5639 u32 32) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1404,Z6923,Z1404,Z1404⟩,⟨Z2666,Z7699,Z2666,Z2666⟩,Z3632⟩,⟨⟨(R u78 (R u74 Z679 74) 78),Z6022,(R u78 (R u74 Z679 74) 78),(R u78 (R u74 Z679 74) 78)⟩,⟨Z1765,Z7197,Z1765,Z1765⟩,(R u117 Z2784 117),Z3883⟩,⟨⟨Z966,Z6409,Z966,Z966⟩,⟨Z2038,Z7335,Z2038,Z2038⟩,(R u57 Z3001 57),(R (R (R Z5120 u32 32) u96 96) u112 112)⟩,⟨⟨Z1172,Z6725,Z1172,Z1172⟩,⟨(R (R Z2345 u110 110) u111 111),Z7468,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,(R Z3261 u111 111),(R (R Z5442 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u78 Z274 78),(R Z5680 u112 112),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1476,Z6948,Z1476,Z1476⟩,⟨Z2694,(R Z7747 u64 64),Z2694,Z2694⟩,Z3726⟩,⟨⟨(R u47 (R u15 Z712 15) 47),Z6094,(R u47 (R u15 Z712 15) 47),(R u47 (R u15 Z712 15) 47)⟩,⟨(R u4 Z1831 4),Z7236,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2834 117),(R (R (R Z4428 u32 32) u96 96) u103 103)⟩,⟨⟨(R u68 Z1004 68),(R Z6490 u64 64),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R Z2081 u103 103) u112 112),Z7386,(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,Z3052,(R (R (R Z5195 u32 32) u90 90) u96 96)⟩,⟨⟨Z1224,Z6785,Z1224,Z1224⟩,⟨(R u47 (R u15 Z2411 15) 47),(R Z7518 u110 110),(R u47 (R u15 Z2411 15) 47),(R u47 (R u15 Z2411 15) 47)⟩,Z3352,(R Z5521 u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19404 ok19404)
