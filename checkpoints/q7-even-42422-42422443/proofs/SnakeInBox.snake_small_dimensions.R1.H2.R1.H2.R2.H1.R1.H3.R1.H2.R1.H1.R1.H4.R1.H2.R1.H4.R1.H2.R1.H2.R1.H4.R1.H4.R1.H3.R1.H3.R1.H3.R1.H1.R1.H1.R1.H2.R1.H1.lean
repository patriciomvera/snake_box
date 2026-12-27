import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s30594 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3424599) (lf 8560280126788628873242) (lf 90119)) (node (lf 99517413499043) (lf 1135019264605519900) (lf 99517413499043) (lf 99517413499043)) (node (lf 97926681079912863791333380) (lf 131955220676686) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642343) (lf 8117234003248553295886) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1006739467) (lf 98964972404764) (lf 7231952430489609371686) (lf 1006739467)) (node (lf 90671650296583557193433100) (lf 14362001438) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 112713566560397) (lf 963883575726997582) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735087) (lf 8117423154432903200782) (lf 8523735087) (lf 8523735087))) (node (node (lf 46732801187861) (lf 100063611633671) (lf 891816086621175868) (lf 46732801187861)) (node (lf 8855234388183685070992) (lf 9372026947921477763116) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1777753) (lf 104460249186366) (lf 1777753) (lf 1777753)) (node (lf 16980476124) (lf 7969840197942238478356) (lf 16980476124) (lf 16980476124))) (node (node (lf 18143888187405) (lf 117656804851798) (lf 18143888187405) (lf 18143888187405)) (node (lf 94905178124558541550665770) (lf 113261912113206) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 69825498701911) (lf 6789140486433576091660) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227941) (lf 855766397941694486) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597575) (lf 3342687) (lf 792721501656055840) (lf 1597575)) (node (lf 8486285992611741450374) (lf 1080981565829988380) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466154191170060422) (lf 126458199326806) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 893027) (lf 6789095451536813932558) (lf 893027) (lf 893027))) (node (node (lf 80999653353768227677749252) (lf 1089566) (lf 7969840213335401267248) (lf 80999653353768227677749252)) (node (lf 130304812884109) (lf 1135020364117164062) (lf 130304812884109) (lf 130304812884109)) (node (lf 52232104501263) (lf 1135024762163740756) (lf 52232104501263) (lf 52232104501263)) (node (lf 7584161841) (lf 7010438369321756573716) (lf 7584161841) (lf 7584161841))) (node (node (lf 7896026202252887867526) (lf 15033475168) (lf 891820484667686980) (lf 7896026202252887867526)) (node (lf 93091568025198314593337380) (lf 11677925422) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123159866687640) (lf 5534689831825006821388) (lf 123159866687640) (lf 123159866687640)) (node (lf 8523751521) (lf 8117540251321749930004) (lf 8523751521) (lf 8523751521))) (node (node (lf 34636831121435) (lf 1144046255808168048) (lf 34636831121435) (lf 34636831121435)) (node (lf 68723570860085) (lf 981884782378696758) (lf 68723570860085) (lf 68723570860085)) (node (lf 1843297) (lf 792710506539778060) (lf 1843297) (lf 1843297)) (node (lf 3375413) (lf 6936696432321592819738) (lf 3375413) (lf 3375413)))) (node (node (node (lf 122887) (lf 3539307) (lf 855771896439357472) (lf 122887)) (node (lf 12416524455) (lf 1144052852273938460) (lf 12416524455) (lf 12416524455)) (node (lf 14564270277) (lf 138553498501216) (lf 14564270277) (lf 14564270277)) (node (lf 1958059) (lf 738668410522861582) (lf 1958059) (lf 1958059))) (node (node (lf 927837190414786694) (lf 963864887183458348) (lf 7231979461982978293816) (lf 927837190414786694)) (node (lf 105015240155303) (lf 1135026961187029022) (lf 105015240155303) (lf 105015240155303)) (node (lf 62128917192781) (lf 9298140915524447191126) (lf 62128917192781) (lf 62128917192781)) (node (lf 679987) (lf 6789122476433113088020) (lf 679987) (lf 679987))) (node (node (lf 14563877015) (lf 17046741118) (lf 1044953867785846872) (lf 14563877015)) (node (lf 31339772698647) (lf 126455917625396) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810525) (lf 6051207673089068548108) (lf 1810525) (lf 1810525)) (node (lf 3227913) (lf 6493974572352735019030) (lf 3227913) (lf 3227913))) (node (node (lf 52231030431767) (lf 11543085084) (lf 52231030431767) (lf 52231030431767)) (node (lf 1564735) (lf 8855355991966666555450) (lf 1564735) (lf 1564735)) (node (lf 15101296856) (lf 846753702068322316) (lf 15101296856) (lf 15101296856)) (node (lf 3440955) (lf 7969786158045244817434) (lf 3440955) (lf 3440955)))) (node (node (node (lf 79791760605869320014184452) (lf 3375485) (lf 6789149506826970382372) (lf 79791760605869320014184452)) (node (lf 11745468587) (lf 963870381587218462) (lf 11745468587) (lf 11745468587)) (node (lf 14698537163) (lf 139654889193596) (lf 14698537163) (lf 14698537163)) (node (lf 16175177901) (lf 7010591488410552565774) (lf 16175177901) (lf 16175177901))) (node (node (lf 10805715085) (lf 1144009971790233646) (lf 101161378644024) (lf 10805715085)) (node (lf 8781505959233624260750) (lf 11543412780) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102762974726248130400632852) (lf 1135032458745413732) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1892535) (lf 6936768486617095995412) (lf 1892535) (lf 1892535))) (node (node (lf 120409073868939) (lf 1008919575154917454) (lf 120409073868939) (lf 120409073868939)) (node (lf 66524279136281) (lf 8855419039062914973748) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718556701) (lf 7305604284502109274124) (lf 68725718556701) (lf 68725718556701)) (node (lf 3326231) (lf 792716004097916950) (lf 3326231) (lf 3326231))) (node (node (lf 15033704600) (lf 13690830876) (lf 15033704600) (lf 15033704600)) (node (lf 1144019321196298414) (lf 113263388508236) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 129757943210180) (lf 76972122832908) (lf 129757943210180) (lf 129757943210180)) (node (lf 3440975) (lf 8560136011600552755226) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 155659) (lf 3178841) (lf 6789140497428692369440) (lf 155659)) (node (lf 8412490009117514285188) (lf 981897974504865820) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026930679425286276) (lf 14362001492) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500738633) (lf 6493929531958414721038) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 9597722763) (lf 229383) (lf 855775194974240806) (lf 9597722763)) (node (lf 90673421238059478307602444) (lf 15435874334) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130306960629901) (lf 1144027563506171982) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175194319) (lf 882783598598979598) (lf 16175194319) (lf 16175194319))) (node (node (lf 810731505810817156) (lf 13691297868) (lf 972880879913992252) (lf 810731505810817156)) (node (lf 3691421747) (lf 98967723868206) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769431) (lf 5534662810227242549260) (lf 66526963769431) (lf 66526963769431)) (node (lf 139104060407996) (lf 855765298430066708) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 51129505521677) (lf 1080983764853276677) (lf 51129505521677) (lf 51129505521677)) (node (lf 94905178124557991190806554) (lf 123157516910646) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 69825498701855) (lf 738667311011233804) (lf 69825498701855) (lf 69825498701855)) (node (lf 3375405) (lf 7305793441184017317910) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1335443) (lf 3424613) (lf 7969822190140798730272) (lf 1335443)) (node (lf 2751782949) (lf 1135026961187029020) (lf 2751782949) (lf 2751782949)) (node (lf 4899528773) (lf 139652339056726) (lf 4899528773) (lf 4899528773)) (node (lf 909411) (lf 7969687072256372719630) (lf 909411) (lf 909411))) (node (node (lf 7527046280383705464964) (lf 117656670355486) (lf 8560172052492199690288) (lf 7527046280383705464964)) (node (lf 8707709976289488486540) (lf 131948912214046) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131405532684431) (lf 1080987063388209236) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057856689) (lf 5903651739295679725588) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1677910037) (lf 15436128358) (lf 972885277960503364) (lf 1677910037)) (node (lf 103916265447589) (lf 8265069182209072152622) (lf 103916265447589) (lf 103916265447589)) (node (lf 1794139) (lf 6493920523659648335884) (lf 1794139) (lf 1794139)) (node (lf 8121098337) (lf 8560280123490093989908) (lf 8121098337) (lf 8121098337))) (node (node (lf 52229017165847) (lf 1144052852877934716) (lf 52229017165847) (lf 52229017165847)) (node (lf 33538661785629) (lf 112162668904506) (lf 33538661785629) (lf 33538661785629)) (node (lf 53332690018337) (lf 7231952416195958210572) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522869) (lf 720660608143589402) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1171591) (lf 3391859) (lf 882793494203629600) (lf 1171591)) (node (lf 15637749925) (lf 819750793317302302) (lf 15637749925) (lf 15637749925)) (node (lf 5302231115) (lf 15301804132) (lf 5302231115) (lf 5302231115)) (node (lf 7584194661) (lf 7305658328797149446158) (lf 7584194661) (lf 7584194661))) (node (node (lf 2214731791) (lf 94566926450732) (lf 855785090578890808) (lf 2214731791)) (node (lf 131403519221903) (lf 1080989262411497502) (lf 131403519221903) (lf 131403519221903)) (node (lf 101553901350691461164236816) (lf 8855464093750886432854) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8121131093) (lf 7969714097152671875092) (lf 8121131093) (lf 8121131093))) (node (node (lf 12416458905) (lf 963882479369502796) (lf 12416458905) (lf 12416458905)) (node (lf 11437260579116744491030) (lf 139650057355316) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 51133398294605) (lf 6936651388628737638412) (lf 51133398294605) (lf 51133398294605)) (node (lf 3195149) (lf 720658409120333846) (lf 3195149) (lf 3195149))) (node (node (lf 86441664369572614550798350) (lf 12080021532) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 34638576082975) (lf 8043708259921224646714) (lf 34638576082975) (lf 34638576082975)) (node (lf 827491) (lf 8117423153333391573004) (lf 827491) (lf 827491)) (node (lf 3350935) (lf 6936804518712649908250) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1646727) (lf 3473789) (lf 8117360116132747804708) (lf 1646727)) (node (lf 11745452195) (lf 12482723870) (lf 11745452195) (lf 11745452195)) (node (lf 1679437) (lf 981896874993287244) (lf 1679437) (lf 1679437)) (node (lf 16980484301) (lf 8117396132835138928654) (lf 16980484301) (lf 16980484301))) (node (node (lf 1204243) (lf 963869285229969460) (lf 990893079400251448) (lf 1204243)) (node (lf 11215841098488869093392) (lf 125355869110316) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232775721031) (lf 81370505003028) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121032761) (lf 792714904586289172) (lf 8121032761) (lf 8121032761))) (node (node (lf 119859250946186) (lf 123154228576340) (lf 119859250946186) (lf 119859250946186)) (node (lf 94300641405253634983526424) (lf 1026919679140855860) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 139103053766861) (lf 693631314737446924) (lf 139103053766861) (lf 139103053766861)) (node (lf 3490077) (lf 7305739397988488773654) (lf 3490077) (lf 3490077))) (node (node (lf 2885984291) (lf 14630469660) (lf 2885984291) (lf 2885984291)) (node (lf 1597507) (lf 123158993305676) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 8560262104693537964044) (lf 1892455) (lf 1892455)) (node (lf 3211601) (lf 7969876230037792391194) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342681) (lf 6789149504627947126816) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 1144027563506122780) (lf 1368103) (lf 1368103)) (node (lf 56630687948871) (lf 15435874388) (lf 56630687948871) (lf 56630687948871)) (node (lf 132506789388489) (lf 7305586271203111387150) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10403045515) (lf 117656670355484) (lf 972868785286086694) (lf 10403045515)) (node (lf 103915460059301) (lf 17046683678) (lf 103915460059301) (lf 103915460059301)) (node (lf 1062970472097464460) (lf 9371909873022863589454) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 17114718415) (lf 972855591146553358) (lf 17114718415) (lf 17114718415))) (node (node (lf 98966248267908) (lf 13825531982) (lf 891817185193279550) (lf 98966248267908)) (node (lf 3959840803) (lf 113261375242286) (lf 3959840803) (lf 3959840803)) (node (lf 103971162662587912732344344) (lf 6493893502061884063756) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 14093884496544365527102) (lf 8117450179329202356244) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 51131384569877) (lf 1026943869269082208) (lf 51131384569877) (lf 51131384569877)) (node (lf 104466222637226) (lf 12214796342) (lf 104466222637226) (lf 104466222637226)) (node (lf 69825364451407) (lf 8117315066942334484492) (lf 69825364451407) (lf 69825364451407)) (node (lf 3359023) (lf 1044917583902015510) (lf 3359023) (lf 3359023)))) (node (node (node (lf 106501) (lf 3408231) (lf 846764696245076000) (lf 106501)) (node (lf 3288670245) (lf 125352379449372) (lf 3288670245) (lf 3288670245)) (node (lf 5436416069) (lf 131956025983066) (lf 5436416069) (lf 5436416069)) (node (lf 811083) (lf 6789122473134578204686) (lf 811083) (lf 811083))) (node (node (lf 43433863667727) (lf 131950455947294) (lf 8560280138883256778800) (lf 43433863667727)) (node (lf 34637904994343) (lf 981902372551442462) (lf 34637904994343) (lf 34637904994343)) (node (lf 130855776895118) (lf 1135033558256894036) (lf 130855776895118) (lf 130855776895118)) (node (lf 132507124990128) (lf 7010456383720266088468) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 2214797333) (lf 1089656) (lf 1044943972181082182) (lf 2214797333)) (node (lf 846777897163456660) (lf 8855274923874838855732) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 104576584816600607743361050) (lf 7231790286609372577804) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3260675) (lf 6936669408524805292054) (lf 3260675) (lf 3260675))) (node (node (lf 17044242358287) (lf 113254932398108) (lf 17044242358287) (lf 17044242358287)) (node (lf 103916399665325) (lf 119859250413626) (lf 103916399665325) (lf 103916399665325)) (node (lf 6510321753) (lf 8117396131735627300876) (lf 6510321753) (lf 6510321753)) (node (lf 3473719) (lf 8560009910810986151962) (lf 3473719) (lf 3473719)))) (node (node (node (lf 57349) (lf 3252619) (lf 990879885126402080) (lf 57349)) (node (lf 1400875) (lf 1080959575597105182) (lf 1400875) (lf 1400875)) (node (lf 6107553867) (lf 15436021862) (lf 6107553867) (lf 6107553867)) (node (lf 7315693645) (lf 6789194530728616263694) (lf 7315693645) (lf 7315693645))) (node (node (lf 3288473613) (lf 918829990421299246) (lf 882806688343162936) (lf 3288473613)) (node (lf 131404458746023) (lf 1144052852273938462) (lf 131404458746023) (lf 131404458746023)) (node (lf 5704933395) (lf 9372081014206750490710) (lf 5704933395) (lf 5704933395)) (node (lf 8389566517) (lf 6493992585651732906004) (lf 8389566517) (lf 8389566517))) (node (node (lf 32437673631771) (lf 1080976069681348684) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416639143) (lf 963869282075836468) (lf 12416639143) (lf 12416639143)) (node (lf 51133398229021) (lf 675616915288408076) (lf 51133398229021) (lf 51133398229021)) (node (lf 3260687) (lf 8560009908611962896406) (lf 3260687) (lf 3260687))) (node (node (lf 18144022470673) (lf 927841584031383580) (lf 18144022470673) (lf 18144022470673)) (node (lf 69823216672815) (lf 963872580610719802) (lf 69823216672815) (lf 69823216672815)) (node (lf 57731139018789) (lf 8117450174931155845132) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260741) (lf 7969822186842263846938) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1646725) (lf 3383707) (lf 7010609514903689986084) (lf 1646725)) (node (lf 12550758539) (lf 981886979388424222) (lf 12550758539) (lf 12550758539)) (node (lf 59928820162573) (lf 8855401037858544992332) (lf 59928820162573) (lf 59928820162573)) (node (lf 7584211047) (lf 7305757407988951777294) (lf 7584211047) (lf 7584211047))) (node (node (lf 10134659219) (lf 1080962875541815348) (lf 7969849227131725791292) (lf 10134659219)) (node (lf 97318524526761) (lf 138550008840236) (lf 97318524526761) (lf 97318524526761)) (node (lf 12617996333166656897094) (lf 91266109653030) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 1024123) (lf 7231952420594004721684) (lf 1024123) (lf 1024123))) (node (node (lf 33537319477275) (lf 139646903238740) (lf 33537319477275) (lf 33537319477275)) (node (lf 101717040857256) (lf 9372080995515052818484) (lf 101717040857256) (lf 101717040857256)) (node (lf 1135030266232520908) (lf 6936696424625011425292) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3473695) (lf 8560117995003019984918) (lf 3473695) (lf 3473695))) (node (node (lf 93469629776035) (lf 16107044892) (lf 93469629776035) (lf 93469629776035)) (node (lf 13624729795) (lf 13691191372) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777063) (lf 5682263785514463297550) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375445) (lf 891797394923503642) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1597573) (lf 3473755) (lf 6789194540624220913696) (lf 1597573)) (node (lf 100617059360931) (lf 8053751836) (lf 100617059360931) (lf 100617059360931)) (node (lf 127007486173379) (lf 17046683732) (lf 127007486173379) (lf 127007486173379)) (node (lf 1049465172316979368) (lf 675618015739559950) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 13624369291) (lf 131948911755271) (lf 8117396151526836600880) (lf 13624369291)) (node (lf 130304812916909) (lf 963883575726948382) (lf 130304812916909) (lf 130304812916909)) (node (lf 52232238784583) (lf 9371954909019137376334) (lf 52232238784583) (lf 52232238784583)) (node (lf 1974385) (lf 5903633724897170210836) (lf 1974385) (lf 1974385))) (node (node (lf 84023517438318590189256710) (lf 14362402902) (lf 972881979425620030) (lf 84023517438318590189256710)) (node (lf 33538930286629) (lf 123156980039726) (lf 33538930286629) (lf 33538930286629)) (node (lf 123709622509769) (lf 639588118269378572) (lf 123709622509769) (lf 123709622509769)) (node (lf 8523849841) (lf 891794096388620308) (lf 8523849841) (lf 8523849841))) (node (node (lf 85837127663780156267462668) (lf 125353252028516) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 104466155389082) (lf 7896134305132256542774) (lf 104466155389082) (lf 104466155389082)) (node (lf 52232641437727) (lf 7231916387398939181068) (lf 52232641437727) (lf 52232641437727)) (node (lf 3178801) (lf 1044917583902130198) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1155205) (lf 3342697) (lf 7231979448788838760480) (lf 1155205)) (node (lf 7046832169) (lf 1144040757645852700) (lf 7046832169) (lf 7046832169)) (node (lf 7047159881) (lf 125359358771296) (lf 7047159881) (lf 7047159881)) (node (lf 1958125) (lf 7969714093854136991758) (lf 1958125) (lf 1958125))) (node (node (lf 113811198713999) (lf 11543814188) (lf 7969840217733447778360) (lf 113811198713999)) (node (lf 91277957943849737030778894) (lf 1135024762163740702) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 53331750412365) (lf 139646433427540) (lf 53331750412365) (lf 53331750412365)) (node (lf 958547) (lf 693635712783958036) (lf 958547) (lf 958547))) (node (node (lf 5973155865) (lf 16912523388) (lf 120952588042320) (lf 5973155865)) (node (lf 103366241058964) (lf 117659824472116) (lf 103366241058964) (lf 103366241058964)) (node (lf 14765744282) (lf 666609716973174796) (lf 14765744282) (lf 14765744282)) (node (lf 3547567) (lf 8117261029244364079126) (lf 3547567) (lf 3547567))) (node (node (lf 52228882915343) (lf 131948911771676) (lf 52228882915343) (lf 52228882915343)) (node (lf 103916332548268) (lf 131953878499386) (lf 103916332548268) (lf 103916332548268)) (node (lf 53332287299617) (lf 7231970430594467725324) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277113) (lf 747682206847385626) (lf 3277113) (lf 3277113)))) (node (node (node (lf 598023) (lf 3506553) (lf 972865486751203360) (lf 598023)) (node (lf 3020251147) (lf 1135006070465789982) (lf 3020251147) (lf 3020251147)) (node (lf 13758980291) (lf 138554572243056) (lf 13758980291) (lf 13758980291)) (node (lf 7315497005) (lf 7969786151448175050766) (lf 7315497005) (lf 7315497005))) (node (node (lf 5436219409) (lf 1008901982968873006) (lf 891813887597920312) (lf 5436219409)) (node (lf 8781505959783715651750) (lf 100067101294636) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 51133264076821) (lf 9372081016405773746266) (lf 51133264076821) (lf 51133264076821)) (node (lf 2089191) (lf 6936723450620822208532) (lf 2089191) (lf 2089191))) (node (node (lf 50031738724379) (lf 1144026464598868044) (lf 50031738724379) (lf 50031738724379)) (node (lf 855785096552431766) (lf 1144013269855010868) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 53332555767837) (lf 5903651734897633214476) (lf 53332555767837) (lf 53332555767837)) (node (lf 3211543) (lf 747680007824130070) (lf 3211543) (lf 3211543))) (node (node (lf 10625756950164884619280) (lf 927843783054671900) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 140200551866551) (lf 8855419042361449857082) (lf 140200551866551) (lf 140200551866551)) (node (lf 130307766132933) (lf 8117459182130410602508) (lf 130307766132933) (lf 130307766132933)) (node (lf 3440973) (lf 846761397710192666) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1384601) (lf 3506559) (lf 6789194543922755797030) (lf 1384601)) (node (lf 33538393350181) (lf 1144016568389681182) (lf 33538393350181) (lf 33538393350181)) (node (lf 100344827939109294114947084) (lf 9298239989218691383372) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8523735143) (lf 846754801579950094) (lf 8523735143) (lf 8523735143))) (node (node (lf 1220629) (lf 12214902838) (lf 882808887366418492) (lf 1220629)) (node (lf 132503030833321) (lf 9371873825534146887724) (lf 132503030833321) (lf 132503030833321)) (node (lf 119311441649815) (lf 972878682836893752) (lf 119311441649815) (lf 119311441649815)) (node (lf 2072701) (lf 828743701605318676) (lf 2072701) (lf 2072701))) (node (node (lf 51129237069845) (lf 1008923973335646294) (lf 51129237069845) (lf 51129237069845)) (node (lf 1531963) (lf 8043618185729653817398) (lf 1531963) (lf 1531963)) (node (lf 53332690034767) (lf 8117288045344570212364) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211553) (lf 7969840199041750106134) (lf 3211553) (lf 3211553))) (node (node (lf 29140078370853) (lf 112155823800348) (lf 29140078370853) (lf 29140078370853)) (node (lf 55531042021443) (lf 117661569302606) (lf 55531042021443) (lf 55531042021443)) (node (lf 1071984270166769830) (lf 6936642382528994508814) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3490133) (lf 1044919782925271066) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 155655) (lf 3473751) (lf 1044919782925385754) (lf 155655)) (node (lf 125906229436579) (lf 1144026463994478620) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907840311491) (lf 13825409102) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129454243913) (lf 666610816484802574) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1812045835) (lf 98965106622492) (lf 828753597209968678) (lf 1812045835)) (node (lf 90673421238059478307651620) (lf 14630469662) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121509793849485) (lf 981897974504915022) (lf 121509793849485) (lf 121509793849485)) (node (lf 7449731119) (lf 855762000834707470) (lf 7449731119) (lf 7449731119))) (node (node (lf 83417800140907063963435012) (lf 12483338298) (lf 103360401899580) (lf 83417800140907063963435012)) (node (lf 1080961229026328720) (lf 1135001672419835948) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 53332287348821) (lf 1044942873944719428) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980476092) (lf 8117414150532183326740) (lf 16980476092) (lf 16980476092))) (node (node (lf 33537319477269) (lf 1135024762902249558) (lf 33537319477269) (lf 33537319477269)) (node (lf 94905178124558541550665754) (lf 12214501430) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332690001951) (lf 6936714439023520940044) (lf 53332690001951) (lf 53332690001951)) (node (lf 3309861) (lf 7969849206241004863510) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1204363) (lf 3514795) (lf 8560081971703559094304) (lf 1204363)) (node (lf 8486322021408760414342) (lf 1135024762163740700) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8486466157489772093574) (lf 131955757547606) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1007725) (lf 6936669404126758780942) (lf 1007725) (lf 1007725))) (node (node (lf 81000834017446539126980612) (lf 245767) (lf 8560136023695180660784) (lf 81000834017446539126980612)) (node (lf 6936768500368374268044) (lf 1144027563506122782) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100949364644900102929465414) (lf 1144031961552699476) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129454063665) (lf 675621313334919188) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 963870386017198214) (lf 15033171975) (lf 8560181070686570725444) (lf 963870386017198214)) (node (lf 93091568025198314593337364) (lf 138550143057966) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311374549144) (lf 5682263784414951669772) (lf 119311374549144) (lf 119311374549144)) (node (lf 8389599345) (lf 972858889681436692) (lf 8389599345) (lf 8389599345))) (node (node (lf 52229017165851) (lf 138547525812344) (lf 52229017165851) (lf 52229017165851)) (node (lf 33539064438813) (lf 9371927874227233570870) (lf 33539064438813) (lf 33539064438813)) (node (lf 6510338141) (lf 8560081960708442816524) (lf 6510338141) (lf 6510338141)) (node (lf 3424565) (lf 7010483408616565243930) (lf 3424565) (lf 3424565)))) (node (node (node (lf 188423) (lf 3285391) (lf 7305793446681575456800) (lf 188423)) (node (lf 15637749927) (lf 11543085086) (lf 15637749927) (lf 15637749927)) (node (lf 15638012101) (lf 139653010145376) (lf 15638012101) (lf 15638012101)) (node (lf 1663147) (lf 6789149494732342476814) (lf 1663147) (lf 1663147))) (node (node (lf 927837190347636870) (lf 1008900883457245228) (lf 855785089639366712) (lf 927837190347636870)) (node (lf 97318524477583) (lf 1144034160575987742) (lf 97318524477583) (lf 97318524477583)) (node (lf 101553310987325458780586000) (lf 9371927891819419615318) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13651140117477859147826) (lf 6936696429023057936404) (lf 13651140117477859147826) (lf 13651140117477859147826))) (node (node (lf 10805780629) (lf 17046683655) (lf 1044956066809102428) (lf 10805780629)) (node (lf 34638307581975) (lf 131953475846196) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332555817045) (lf 6124994649384040972300) (lf 53332555817045) (lf 53332555817045)) (node (lf 3260681) (lf 6789122477532624715798) (lf 3260681) (lf 3260681))) (node (node (lf 52231030431759) (lf 1135001672419213340) (lf 52231030431759) (lf 52231030431759)) (node (lf 34638576148527) (lf 918836586618650682) (lf 34638576148527) (lf 34638576148527)) (node (lf 123709823844512) (lf 8560136003903971360780) (lf 123709823844512) (lf 123709823844512)) (node (lf 3473723) (lf 8117360110635189665818) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1187975) (lf 3391869) (lf 7231916400593078714404) (lf 1187975)) (node (lf 11611234467) (lf 981884780365135902) (lf 11611234467) (lf 11611234467)) (node (lf 13893197963) (lf 8855365009061525962828) (lf 13893197963) (lf 13893197963)) (node (lf 16980484325) (lf 7305739393590442262542) (lf 16980484325) (lf 16980484325))) (node (node (lf 11879456909) (lf 12080685108) (lf 1044936275599687736) (lf 11879456909)) (node (lf 1450033) (lf 117659287601196) (lf 1450033) (lf 1450033)) (node (lf 102762974726246480931749908) (lf 1144039658134372452) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1761463) (lf 7231916391796985692180) (lf 1761463) (lf 1761463))) (node (node (lf 102264984453258) (lf 1008919575289135182) (lf 102264984453258) (lf 102264984453258)) (node (lf 66524279119897) (lf 9371954894725486215220) (lf 66524279119897) (lf 66524279119897)) (node (lf 68725718491165) (lf 693631313797922828) (lf 68725718491165) (lf 68725718491165)) (node (lf 3162395) (lf 8560081966206000955414) (lf 3162395) (lf 3162395))) (node (node (lf 15033704592) (lf 13825064988) (lf 15033704592) (lf 15033704592)) (node (lf 139650796044470) (lf 13690896460) (lf 139650796044470) (lf 139650796044470)) (node (lf 129757943210148) (lf 1044912086343876620) (lf 129757943210148) (lf 129757943210148)) (node (lf 3457359) (lf 855768596964950042) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 286731) (lf 3211609) (lf 6936714450018637217824) (lf 286731)) (node (lf 8412526037914533249156) (lf 1080977167783411740) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026932878448541828) (lf 14630469716) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66528037642313) (lf 6789077437138304417806) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10403029131) (lf 1105948) (lf 882796792738512934) (lf 10403029131)) (node (lf 97318390292645) (lf 16107044894) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062970472097464516) (lf 8043744299713359953998) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16175194287) (lf 891790797853736974) (lf 16175194287) (lf 16175194287))) (node (node (lf 83572884127876) (lf 13690830855) (lf 8560262131081817030716) (lf 83572884127876)) (node (lf 3959857203) (lf 100067235512366) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769429) (lf 5682236762817187397644) (lf 66526963769429) (lf 66526963769429)) (node (lf 2089087) (lf 8117423157731438084116) (lf 2089087) (lf 2089087))) (node (node (lf 51131384602653) (lf 1080983766262743130) (lf 51131384602653) (lf 51131384602653)) (node (lf 105016045559963) (lf 125356540198966) (lf 105016045559963) (lf 105016045559963)) (node (lf 52232909938767) (lf 6936723446222775697420) (lf 52232909938767) (lf 52232909938767)) (node (lf 3440941) (lf 882787996645490710) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597587) (lf 3457381) (lf 8117396142730743578656) (lf 1597587)) (node (lf 3288670247) (lf 1144034160575987740) (lf 3288670247) (lf 3288670247)) (node (lf 5436416071) (lf 123159932829786) (lf 5436416071) (lf 5436416071)) (node (lf 1007727) (lf 8117261024846317568014) (lf 1007727) (lf 1007727))) (node (node (lf 918828891447050372) (lf 119852807471111) (lf 990888681219424304) (lf 918828891447050372)) (node (lf 8707709974640019669132) (lf 8053751838) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130855776895174) (lf 1144037459110920276) (lf 130855776895174) (lf 130855776895174)) (node (lf 132507124990184) (lf 6493947549655459119124) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 2214797335) (lf 15435874311) (lf 8560262135479863541828) (lf 2214797335)) (node (lf 103916265447573) (lf 8855401021365870575662) (lf 103916265447573) (lf 103916265447573)) (node (lf 104576584825608357357961290) (lf 6789068428839538032652) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3162371) (lf 5903651740395191353366) (lf 3162371) (lf 3162371))) (node (node (lf 34636831121423) (lf 100059182252060) (lf 34636831121423) (lf 34636831121423)) (node (lf 68723570810925) (lf 113262180548666) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510338129) (lf 7305739392490930634764) (lf 6510338129) (lf 6510338129)) (node (lf 3359031) (lf 7969714100451206758426) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1237127) (lf 3424627) (lf 891800692518862880) (lf 1237127)) (node (lf 12416589993) (lf 837765192095219742) (lf 12416589993) (lf 12416589993)) (node (lf 5167996995) (lf 138553766936676) (lf 5167996995) (lf 5167996995)) (node (lf 7584194637) (lf 747675608838094862) (lf 7584194637) (lf 7584194637))) (node (node (lf 3288473615) (lf 1135001672419213319) (lf 8560145035292481929272) (lf 3288473615)) (node (lf 96218744414351) (lf 1080990361923141662) (lf 96218744414351) (lf 96218744414351)) (node (lf 5839167571) (lf 8855473100950141190230) (lf 5839167571) (lf 5839167571)) (node (lf 8121131061) (lf 8117288049742616723476) (lf 8121131061) (lf 8121131061))) (node (node (lf 14563942553) (lf 1008918473160097799) (lf 14563942553) (lf 14563942553)) (node (lf 105015777091751) (lf 8855355988668131672116) (lf 105015777091751) (lf 105015777091751)) (node (lf 68725718605909) (lf 7010438364923710062604) (lf 68725718605909) (lf 68725718605909)) (node (lf 3244301) (lf 7969714098252183502870) (lf 3244301) (lf 3244301))) (node (node (lf 86441664369572614550765582) (lf 1144013269854748700) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 69823216705583) (lf 8855364999165921312826) (lf 69823216705583) (lf 69823216705583)) (node (lf 843875) (lf 855760901323079692) (lf 843875) (lf 843875)) (node (lf 3547567) (lf 7010591495007622332442) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1187973) (lf 3506557) (lf 6936804524210208047140) (lf 1187973)) (node (lf 12550791339) (lf 927843783054671902) (lf 12550791339) (lf 12550791339)) (node (lf 51132727140421) (lf 1080976068271833164) (lf 51132727140421) (lf 51132727140421)) (node (lf 16980484269) (lf 828740403070435342) (lf 16980484269) (lf 16980484269))) (node (node (lf 1543675923) (lf 981883683739484212) (lf 1044936275599802424) (lf 1543675923)) (node (lf 91882494582086001678942224) (lf 126455380754476) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 52232775720983) (lf 972859989528608790) (lf 52232775720983) (lf 52232775720983)) (node (lf 8120901689) (lf 8560081965106489327636) (lf 8120901689) (lf 8120901689))) (node (node (lf 981886983751221386) (lf 125353251864660) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 11511308765289750265880) (lf 9371972909123995729972) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 139103322218701) (lf 8559982881516640485388) (lf 139103322218701) (lf 139103322218701)) (node (lf 3522845) (lf 828744800177422358) (lf 3522845) (lf 3522845))) (node (node (lf 11208532131) (lf 15033171996) (lf 11208532131) (lf 11208532131)) (node (lf 4765294659) (lf 125358016593996) (lf 4765294659) (lf 4765294659)) (node (lf 13208364209916567371846) (lf 990868890144440332) (lf 13208364209916567371846) (lf 13208364209916567371846)) (node (lf 3244369) (lf 8117450182627737239578) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 6936723457217891975200) (lf 1138821)) (node (lf 56628540203047) (lf 119852807913500) (lf 56628540203047) (lf 56628540203047)) (node (lf 98530627489893313900199942) (lf 16107044948) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1080992019110461640) (lf 675618014800035854) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 11476787339) (lf 123154228576284) (lf 6936804530807277813808) (lf 11476787339)) (node (lf 103915460059277) (lf 1080976068271767582) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707854107422429315212) (lf 8265123242996786741326) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718383) (lf 990869989656068110) (lf 17114718383) (lf 17114718383))) (node (node (lf 1237015) (lf 1089620) (lf 891817186132803646) (lf 1237015)) (node (lf 3959840787) (lf 11677630510) (lf 3959840787) (lf 3959840787)) (node (lf 103972048137830297584173080) (lf 6789041407241773760524) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 17114718399) (lf 882786897133862932) (lf 17114718399) (lf 17114718399))) (node (node (lf 51131384569869) (lf 1080987064797626464) (lf 51131384569869) (lf 51131384569869)) (node (lf 104466222637210) (lf 138550679928886) (lf 104466222637210) (lf 104466222637210)) (node (lf 52232909873183) (lf 747674510265991180) (lf 52232909873183) (lf 52232909873183)) (node (lf 3408175) (lf 8117540252421261557782) (lf 3408175) (lf 3408175)))) (node (node (node (lf 172037) (lf 3424615) (lf 8117414157129253093408) (lf 172037)) (node (lf 3825541157) (lf 1144039658134208540) (lf 3825541157) (lf 3825541157)) (node (lf 7047028805) (lf 14630715482) (lf 7047028805) (lf 7047028805)) (node (lf 811051) (lf 6936696425724523053070) (lf 811051) (lf 811051))) (node (node (lf 81604190059559036492267526) (lf 138546786844679) (lf 1044931877553291312) (lf 81604190059559036492267526)) (node (lf 26941189316623) (lf 1008923970718318622) (lf 26941189316623) (lf 26941189316623)) (node (lf 130855776862350) (lf 1144040757645852756) (lf 130855776862350) (lf 130855776862350)) (node (lf 132507124957360) (lf 693635711844433940) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 3825410069) (lf 983047) (lf 972886377472131142) (lf 3825410069)) (node (lf 103366442524836) (lf 112162266251316) (lf 103366442524836) (lf 103366442524836)) (node (lf 104576584825607806998102042) (lf 666609716033650700) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3416479) (lf 7010456384819777716246) (lf 3416479) (lf 3416479))) (node (node (lf 34636696870935) (lf 117653515780124) (lf 34636696870935) (lf 34636696870935)) (node (lf 139100906021045) (lf 123157785346106) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510321745) (lf 828739303558807564) (lf 6510321745) (lf 6510321745)) (node (lf 3178809) (lf 8117306067439661121562) (lf 3178809) (lf 3178809)))) (node (node (node (lf 139271) (lf 3408249) (lf 87967239110688) (lf 139271)) (node (lf 3154485291) (lf 95665565057054) (lf 3154485291) (lf 3154485291)) (node (lf 6107521091) (lf 138553901154406) (lf 6107521091) (lf 6107521091)) (node (lf 7315693613) (lf 6936768483318561112078) (lf 7315693613) (lf 7315693613))) (node (node (lf 5435957261) (lf 95666437783598) (lf 8560172056890246201400) (lf 5435957261)) (node (lf 131403384938639) (lf 95669054717996) (lf 131403384938639) (lf 131403384938639)) (node (lf 6107619411) (lf 9371954915616207143002) (lf 6107619411) (lf 6107619411)) (node (lf 7852564565) (lf 6936714443421567451156) (lf 7852564565) (lf 7852564565))) (node (node (lf 50029859676187) (lf 1080976068271767559) (lf 50029859676187) (lf 50029859676187)) (node (lf 105015642742935) (lf 1026919677798547508) (lf 105015642742935) (lf 105015642742935)) (node (lf 68725718605853) (lf 7969669056758351577100) (lf 68725718605853) (lf 68725718605853)) (node (lf 3195157) (lf 738672808569372694) (lf 3195157) (lf 3195157))) (node (node (lf 53328528793629) (lf 100063611633692) (lf 53328528793629) (lf 53328528793629)) (node (lf 69823216672799) (lf 981886979388637242) (lf 69823216672799) (lf 69823216672799)) (node (lf 107598678076773038304280644) (lf 882782499087351820) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227975) (lf 8117396139432208695322) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1253521) (lf 3408255) (lf 7969840206738331500580) (lf 1253521)) (node (lf 6862972516324592599178) (lf 1080966172666970142) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 51132458639373) (lf 9298122895628379537484) (lf 51132458639373) (lf 51132458639373)) (node (lf 8523751535) (lf 846754800640425998) (lf 8523751535) (lf 8523751535))) (node (node (lf 10403094675) (lf 98964972961844) (lf 8117423179721670639676) (lf 10403094675)) (node (lf 132503030849709) (lf 139649520484396) (lf 132503030849709) (lf 132503030849709)) (node (lf 12617996333166656897046) (lf 846777891659677752) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 1040507) (lf 828743700665794580) (lf 1040507) (lf 1040507))) (node (node (lf 51129505521691) (lf 139646433132551) (lf 51129505521691) (lf 51129505521691)) (node (lf 101717040857240) (lf 102266795671606) (lf 101717040857240) (lf 101717040857240)) (node (lf 138553297944780) (lf 7010483400919983849484) (lf 138553297944780) (lf 138553297944780)) (node (lf 3490079) (lf 7010609507207108591638) (lf 3490079) (lf 3490079))) (node (node (lf 1351717) (lf 983068) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 138552156323916) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 5903624714399380570126) (lf 15638257863) (lf 15638257863)) (node (lf 3391829) (lf 972862187813601306) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1138823) (lf 3490139) (lf 6936768493214165762080) (lf 1138823)) (node (lf 127005875298467) (lf 138546787287068) (lf 127005875298467) (lf 127005875298467)) (node (lf 127008023109831) (lf 119861129461846) (lf 127008023109831) (lf 127008023109831)) (node (lf 1080992019110232232) (lf 8559964868217642598414) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1155085) (lf 8926461980) (lf 828759094768107568) (lf 1155085)) (node (lf 130304007577741) (lf 981897974504865822) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535523106831) (lf 1144027563506466894) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129856913489) (lf 6124994653782087483412) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 84023517546404981246148614) (lf 14630821978) (lf 8560262132181328658494) (lf 84023517546404981246148614)) (node (lf 33538930286613) (lf 125356003328046) (lf 33538930286613) (lf 33538930286613)) (node (lf 123709622509721) (lf 7969633027961332547596) (lf 123709622509721) (lf 123709622509721)) (node (lf 8523849825) (lf 990873288056635412) (lf 8523849825) (lf 8523849825))) (node (node (lf 85837127663781805736230924) (lf 1080990363332509798) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1548349) (lf 927841586850152502) (lf 1548349) (lf 1548349)) (node (lf 69825364418591) (lf 792710505600253964) (lf 69825364418591) (lf 69825364418591)) (node (lf 3211569) (lf 6051252716781923729434) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1220741) (lf 3359083) (lf 855771895499833376) (lf 1220741)) (node (lf 7046897705) (lf 131949449314332) (lf 7046897705) (lf 7046897705)) (node (lf 13490512069) (lf 126458870415456) (lf 13490512069) (lf 13490512069)) (node (lf 1941707) (lf 8117288046444081840142) (lf 1941707) (lf 1941707))) (node (node (lf 783705509597364358) (lf 11543085063) (lf 8117414170323392626744) (lf 783705509597364358)) (node (lf 97318524510375) (lf 1144031961552699422) (lf 97318524510375) (lf 97318524510375)) (node (lf 62127843434573) (lf 1144052852273938516) (lf 62127843434573) (lf 62127843434573)) (node (lf 958515) (lf 8559982885914686996500) (lf 958515) (lf 958515))) (node (node (lf 10268893333) (lf 16912449543) (lf 1044956066809086032) (lf 10268893333)) (node (lf 1499191) (lf 119858847760436) (lf 1499191) (lf 1499191)) (node (lf 120960977551514) (lf 8559955859918876213260) (lf 120960977551514) (lf 120960977551514)) (node (lf 3383707) (lf 693636812295585814) (lf 3383707) (lf 3383707))) (node (node (lf 52231030431771) (lf 8053309468) (lf 52231030431771) (lf 52231030431771)) (node (lf 138551150198964) (lf 12483231802) (lf 138551150198964) (lf 138551150198964)) (node (lf 6510288929) (lf 846753701128798220) (lf 6510288929) (lf 6510288929)) (node (lf 3309881) (lf 6789194537325686030362) (lf 3309881) (lf 3309881)))) (node (node (node (lf 598033) (lf 3539321) (lf 990879885260718112) (lf 598033)) (node (lf 3959808043) (lf 1144013269854748702) (lf 3959808043) (lf 3959808043)) (node (lf 14698520779) (lf 139654083887216) (lf 14698520779) (lf 14698520779)) (node (lf 16175177957) (lf 792711606051405838) (lf 16175177957) (lf 16175177957))) (node (node (lf 9731956877) (lf 1035923580733145134) (lf 8560181064089500958776) (lf 9731956877)) (node (lf 8781442908838841073806) (lf 102266124582956) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48933972254741) (lf 9372026976508780085344) (lf 48933972254741) (lf 48933972254741)) (node (lf 2089175) (lf 7010510426915794632724) (lf 2089175) (lf 2089175))) (node (node (lf 50031738740763) (lf 963883579015348302) (lf 50031738740763) (lf 50031738740763)) (node (lf 1515577) (lf 8855401024664405458996) (lf 1515577) (lf 1515577)) (node (lf 53332555702301) (lf 6493947545257412608012) (lf 53332555702301) (lf 53332555702301)) (node (lf 3227927) (lf 6789194535126662774806) (lf 3227927) (lf 3227927))) (node (node (lf 10625756950164750401552) (lf 102262634922012) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 140200551866543) (lf 981886981401952314) (lf 140200551866543) (lf 140200551866543)) (node (lf 130307766132901) (lf 891789698342109196) (lf 130307766132901) (lf 130307766132901)) (node (lf 3457357) (lf 7969840201240773361690) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1646745) (lf 3539327) (lf 792724800190939174) (lf 1646745)) (node (lf 26941055082509) (lf 13690830878) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939107644646129676) (lf 9372026965513663807564) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449927759) (lf 7305766415188206534670) (lf 7449927759) (lf 7449927759))) (node (node (lf 29139004465171) (lf 1080963975053443126) (lf 8560172059089269456956) (lf 29139004465171)) (node (lf 132503030833297) (lf 1080958476085788716) (lf 132503030833297) (lf 132503030833297)) (node (lf 14564384919) (lf 990893079735795768) (lf 14564384919) (lf 14564384919)) (node (lf 8389369917) (lf 8560117993903508357140) (lf 8389369917) (lf 8389369917))) (node (node (lf 33537051025421) (lf 1080981567239487574) (lf 33537051025421) (lf 33537051025421)) (node (lf 34638710399003) (lf 837769594302578742) (lf 34638710399003) (lf 34638710399003)) (node (lf 69825498701915) (lf 720652912501719052) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244321) (lf 8117414151631694954518) (lf 3244321) (lf 3244321))) (node (node (lf 55528894308389) (lf 963882476215304220) (lf 55528894308389) (lf 55528894308389)) (node (lf 46734412161093) (lf 119860592590926) (lf 46734412161093) (lf 46734412161093)) (node (lf 1908841) (lf 7010429358823966933006) (lf 1908841) (lf 1908841)) (node (lf 3539285) (lf 8117540254620284813338) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 286727) (lf 3490135) (lf 6125057710773940551712) (lf 286727)) (node (lf 125906229502117) (lf 113255335444508) (lf 125906229502117) (lf 125906229502117)) (node (lf 918844288368394372) (lf 138552290541646) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 66528037642341) (lf 5682272792713718054926) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 2885787659) (lf 100059182235655) (lf 8560118003799113007142) (lf 2885787659)) (node (lf 90673421238059478307651596) (lf 15033171998) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130306960629957) (lf 1080977167783460942) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175194343) (lf 7305793436785970806798) (lf 16175194343) (lf 16175194343))) (node (node (lf 83418980732527781374738436) (lf 12482723847) (lf 1044938474622943292) (lf 83418980732527781374738436)) (node (lf 1080961229026295952) (lf 1144008871808794668) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 66526426882133) (lf 990910671921840216) (lf 66526426882133) (lf 66526426882133)) (node (lf 16980345020) (lf 846758100114833428) (lf 16980345020) (lf 16980345020))) (node (node (lf 51129505521685) (lf 1008926172224684122) (lf 51129505521685) (lf 51129505521685)) (node (lf 94905178124558541550600218) (lf 117659958689846) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 69825498701903) (lf 7969732107153134878732) (lf 69825498701903) (lf 69825498701903)) (node (lf 3227943) (lf 8117423158830949711894) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335435) (lf 3375461) (lf 6936804522011184791584) (lf 1335435)) (node (lf 8486322024707362447494) (lf 1144031961552699420) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 8486466157489704943750) (lf 14362280022) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 893003) (lf 7010456380421731205134) (lf 893003) (lf 893003))) (node (node (lf 774698310208405636) (lf 1105950) (lf 855780692532379696) (lf 774698310208405636)) (node (lf 8707709976289488486564) (lf 117653516222494) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100949364644899552838074382) (lf 1080983764853276756) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7583965233) (lf 8117243013746342936596) (lf 7583965233) (lf 7583965233))) (node (node (lf 963870385950048390) (lf 15301910628) (lf 107758448410692) (lf 963870385950048390)) (node (lf 93091568025196665124454420) (lf 139649654702126) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1008925627905540248) (lf 5903624713299868942348) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8389599329) (lf 8560262109091584475156) (lf 8389599329) (lf 8389599329))) (node (node (lf 18144022421519) (lf 139646903238776) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723570860077) (lf 1035927977907241014) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690018385) (lf 6936804511016068513804) (lf 53332690018385) (lf 53332690018385)) (node (lf 3473717) (lf 7231844337501482516506) (lf 3473717) (lf 3473717)))) (node (node (node (lf 319495) (lf 3482023) (lf 882793493264105504) (lf 319495)) (node (lf 11879653541) (lf 1080958476085461022) (lf 11879653541) (lf 11879653541)) (node (lf 15638143177) (lf 126459138850916) (lf 15638143177) (lf 15638143177)) (node (lf 130857723052202) (lf 6936723447322287325198) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1187857) (lf 1026915279751708679) (lf 7969849224932702535736) (lf 1187857)) (node (lf 105015240155279) (lf 1080987063388209182) (lf 105015240155279) (lf 105015240155279)) (node (lf 101553901283135817486237712) (lf 8855446079352376918102) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8389599349) (lf 7010483405318030360596) (lf 8389599349) (lf 8389599349))) (node (node (lf 12416393365) (lf 17046757502) (lf 12416393365) (lf 12416393365)) (node (lf 11437260579666835947558) (lf 12080578612) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 53332555817037) (lf 6493929530858903093260) (lf 53332555817037) (lf 53332555817037)) (node (lf 3293449) (lf 6936696430122569564182) (lf 3293449) (lf 3293449))) (node (node (lf 86441664234464075638292494) (lf 1144008871808172060) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 34638576148511) (lf 927843783457488954) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101296800) (lf 855760900383555596) (lf 15101296800) (lf 15101296800)) (node (lf 3506491) (lf 792718203121172506) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1253511) (lf 3416479) (lf 792723699739787300) (lf 1253511)) (node (lf 12550774955) (lf 100063611633694) (lf 12550774955) (lf 12550774955)) (node (lf 14698504387) (lf 9298086866831360507980) (lf 14698504387) (lf 14698504387)) (node (lf 15906676941) (lf 828740402130911246) (lf 15906676941) (lf 15906676941))) (node (node (lf 11879587985) (lf 918833288956182580) (lf 8117540271112959230008) (lf 11879587985)) (node (lf 26941189365777) (lf 119858310889516) (lf 26941189365777) (lf 26941189365777)) (node (lf 102762974726248130400518164) (lf 9372081021903331885156) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139653413519542) (lf 792714903646765076) (lf 139653413519542) (lf 139653413519542))) (node (node (lf 119857170497674) (lf 1080977169327194190) (lf 119857170497674) (lf 119857170497674)) (node (lf 11511025036863824265240) (lf 8486529193584326639668) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 123709890977997) (lf 7969687071156861091852) (lf 123709890977997) (lf 123709890977997)) (node (lf 3375389) (lf 6936804516513626652694) (lf 3375389) (lf 3375389))) (node (node (lf 123156108083344) (lf 688156) (lf 123156108083344) (lf 123156108083344)) (node (lf 139650796044462) (lf 117661435084876) (lf 139650796044462) (lf 139650796044462)) (node (lf 1062977070777794724) (lf 8117540246923703418892) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3490127) (lf 8117423161029972967450) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 548875) (lf 3227993) (lf 8117306070738196004896) (lf 548875)) (node (lf 8412526040113556504708) (lf 113257751363612) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026932878649892996) (lf 15033172052) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 108807751488355205487591464) (lf 6936651389728249266190) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 11476770955) (lf 112159112134684) (lf 891803991993270310) (lf 11476770955)) (node (lf 103915728511147) (lf 983070) (lf 103915728511147) (lf 103915728511147)) (node (lf 990904631520952460) (lf 963883578008715342) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040911055) (lf 78071634460686) (lf 16040911055) (lf 16040911055))) (node (node (lf 810731505810817156) (lf 13825515598) (lf 990895278423507004) (lf 810731505810817156)) (node (lf 3557187619) (lf 102266258800686) (lf 3557187619) (lf 3557187619)) (node (lf 66526426865689) (lf 5903597691702104670220) (lf 66526426865689) (lf 66526426865689)) (node (lf 8523735135) (lf 855765299369590804) (lf 8523735135) (lf 8523735135))) (node (node (lf 33537050976269) (lf 1080983764853276679) (lf 33537050976269) (lf 33537050976269)) (node (lf 103916399583387) (lf 126456051843126) (lf 103916399583387) (lf 103916399583387)) (node (lf 69825364451415) (lf 7010510422517748121612) (lf 69825364451415) (lf 69825364451415)) (node (lf 3457325) (lf 891795195900248086) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597603) (lf 3506533) (lf 828750298675085344) (lf 1597603)) (node (lf 3825541159) (lf 1035953265466703900) (lf 3825541159) (lf 3825541159)) (node (lf 5973286983) (lf 125358956118106) (lf 5973286983) (lf 5973286983)) (node (lf 909387) (lf 693632414249074702) (lf 909387) (lf 909387))) (node (node (lf 918828891648401540) (lf 131950321729566) (lf 96763332132912) (lf 918828891648401540)) (node (lf 8707709976289488437388) (lf 138546787287070) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 113813011087502) (lf 1080989262411497556) (lf 113813011087502) (lf 113813011087502)) (node (lf 1085498367919587504) (lf 6789095454835348815892) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3825410071) (lf 16107217008) (lf 990899676470018116) (lf 3825410071)) (node (lf 101716973625493) (lf 100067638165556) (lf 101716973625493) (lf 101716973625493)) (node (lf 104576584825608357357961242) (lf 6936642381429482881036) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3195139) (lf 6493947550754970746902) (lf 3195139) (lf 3195139))) (node (node (lf 52229017165839) (lf 245788) (lf 52229017165839) (lf 52229017165839)) (node (lf 68723570810909) (lf 12482936890) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332689952801) (lf 828739302619283468) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408183) (lf 8117288053041151606810) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1368199) (lf 3473779) (lf 891800693458386976) (lf 1368199)) (node (lf 15637815465) (lf 11677319198) (lf 15637815465) (lf 15637815465)) (node (lf 6107537483) (lf 139653278580836) (lf 6107537483) (lf 6107537483)) (node (lf 7584194605) (lf 7969741115451901263886) (lf 7584194605) (lf 7584194605))) (node (node (lf 5435957263) (lf 11678031918) (lf 7969876246530466807864) (lf 5435957263)) (node (lf 105015105904783) (lf 1135039055815114782) (lf 105015105904783) (lf 105015105904783)) (node (lf 6107603027) (lf 9298239994716249522262) (lf 6107603027) (lf 6107603027)) (node (lf 8389566565) (lf 720657310548230164) (lf 8389566565) (lf 8389566565))) (node (node (lf 14564139161) (lf 1026932874152804428) (lf 14564139161) (lf 14564139161)) (node (lf 105015777091735) (lf 9371864822732938641460) (lf 105015777091735) (lf 105015777091735)) (node (lf 51133398294557) (lf 7231799293808627335180) (lf 51133398294557) (lf 51133398294557)) (node (lf 3162383) (lf 8117288050842128351254) (lf 3162383) (lf 3162383))) (node (node (lf 86441664369572064459407374) (lf 837769590141796380) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823216705567) (lf 927843785873408058) (lf 69823216705567) (lf 69823216705567)) (node (lf 1876069) (lf 882782498147827724) (lf 1876069) (lf 1876069)) (node (lf 3195205) (lf 7231952423892539605018) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1253509) (lf 3539325) (lf 7010591500505180471332) (lf 1253509)) (node (lf 11745452171) (lf 102260219002910) (lf 11745452171) (lf 11745452171)) (node (lf 44535388872717) (lf 1135019264605585484) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906480301) (lf 8560117990604973473806) (lf 15906480301) (lf 15906480301))) (node (node (lf 1812111379) (lf 1008905281503756340) (lf 7231979464182001549372) (lf 1812111379)) (node (lf 11216124826914795094032) (lf 131952938975276) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 48934106488855) (lf 972862188551864346) (lf 48934106488855) (lf 48934106488855)) (node (lf 66527500640313) (lf 6936804515414115024916) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 18143888236565) (lf 131950321729620) (lf 18143888236565) (lf 18143888236565)) (node (lf 11511308765289616048152) (lf 9372026952319524274228) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 123160135155916) (lf 6493974566855176880140) (lf 123160135155916) (lf 123160135155916)) (node (lf 3359007) (lf 7969822184643240591382) (lf 3359007) (lf 3359007))) (node (node (lf 11476967587) (lf 15301640220) (lf 11476967587) (lf 11476967587)) (node (lf 13356277955) (lf 126457528238156) (lf 13356277955) (lf 13356277955)) (node (lf 13208364209916567371814) (lf 8560280119092047478796) (lf 13208364209916567371814) (lf 13208364209916567371814)) (node (lf 3260753) (lf 882790195668746266) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 7010510433512864399392) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 126450682986524) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 118211393167559) (lf 983124) (lf 118211393167559) (lf 118211393167559)) (node (lf 1080992019110461608) (lf 7969669057857863204878) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 13624270987) (lf 125353251864604) (lf 7010591507102250238000) (lf 13624270987)) (node (lf 103915728511141) (lf 1135019264605519902) (lf 103915728511141) (lf 103915728511141)) (node (lf 1062970472097415308) (lf 9298140911126400680014) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16040714415) (lf 1044913185855619086) (lf 16040714415) (lf 16040714415))) (node (node (lf 47832447049751) (lf 1106004) (lf 972881979022901310) (lf 47832447049751)) (node (lf 1482805) (lf 117659421818926) (lf 1482805) (lf 1482805)) (node (lf 103972048137830297584074776) (lf 6936615359831718608908) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 17114710206) (lf 8560172037099036901396) (lf 17114710206) (lf 17114710206))) (node (node (lf 85837127663781805736280084) (lf 1144037459715145824) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 855787295844155546) (lf 139650191573046) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 69825364451359) (lf 6789194529629104635916) (lf 69825364451359) (lf 69825364451359)) (node (lf 3457327) (lf 972859989193064470) (lf 3457327) (lf 3457327)))) (node (node (node (lf 303109) (lf 3457383) (lf 846764697184600096) (lf 303109)) (node (lf 7046766629) (lf 1080990361923141660) (lf 7046766629) (lf 7046766629)) (node (lf 5973352521) (lf 138553095848026) (lf 5973352521) (lf 5973352521)) (node (lf 614443) (lf 7010483402019495477262) (lf 614443) (lf 614443))) (node (node (lf 81605370651179753903570950) (lf 139646903238686) (lf 7010609525898806263864) (lf 81605370651179753903570950)) (node (lf 34637904994319) (lf 1080981565829988382) (lf 34637904994319) (lf 34637904994319)) (node (lf 1071970524325265550) (lf 1144046255204073556) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 132506990739632) (lf 7969687075554907602964) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 5972893717) (lf 1106040) (lf 990910671452045392) (lf 5972893717)) (node (lf 103366442524820) (lf 113261777895476) (lf 103366442524820) (lf 103366442524820)) (node (lf 121510733373595) (lf 7969660049559096819724) (lf 121510733373595) (lf 121510733373595)) (node (lf 3449251) (lf 693636811356061718) (lf 3449251) (lf 3449251))) (node (node (lf 52228882915351) (lf 119852807471132) (lf 52228882915351) (lf 52228882915351)) (node (lf 139100906021037) (lf 125356808634426) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510321697) (lf 8560117989505461846028) (lf 6510321697) (lf 6510321697)) (node (lf 3211577) (lf 7010510430214329516058) (lf 3211577) (lf 3211577)))) (node (node (node (lf 204807) (lf 3449251) (lf 1044923081460154400) (lf 204807)) (node (lf 3020251171) (lf 12080021534) (lf 3020251171) (lf 3020251171)) (node (lf 6107521035) (lf 139653412798566) (lf 6107521035) (lf 6107521035)) (node (lf 8389501005) (lf 7010555459613533536270) (lf 8389501005) (lf 8389501005))) (node (node (lf 3288604689) (lf 963865986695086126) (lf 891813886658396216) (lf 3288604689)) (node (lf 131404458745999) (lf 98967589650476) (lf 131404458745999) (lf 131404458745999)) (node (lf 48933972369429) (lf 8855464095949909688410) (lf 48933972369429) (lf 48933972369429)) (node (lf 7852564533) (lf 7010501419716539875348) (lf 7852564533) (lf 7852564533))) (node (node (lf 50029725442067) (lf 112159112495180) (lf 50029725442067) (lf 50029725442067)) (node (lf 12819292311) (lf 1080962874132299828) (lf 12819292311) (lf 12819292311)) (node (lf 53332555767885) (lf 8117243009348296425484) (lf 53332555767885) (lf 53332555767885)) (node (lf 3293461) (lf 6936723451720333836310) (lf 3293461) (lf 3293461))) (node (node (lf 10625473221738958618640) (lf 1144014369366392860) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 69823216607263) (lf 8855401027962940342330) (lf 69823216607263) (lf 69823216607263)) (node (lf 107598678076773038304280612) (lf 8560172032700990390284) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260743) (lf 828747000140202010) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1384593) (lf 3441023) (lf 846766896207855652) (lf 1384593)) (node (lf 1417261) (lf 102262634922014) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947140) (lf 8855419052257054507084) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584211023) (lf 7969840194643703595022) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403111059) (lf 1144013269854748677) (lf 855787289602146364) (lf 10403111059)) (node (lf 132503030849705) (lf 8855355984270085161004) (lf 132503030849705) (lf 132503030849705)) (node (lf 12617996332616565440534) (lf 855785090914435128) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1007707) (lf 7969822183543728963604) (lf 1007707) (lf 1007707))) (node (node (lf 15944730714125) (lf 981902375437156438) (lf 15944730714125) (lf 15944730714125)) (node (lf 101717040758936) (lf 7600896327959819272246) (lf 101717040758936) (lf 101717040758936)) (node (lf 138553499295948) (lf 720652911562194956) (lf 138553499295948) (lf 138553499295948)) (node (lf 3522847) (lf 7305757412386998288406) (lf 3522847) (lf 3522847))) (node (node (lf 29140078338083) (lf 16912449564) (lf 29140078338083) (lf 29140078338083)) (node (lf 46734412128323) (lf 139651667968076) (lf 46734412128323) (lf 46734412128323)) (node (lf 128108608413863) (lf 6124985643284297842702) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424597) (lf 990876586591518746) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204359) (lf 3539291) (lf 792721500716531744) (lf 1204359)) (node (lf 127005875364007) (lf 139646433132572) (lf 127005875364007) (lf 127005875364007)) (node (lf 7896134315035445444742) (lf 123159664394326) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1080992018976014504) (lf 5903651735997144842254) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 42333143965709) (lf 139646432673799) (lf 8560118009296671146032) (lf 42333143965709)) (node (lf 130304812884133) (lf 1008919572671741982) (lf 130304812884133) (lf 130304812884133)) (node (lf 61029271347279) (lf 9372081009808703979598) (lf 61029271347279) (lf 61029271347279)) (node (lf 62129856716849) (lf 6789077440436839301140) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 819738705199775878) (lf 14630469639) (lf 990896377935134782) (lf 819738705199775878)) (node (lf 31339638464533) (lf 126455514972206) (lf 31339638464533) (lf 31339638464533)) (node (lf 123159866687688) (lf 8117206980551277395980) (lf 123159866687688) (lf 123159866687688)) (node (lf 8523817073) (lf 81370169344020) (lf 8523817073) (lf 8523817073))) (node (node (lf 18144022454295) (lf 126452763656294) (lf 18144022454295) (lf 18144022454295)) (node (lf 33539064504365) (lf 9371873831031705026614) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825364353055) (lf 7969786150348663422988) (lf 69825364353055) (lf 69825364353055)) (node (lf 3244337) (lf 6493974574551758274586) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1351813) (lf 3391851) (lf 7969849211738563002400) (lf 1351813)) (node (lf 11342766245) (lf 1144046255204073500) (lf 11342766245) (lf 11342766245)) (node (lf 14564270279) (lf 131956428636256) (lf 14564270279) (lf 14564270279)) (node (lf 1941675) (lf 720654012013346830) (lf 1941675) (lf 1941675))) (node (node (lf 927820697673220230) (lf 11543830572) (lf 846777891324133432) (lf 927820697673220230)) (node (lf 105015240155307) (lf 1008926169741606942) (lf 105015240155307) (lf 105015240155307)) (node (lf 44535523155985) (lf 8265123247394833252438) (lf 44535523155985) (lf 44535523155985)) (node (lf 811091) (lf 6051252713483388846100) (lf 811091) (lf 811091))) (node (node (lf 10805780631) (lf 16912539772) (lf 127550328914000) (lf 10805780631)) (node (lf 34638441930791) (lf 123157382692916) (lf 34638441930791) (lf 34638441930791)) (node (lf 120960977551514) (lf 5682272791614206427148) (lf 120960977551514) (lf 120960977551514)) (node (lf 3178761) (lf 8559982887014198624278) (lf 3178761) (lf 3178761))) (node (node (lf 34636696838159) (lf 138546786844700) (lf 34636696838159) (lf 34636696838159)) (node (lf 138551150198956) (lf 138550948364346) (lf 138551150198956) (lf 138551150198956)) (node (lf 6510223393) (lf 7969840193544191967244) (lf 6510223393) (lf 6510223393)) (node (lf 3359035) (lf 6936768489915630878746) (lf 3359035) (lf 3359035)))) (node (node (node (lf 598041) (lf 3187075) (lf 8560280130087163756576) (lf 598041)) (node (lf 3959775267) (lf 12214255646) (lf 3959775267) (lf 3959775267)) (node (lf 13758980235) (lf 16912449656) (lf 13758980235) (lf 13758980235)) (node (lf 16980517101) (lf 8560081961807954444302) (lf 16980517101) (lf 16980517101))) (node (node (lf 10805715087) (lf 1080959577006932014) (lf 972878680488017976) (lf 10805715087)) (node (lf 8781505959783715651726) (lf 112161729380396) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 51132995510293) (lf 1035953266674679908) (lf 51132995510293) (lf 51132995510293)) (node (lf 2089143) (lf 747678908312502292) (lf 2089143) (lf 2089143))) (node (node (lf 85231410240267290920763402) (lf 981897977390645326) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 66524279136309) (lf 963869284357554228) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718556749) (lf 6789095450437302304780) (lf 68725718556749) (lf 68725718556749)) (node (lf 3277079) (lf 6936768487716607623190) (lf 3277079) (lf 3277079))) (node (node (lf 10805772432) (lf 1135009369000722460) (lf 10805772432) (lf 10805772432)) (node (lf 140200551833775) (lf 9371927876426256826426) (lf 140200551833775) (lf 140200551833775)) (node (lf 128108474179749) (lf 972854491232206860) (lf 128108474179749) (lf 128108474179749)) (node (lf 3490125) (lf 8117414153830718210074) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1646761) (lf 95666437472284) (lf 8560081975002093977638) (lf 1646761)) (node (lf 33538393350157) (lf 13825064990) (lf 33538393350157) (lf 33538393350157)) (node (lf 100344827939109294114897932) (lf 1135019264605880396) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449927727) (lf 855761999895183374) (lf 7449927727) (lf 7449927727))) (node (node (lf 29139004497941) (lf 1080963975187660854) (lf 7969885255928744820796) (lf 29139004497941)) (node (lf 797232803100295312) (lf 9298122878036193493036) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14430036119) (lf 990893081346408504) (lf 14430036119) (lf 14430036119)) (node (lf 114852565098911132447113276) (lf 7010609506107596963860) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 51129237069837) (lf 1080981567373705302) (lf 51129237069837) (lf 51129237069837)) (node (lf 34638576115755) (lf 9297996782744185028662) (lf 34638576115755) (lf 34638576115755)) (node (lf 53332690034719) (lf 8560009903114404757516) (lf 53332690034719) (lf 53332690034719)) (node (lf 3277089) (lf 846759199626461206) (lf 3277089) (lf 3277089))) (node (node (lf 55528894341157) (lf 981896874993221660) (lf 55528894341157) (lf 55528894341157)) (node (lf 55530505183301) (lf 123159127523406) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129454243941) (lf 666610815545278478) (lf 62129454243941) (lf 62129454243941)) (node (lf 3359063) (lf 972862188216320026) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 548871) (lf 3539287) (lf 6493992592248802672672) (lf 548871)) (node (lf 6641602578041397330052) (lf 963883575726948380) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8412634141899923931268) (lf 139651802185806) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129454227529) (lf 5903633721598635327502) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1812062219) (lf 1089564) (lf 7969840207837843128358) (lf 1812062219)) (node (lf 90673421238057828838834188) (lf 15301640222) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121509793800333) (lf 1135020364117213262) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114734831) (lf 882783597659455502) (lf 17114734831) (lf 17114734831))) (node (node (lf 83418980840614172431630340) (lf 1080966174076698682) (lf 8117540273311982485564) (lf 83418980840614172431630340)) (node (lf 1080961228892078224) (lf 9372080991117006307372) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 48934106603545) (lf 5460875833932270125068) (lf 48934106603545) (lf 48934106603545)) (node (lf 139104060407996) (lf 8560136008302017871892) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 33537319477261) (lf 1026940570734198874) (lf 33537319477261) (lf 33537319477261)) (node (lf 94905178115550791936065562) (lf 119858981978166) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332689936415) (lf 8117306059743079727116) (lf 53332689936415) (lf 53332689936415)) (node (lf 3260711) (lf 855766398881218582) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597579) (lf 3391845) (lf 7010591498306157215776) (lf 1597579)) (node (lf 8486322024707295297670) (lf 1080983764853276700) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1646665) (lf 138552827412566) (lf 1646665) (lf 1646665)) (node (lf 892971) (lf 693632413309550606) (lf 892971) (lf 892971))) (node (node (lf 918813498284261508) (lf 113258623778846) (lf 8117450194722365145136) (lf 918813498284261508)) (node (lf 8707655931444491223180) (lf 123151745450014) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 113813078204559) (lf 1135026961187029076) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507192074417) (lf 675621314274443284) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1253401) (lf 15301640199) (lf 1044942872669454404) (lf 1253401)) (node (lf 93091568025198314593222676) (lf 9298077843139431333934) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 123159866572952) (lf 6051198665889813790732) (lf 123159866572952) (lf 123159866572952)) (node (lf 8389533793) (lf 990873288190951444) (lf 8389533793) (lf 8389533793))) (node (node (lf 34636831121431) (lf 139647037456504) (lf 34636831121431) (lf 34636831121431)) (node (lf 68723570860061) (lf 1144014369366933558) (lf 68723570860061) (lf 68723570860061)) (node (lf 6510338137) (lf 7010591487311040937996) (lf 6510338137) (lf 6510338137)) (node (lf 3506485) (lf 7305631313796454940698) (lf 3506485) (lf 3506485)))) (node (node (node (lf 581639) (lf 3359091) (lf 8117450185926272122912) (lf 581639)) (node (lf 12416524453) (lf 94566053412894) (lf 12416524453) (lf 12416524453)) (node (lf 1663051) (lf 131956697071716) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 7010510423617259749390) (lf 1941613) (lf 1941613))) (node (node (lf 1140973581) (lf 1080958476085460999) (lf 8117423177522647384120) (lf 1140973581)) (node (lf 131404458762415) (lf 1144037459110920222) (lf 131404458762415) (lf 131404458762415)) (node (lf 101553901350691461298454544) (lf 9371954913417183887446) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8121131109) (lf 720657309608706068) (lf 8121131109) (lf 8121131109))) (node (node (lf 14563877013) (lf 112159112200268) (lf 14563877013) (lf 14563877013)) (node (lf 11437260579666835947542) (lf 138550545711156) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 53332555816989) (lf 6789077436038792790028) (lf 53332555816989) (lf 53332555816989)) (node (lf 3326217) (lf 7010483406417541988374) (lf 3326217) (lf 3326217))) (node (node (lf 86441664369572614550798358) (lf 11677319196) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 69823216705591) (lf 7896134307331279798330) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101264032) (lf 7969849200743446724620) (lf 15101264032) (lf 15101264032)) (node (lf 3522875) (lf 8560081968405024210970) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1384583) (lf 3441021) (lf 7969786163542802956324) (lf 1384583)) (node (lf 11611234443) (lf 1144014369366392862) (lf 11611234443) (lf 11611234443)) (node (lf 8043708269824413548682) (lf 9371873843126332932172) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906676909) (lf 7969822180245194080270) (lf 15906676909) (lf 15906676909))) (node (node (lf 792721505079378060) (lf 98964972666932) (lf 972878680890736696) (lf 792721505079378060)) (node (lf 62125695688749) (lf 123156845821996) (lf 62125695688749) (lf 62125695688749)) (node (lf 1761367) (lf 9372081028500401651824) (lf 1761367) (lf 1761367)) (node (lf 8121032793) (lf 8117360107336654782484) (lf 8121032793) (lf 8121032793))) (node (node (lf 119859250946194) (lf 113258624122958) (lf 119859250946194) (lf 119859250946194)) (node (lf 11511308765289750364184) (lf 8855464075059188760628) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 139103322218715) (lf 8117261023746805940236) (lf 139103322218715) (lf 139103322218715)) (node (lf 3440925) (lf 7010591492808599076886) (lf 3440925) (lf 3440925))) (node (node (lf 2617548835) (lf 14362001436) (lf 2617548835) (lf 2617548835)) (node (lf 139650796011694) (lf 119860458373196) (lf 139650796011694) (lf 139650796011694)) (node (lf 129757741613220) (lf 972854491634925580) (lf 129757741613220) (lf 129757741613220)) (node (lf 3178833) (lf 855768597904474138) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 286739) (lf 3277145) (lf 6494001599448057430048) (lf 286739)) (node (lf 8412526040113757855876) (lf 1135020364117164060) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1630279) (lf 15301640276) (lf 1630279) (lf 1630279)) (node (lf 132506789404901) (lf 7010438366023221690382) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 13624254603) (lf 8926167068) (lf 91265773994022) (lf 13624254603)) (node (lf 97318390292621) (lf 16912449566) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062962225558880396) (lf 9298122896727891165262) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040911023) (lf 1044913185855504398) (lf 16040911023) (lf 16040911023))) (node (node (lf 98966046916740) (lf 13825064967) (lf 882809986878046270) (lf 98966046916740)) (node (lf 3959873587) (lf 112161863598126) (lf 3959873587) (lf 3959873587)) (node (lf 103972048137830297584173128) (lf 6124958620587021942796) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 8523604031) (lf 7969876226739257507860) (lf 8523604031) (lf 8523604031))) (node (node (lf 51129237020685) (lf 119855693889626) (lf 51129237020685) (lf 51129237020685)) (node (lf 105015911211163) (lf 131953610063926) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909938719) (lf 7969741114352389636108) (lf 52232909938719) (lf 52232909938719)) (node (lf 3506477) (lf 82469680971798) (lf 3506477) (lf 3506477)))) (node (node (node (lf 7158066364012550996100) (lf 3359079) (lf 7010609512704666730528) (lf 7158066364012550996100)) (node (lf 7046766631) (lf 1080989262411497500) (lf 7046766631) (lf 7046766631)) (node (lf 7047028807) (lf 126458467762266) (lf 7047028807) (lf 7047028807)) (node (lf 909355) (lf 6493974567954688507918) (lf 909355) (lf 909355))) (node (node (lf 1171471) (lf 131948911771655) (lf 990888681353740336) (lf 1171471)) (node (lf 1433647) (lf 139646433132574) (lf 1433647) (lf 1433647)) (node (lf 1071970524325265550) (lf 125352379449428) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1085498367919587504) (lf 6936669407425293664276) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5972893719) (lf 16107044871) (lf 8560280149878373056580) (lf 5972893719)) (node (lf 103915996881045) (lf 102266661453876) (lf 103915996881045) (lf 103915996881045)) (node (lf 104576584825608357357895706) (lf 7010429357724455305228) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3227907) (lf 6789095455934860443670) (lf 3227907) (lf 3227907))) (node (node (lf 52231030448159) (lf 112155286552604) (lf 52231030448159) (lf 52231030448159)) (node (lf 68723570745373) (lf 117660227125306) (lf 68723570745373) (lf 68723570745373)) (node (lf 6510338081) (lf 7969822179145682452492) (lf 6510338081) (lf 6510338081)) (node (lf 3424567) (lf 720660609083113498) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1630343) (lf 3506547) (lf 972865486348484640) (lf 1630343)) (node (lf 15637881001) (lf 95663149137950) (lf 15637881001) (lf 15637881001)) (node (lf 5167996939) (lf 131956831289446) (lf 5167996939) (lf 5167996939)) (node (lf 8389501029) (lf 747675609777618958) (lf 8389501029) (lf 8389501029))) (node (node (lf 2214731789) (lf 11677319175) (lf 8117450199120411656248) (lf 2214731789)) (node (lf 105015105872015) (lf 139646433427486) (lf 105015105872015) (lf 105015105872015)) (node (lf 5704933443) (lf 1144031961552978006) (lf 5704933443) (lf 5704933443)) (node (lf 8389566549) (lf 8560009907512451268628) (lf 8389566549) (lf 8389566549))) (node (node (lf 1269787) (lf 1026932871938015239) (lf 1269787) (lf 1269787)) (node (lf 12819308727) (lf 9371873829932193398836) (lf 12819308727) (lf 12819308727)) (node (lf 68725718605901) (lf 7305586270103599759372) (lf 68725718605901) (lf 68725718605901)) (node (lf 3244303) (lf 720658410059857942) (lf 3244303) (lf 3244303))) (node (node (lf 1318945) (lf 12214255644) (lf 1318945) (lf 1318945)) (node (lf 34638307647519) (lf 9371873833230728282170) (lf 34638307647519) (lf 34638307647519)) (node (lf 59930430971941) (lf 7969876222341210996748) (lf 59930430971941) (lf 59930430971941)) (node (lf 3227973) (lf 828746999200677914) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1384581) (lf 3359103) (lf 7231952429390097743908) (lf 1384581)) (node (lf 12550758563) (lf 963872580610506782) (lf 12550758563) (lf 12550758563)) (node (lf 51132727140365) (lf 1144026463994544204) (lf 51132727140365) (lf 51132727140365)) (node (lf 1957999) (lf 7010609502809062080526) (lf 1957999) (lf 1957999))) (node (node (lf 1812127763) (lf 1026919680013271092) (lf 855787288662622268) (lf 1812127763)) (node (lf 11216124826914660876304) (lf 11543707692) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 52232641372183) (lf 972865487086747680) (lf 52232641372183) (lf 52232641372183)) (node (lf 13872496542763149099064) (lf 7010591491709087449108) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 18143888236557) (lf 8926462036) (lf 18143888236557) (lf 18143888236557)) (node (lf 833265998702641304) (lf 1144013269855305780) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 138553499295962) (lf 6789122472035066576908) (lf 138553499295962) (lf 138553499295962)) (node (lf 3408159) (lf 828744801116946454) (lf 3408159) (lf 3408159))) (node (node (lf 11476983971) (lf 15435874332) (lf 11476983971) (lf 11476983971)) (node (lf 13624713411) (lf 131955086458956) (lf 13624713411) (lf 13624713411)) (node (lf 13208364209366475784230) (lf 5534689832924518449166) (lf 13208364209366475784230) (lf 13208364209366475784230)) (node (lf 3342673) (lf 8117459189826991996954) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1335429) (lf 3440987) (lf 747685505382268960) (lf 1335429)) (node (lf 100617059377319) (lf 131948912214044) (lf 100617059377319) (lf 100617059377319)) (node (lf 118211393151171) (lf 16912449620) (lf 118211393151171) (lf 118211393151171)) (node (lf 8855486620552901755048) (lf 8117243010447808053262) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11476885643) (lf 131950321729564) (lf 7969822198936891752496) (lf 11476885643)) (node (lf 103915728511117) (lf 113255335444510) (lf 103915728511117) (lf 103915728511117)) (node (lf 1695823) (lf 9371927887421373104206) (lf 1695823) (lf 1695823)) (node (lf 9372026984762097385646) (lf 5682272796012252938260) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 84022336846697872777953286) (lf 14362386518) (lf 104459913527358) (lf 84022336846697872777953286)) (node (lf 29140480991253) (lf 119858445107246) (lf 29140480991253) (lf 29140480991253)) (node (lf 103972048137830297449857048) (lf 7010402336126691033100) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8523849849) (lf 8117459186528457113620) (lf 8523849849) (lf 8523849849))) (node (node (lf 85837127663781805736280076) (lf 1080989262411497479) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 103366643761306) (lf 918834387595395126) (lf 103366643761306) (lf 103366643761306)) (node (lf 69825364418639) (lf 6936768482219049484300) (lf 69825364418639) (lf 69825364418639)) (node (lf 3522863) (lf 990874387702579222) (lf 3522863) (lf 3522863)))) (node (node (node (lf 565253) (lf 3506535) (lf 8560136014899087638560) (lf 565253)) (node (lf 3825606697) (lf 126451891093532) (lf 3825606697) (lf 3825606697)) (node (lf 7047094345) (lf 139652607492186) (lf 7047094345) (lf 7047094345)) (node (lf 109412288176133264657432618) (lf 720654011073822734) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 81605370723237347941498886) (lf 139647037456414) (lf 846777890384609336) (lf 81605370723237347941498886)) (node (lf 91277957943850287122169894) (lf 117655797940254) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535523156041) (lf 138546787582036) (lf 44535523156041) (lf 44535523156041)) (node (lf 958563) (lf 8117261028144852451348) (lf 958563) (lf 958563))) (node (node (lf 3825475609) (lf 16912449541) (lf 118753564754000) (lf 3825475609)) (node (lf 101167217803412) (lf 12080283700) (lf 101167217803412) (lf 101167217803412)) (node (lf 14765744330) (lf 8117234002149041668108) (lf 14765744330) (lf 14765744330)) (node (lf 3514795) (lf 7969687076654419230742) (lf 3514795) (lf 3514795))) (node (node (lf 34636696870927) (lf 126450682544156) (lf 34636696870927) (lf 34636696870927)) (node (lf 139100905971885) (lf 126456320278586) (lf 139100905971885) (lf 139100905971885)) (node (lf 6510288977) (lf 7010609501709550452748) (lf 6510288977) (lf 6510288977)) (node (lf 3227961) (lf 8117315074638915878938) (lf 3227961) (lf 3227961)))) (node (node (node (lf 335879) (lf 3473785) (lf 8117540257918819696672) (lf 335879)) (node (lf 3959791659) (lf 1080962874132037662) (lf 3959791659) (lf 3959791659)) (node (lf 13893214411) (lf 16107110512) (lf 13893214411) (lf 13893214411)) (node (lf 8389500973) (lf 792711605111881742) (lf 8389500973) (lf 8389500973))) (node (node (lf 5436088337) (lf 981880385204600878) (lf 7969885253729721565240) (lf 5436088337)) (node (lf 7010555477762724118670) (lf 8855247897879028072492) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 51133264076869) (lf 1144034160576233562) (lf 51133264076869) (lf 51133264076869)) (node (lf 7852433461) (lf 6789149498030877360148) (lf 7852433461) (lf 7852433461))) (node (node (lf 50029725442059) (lf 1144026464464650316) (lf 50029725442059) (lf 50029725442059)) (node (lf 12282290327) (lf 98964100251700) (lf 12282290327) (lf 12282290327)) (node (lf 68725987057749) (lf 675616916227932172) (lf 68725987057749) (lf 68725987057749)) (node (lf 3162391) (lf 7305658333195195957270) (lf 3162391) (lf 3162391))) (node (node (lf 87046200935750735069642768) (lf 12482723868) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 105015911309487) (lf 9371909862027747311674) (lf 105015911309487) (lf 105015911309487)) (node (lf 107598678076771388835266596) (lf 7969885229540465754124) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3375437) (lf 7010609509406131847194) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1646737) (lf 3473791) (lf 8560172045895129923620) (lf 1646737)) (node (lf 24741897609229) (lf 1135009369000722462) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344237589254090412032012) (lf 9298140910026889052236) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7584210991) (lf 8117414147233648443406) (lf 7584210991) (lf 7584210991))) (node (node (lf 84672462880915) (lf 1144013269854748679) (lf 8117450201319434911804) (lf 84672462880915)) (node (lf 132503030849681) (lf 8855364991469339918380) (lf 132503030849681) (lf 132503030849681)) (node (lf 14564384967) (lf 972878681226281016) (lf 14564384967) (lf 14564384967)) (node (lf 1007675) (lf 8117396136133673811988) (lf 1007675) (lf 1007675))) (node (node (lf 33537051025429) (lf 981902375571374166) (lf 33537051025429) (lf 33537051025429)) (node (lf 101716906541208) (lf 837769591886659638) (lf 101716906541208) (lf 101716906541208)) (node (lf 53332690034775) (lf 7969714092754625363980) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178785) (lf 846759198686937110) (lf 3178785) (lf 3178785))) (node (node (lf 55528357404707) (lf 17046683676) (lf 55528357404707) (lf 55528357404707)) (node (lf 55530505150531) (lf 13825114190) (lf 55530505150531) (lf 55530505150531)) (node (lf 131407143297191) (lf 6789068429939049660430) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473749) (lf 84668704227354) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 8117360113933724549152) (lf 1335431)) (node (lf 6715398561535624495238) (lf 981902372551442460) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8486430125394151096454) (lf 125358687682646) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909421) (lf 6125012664882062114830) (lf 909421) (lf 909421))) (node (node (lf 42334217805837) (lf 245765) (lf 846773492338098224) (lf 42334217805837)) (node (lf 130303739076749) (lf 113257751363614) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232238784527) (lf 1080981565829988436) (lf 52232238784527) (lf 52232238784527)) (node (lf 7584161873) (lf 6936651393026784149524) (lf 7584161873) (lf 7584161873))) (node (node (lf 963853893275631750) (lf 15033171973) (lf 891820483728162884) (lf 963853893275631750)) (node (lf 33538661720085) (lf 131953073193006) (lf 33538661720085) (lf 33538661720085)) (node (lf 1008925627905540248) (lf 639588119208902668) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8523817057) (lf 1044916484390387732) (lf 8523817057) (lf 8523817057))) (node (node (lf 18144022454287) (lf 1144046255204073479) (lf 18144022454287) (lf 18144022454287)) (node (lf 33539064504349) (lf 9371909859828724056118) (lf 33539064504349) (lf 33539064504349)) (node (lf 105785658228184424395685918) (lf 8117360102938608271372) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3309873) (lf 6789122479731647971354) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1613957) (lf 3457387) (lf 8117423164328507850784) (lf 1613957)) (node (lf 11879653543) (lf 139646433427484) (lf 11879653543) (lf 11879653543)) (node (lf 15638012103) (lf 15033368672) (lf 15638012103) (lf 15638012103)) (node (lf 1958091) (lf 8560009904213916385294) (lf 1958091) (lf 1958091))) (node (node (lf 7600842263877932630150) (lf 918828887084204039) (lf 8560136028093227171896) (lf 7600842263877932630150)) (node (lf 97318524510351) (lf 119854821228574) (lf 97318524510351) (lf 97318524510351)) (node (lf 62128917192783) (lf 8855419057754612645974) (lf 62128917192783) (lf 62128917192783)) (node (lf 811059) (lf 6493974571253223391252) (lf 811059) (lf 811059))) (node (node (lf 12416393367) (lf 17046683653) (lf 8560280160873489334360) (lf 12416393367)) (node (lf 34638441930775) (lf 125356405981236) (lf 34638441930775) (lf 34638441930775)) (node (lf 14698496154) (lf 5903633720499123699724) (lf 14698496154) (lf 14698496154)) (node (lf 3211529) (lf 6125039690877872898070) (lf 3211529) (lf 3211529))) (node (node (lf 52228882882575) (lf 139646432690204) (lf 52228882882575) (lf 52228882882575)) (node (lf 138551150149804) (lf 139650460008506) (lf 138551150149804) (lf 138551150149804)) (node (lf 123709890961569) (lf 8117414146134136815628) (lf 123709890961569) (lf 123709890961569)) (node (lf 3391803) (lf 792718202181648410) (lf 3391803) (lf 3391803)))) (node (node (node (lf 598057) (lf 3219847) (lf 1044923081460269088) (lf 598057)) (node (lf 3959775243) (lf 927841584031383582) (lf 3959775243) (lf 3959775243)) (node (lf 13893198019) (lf 17046683768) (lf 13893198019) (lf 13893198019)) (node (lf 16175177933) (lf 6936804512115580141582) (lf 16175177933) (lf 16175177933))) (node (node (lf 11879456911) (lf 95666438078510) (lf 990893079265935416) (lf 11879456911)) (node (lf 8781505959783715618958) (lf 113261241024556) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 102762974726248130400632900) (lf 9372026978707803340900) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1892567) (lf 6789194534027151147028) (lf 1892567) (lf 1892567))) (node (node (lf 120409073868947) (lf 981897977524863054) (lf 120409073868947) (lf 120409073868947)) (node (lf 66524279136297) (lf 9298122882434240004148) (lf 66524279136297) (lf 66524279136297)) (node (lf 51132995575837) (lf 6936669403027247153164) (lf 51132995575837) (lf 51132995575837)) (node (lf 3293463) (lf 792716003158392854) (lf 3293463) (lf 3293463))) (node (node (lf 123156108083344) (lf 1144016568389681180) (lf 123156108083344) (lf 123156108083344)) (node (lf 105015844192430) (lf 9298167921729048674362) (lf 105015844192430) (lf 105015844192430)) (node (lf 130307497435301) (lf 990868890010124300) (lf 130307497435301) (lf 130307497435301)) (node (lf 3408207) (lf 846761398649716762) (lf 3408207) (lf 3408207)))) (node (node (node (lf 7379454317793767374980) (lf 95666571690012) (lf 6936804525309719674918) (lf 7379454317793767374980)) (node (lf 33538124849165) (lf 688158) (lf 33538124849165) (lf 33538124849165)) (node (lf 121509793849541) (lf 9372081008709192351820) (lf 121509793849541) (lf 121509793849541)) (node (lf 8523735119) (lf 7969849201842958352398) (lf 8523735119) (lf 8523735119))) (node (node (lf 46731190542357) (lf 100064484589622) (lf 8117459208518689669180) (lf 46731190542357)) (node (lf 1080961229026328744) (lf 8855419034664868462636) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 118761685827734) (lf 972881979761164350) (lf 118761685827734) (lf 118761685827734)) (node (lf 139104127525053) (lf 846758099175309332) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 51131384569883) (lf 117656670634070) (lf 51131384569883) (lf 51131384569883)) (node (lf 34638576115739) (lf 112162400469046) (lf 34638576115739) (lf 34638576115739)) (node (lf 53332690001999) (lf 6493992581253686394892) (lf 53332690001999) (lf 53332690001999)) (node (lf 3195173) (lf 7305766419586253045782) (lf 3195173) (lf 3195173))) (node (node (lf 88253503491431971867082756) (lf 1080976068271767580) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55531042086981) (lf 125358150811726) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500755045) (lf 7969660050658608447502) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408215) (lf 990876586725834778) (lf 3408215) (lf 3408215)))))))
set_option maxRecDepth 524288 in
private def p30594 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x119a94ac3f1083d4a4e04a80bca08f09ac1eb82dc991f012402682da98ef166c64742838ca607f41414c6da08e17448064a1b9b923c2c0c0903e9403286c5008c6d0a9a31da948c16d0302359a947c689251b115c258528ba51606140c48d38a5173c9c0c08deaa51335cc762818f207d4a1e78e8e0309363c62942ce83222e126c88952839c5a380c0ba8d1ea5033eb47a681b11c7528a600d801d02c9286e50d855f0aa2329a50dca1b0a9228a27f5cf111fd605d46e8527f951e31040e989f4a4fb172c33e82130bd91ef609991b48e771cec3de478d908a1e3293dc039007e125293cc451229149de01d803d067149d67ce8ebf02ea35b2939c6890965455612d9154a4e30a34322526f8d121ac2936c4d30b1a14b23f1c8450fc549ae9348d7102ea3e82934c16d0302357a933c6850d55499637b825b07860e02415c321105621143d25263807200f41798261054d498641488550f15497e32086b0a4bb1e543e1517da2fa1b0a3c8c8710f21496e15f82c507314966345826b07ae0b82840c06b00de0bf2830c03d007e418484285d1210120ce41988550fc1495e422882aa4ab0f4c5b952538cf217aa3a0c8510e82018240dc4c710360182928ca4d079629a2927c82910aa219a926c8090eaf21743ab524b8ef6076291cc1492471212643288490d854926276895a8ea7217c3a9524781d604628d7c14102391ede3db879c8e9346bc3a447af90aa1eba922c6d51097215442586c2901b2144406474d90ba1d32921c8350f85490627891cb0bd548fe3f4923d90be1d2291dc14b2473039403f52378fe2138291ac5170e8701843a1880e9037206c3a05233901a206e42887ea8f0321443c041698b1a134c296881b10461f1443c83850c5e1c420b3c1690046059a918c257074a0e12917c68b05b948b61c292290a6548ae11881fea4531f1c3e5881c9003215440047e590461f928c4c6f702b215448c452278f961f1a912c7b1106b211441a51c78dee0f1c8e352238dee0c3c1e28380a44345c4430521f89a615dc29551cd8b96473290ec21d05b5486e06f80bc869304541a45219882217aa90bc65d0e0545b62ad8659013e45b290ac24b06ed484e04f83ff08f5484622b848aa41b48341cb47638eee21743b1520f8e860182906c6430a79482e3bd87b790a21eda3ddc81f0f75482626984f2a40f0f6c38a52058bea186239dc73b0f11480e32f86aaa4031a2c358483f907e18da8ffc66108c247aa431c5670e091cce3998862a3fb198424851fb84d619128fcc26b07b60e628fbc26b07b60e42409c871102547d634486aaa3e71a1c38a51f18d1246a28f7c0af0391148607a81248a3b140c27943038a3a01ec29042ff860601d417f51ed8cc20efa8f5c6890c8947a6231845f005d106e20d84aa8bdf172c2f751e7848608f42f1483b8e7620ec31b51e58c6e2184438883aa3c708fc16082fc8e6f1cdc40d51e190ca20528efc09902be1194017445d88ba1164017516fa2de20528eec02b02c9476e2fe85ec8fb721143ed51d98ad645828ebc64d0976112404f8478a3ab19b48d451d3899a152429551d18cc6178a8e7c26b05b91e5e33391a88e731ce43cb437386e618da8e6c4110bdd472e41a88451005472631b8819108a20fa8e3c30f0701471612d830f0711470e40988710fad47060a68376a37f1a9434f90b2a37b204c43888608f2b21143ca51bb818603040118073023d46e610f868f044546de026821f0d1e46428dac36b00c21ee43a1c8430e8546ce1f6841ea3631d4c8d7c85f0ef10576000800302b946b608e86e3023d029634580ad014a197c047826d0c89467e2fa843f233d46ae2fb8644a09707ac1045045809e0fc422b841ca087410c21584292089410e8258431208546a61328644a34f1a3422b8644a33709848cd5005845608c4802519f809a467a084c0f3021146961ef869307c5468e11b8364a343116c322519f844600b4210519d829207728cdc68f05b5415635086a520a94666194836ea32f464c053866d0549465607081dca32700e4052477f90be1dfa8c8c23d009a07ac111518f85824636026823f04491efe3df88650edd1aee37886b90a5e0e0c40986bb0e76218437e46b98de21ef43e2873b0e6e218440d852d0a5e1ae431286fca3170f2405881c8a3130e1c3608530a30f07f41d48734a30b198c38151838de60f4c3885181a2fe1bf4430873b0f7a211c1c086330d8545fe31086270d860e048bec84b10aa1f028bdc0f1021d45e637983cd22be456438847358abe0ffc369809f0b92175c41487350f161f648bbc2870c6a11ea28fc0730a3d45d6265850309e145ce8a6853f08ca107a8b8c8710f7945be3998872a2db12e42248478850f196414351538b921b543299152a2d719a42b65169902613341ff873b0fe2137a8b3c75b10a21d3a8b2c1f305c60a0a8b1c45b0a7945863348706a2bf1bcc1e681510746095c1c2515d82b60e228adc4610a6d4566439915790ca1efa143c09f050d45561858380a2a707f42eb51518886186a8a7c74d10ba1f9a8a6c4610a7d20f631b887306e7219441e437186e601e41b8514b861e0e1a8a4c6f5099a152c29551478dea056c1c2486f90e221ba0f1c09f032d07860f0807303c510961f88424a28b15fc2248411094518560398079060d184e309807d0c29) (ReplayFast.packedGroup 6 0x1414279535f822a104427a535d827604729adc81d0e6e489c43c91450c5e460a9acc2050bc54d5e40b8737109621e43149182a6ab084c93e9225a44a0d129a9c3ab0df94d462e5884aa38b1a0c8e2534f84e20e529a6c4850c89488e12b83a524454d2e3a28860a6934bf4279451d822a132c28e52e78c664b9a9a3c64305514d1608a9208a6870c3c1c153418282048a99fc77510394cf61208224a67718f41c853398c820e4299bc38f0c894cd60a5852700ee0792999c14906e94cc60a88382a65f0e2c0b3532d9f2a0694748532b853a1912994c13d02394c9e10293258cce179a991c30b070d4c8612b8384a63f132c26f531d87160f8a98dc39704d60f9a98cc09301854c5e1328390a62b02348c9526d88b649b2989c5510a5d4c462b285c4a61f1da40cb530d8dae212a985c7cb0fd54c2692b85d2a60f15140a981e2a60b1cdc296530382020eb427186fd0ff221aa980c3ed08394bfe1ff84df08ea1f6c3fb529b82a24a6a97ec8050d854bee36384d30a0a4b8a97cc56b25754bde9148814a5eb047401180c28f9b1f3420052f387361c0a20ac07b229a105428c84ff235b03d48d652f183ba171a977c46d1bcd4bb61d686fca5d7198c38052e9a2fe12ba973c7370d854b9633185e0a5c70ffc92352e1812202ea96fc14d0a4d1f9622884d3106220dc8f087e5100a14cc25281b109e909a616e82df04d2088a96ec4f125b7200440b52d98c4a1bf23cfc79f0e7d4b5e1358390a5ab0f343e38814a5a717fc37752d18122030a967c73f0f3e0bb2966c5ff2463194491850eb8dd61b9c8755141a282439a923c549248e20e2965c56b0b894b261028332a58f21cc962d1e110714b0e8de86fca583195c37e52bf82364af63ab8730a57719a438052b98122486a95bc09101794ad62b392b38a6e18ec38052b181ea058a957c457095521162a2844d10894ab6349871483c7074c0f152ab8ba64aa626f87f910594a8e33488718ad21c0225cc4b910e14a6e12d929aa53f11842b38536a5370e9c37e922107094a463348702a2831ba48a0526d8aca14da934c4cd24a71144295524789be49063fa8816a47303d408e42ef8e7e1e7c177523187fe174a916c64f0df948ae126861aa43f132c3f0c7e1100213c28e9c0df018147161298828895b18fc25651bb87da108241cc44d1071106e346841aa333011c9515197808e4a7a8c4c6f7245946063789180a2ff012494d51738b9649028aec44d231105a637b8168814b00e405251558072465a311c62322fd452e02791728e6b196439a51458dee4572438c67b228921960c2929090bf060c934485d8dee455242ac043248d21462e59252909f092c91c484d8de649b2423c6f72461211637a921e908700d49154841809646ea41fc3c3238920e637a91d2905f091c8cc43858dee0e122e9c5c90ba5040e01981028bd7172c2f541ff806a07fa200c0370801028e01880a2814300c4050411b8086046a08cc0430231045e0218116820f00cc08340b3808202ca05bc041016d02d602080b4842b011410a410580660412413c6f72295104e02384128bdb172c2f647f390ca1fca411c865104d1d1643887448ffb21c441747ed90e21ff23d5c8710f551db6438876c8023210c00847d190861f423c3c8430f0d1d4642187508fab210c3f647d390861f52397c8510e5d1f3e42887ce8f0b21443c2475b90a21d6a3e5c8510fa51ea63e587a88eeb1f2c3ba476b8f961daa402c82310091fe641187f88fbb208c3ee477390461dca3b4c8230ed120a6422883e8f4721543d147f590aa1fd2410c85510511f263e48820903f1f2441c48118f9220423f7c7c90fdd1e7e40f879e8f07207c3c1472d90be1cb23e6c85f0f991cae42e872a8d87213c3614747909a1b0a3a2c8470d8518de420863680c31d1c030473f8e8a018239ec73f00c11cc639e806080231cc4008472f8e5e0042396c72d00214a9e1ff86510da611ec04d82ab03e6175a3e3c7c70f9621ec38851db8ce2172c8ed48158b2a0f340ad83830d821bcc1c286350c5e1c444398865102a14ca1c0c6f707010e2637b838887071bdc1c143878dee0e1a37ec6f10df91c4637987108a5f1bd429745338dea14ca295c6f50a5514b637a852c8a631bd429845d58b9217522ebc5c90bad461e32c9186a52b013c94a529380924a4a8d7c04b235d486e024921aa54b197c937527b8cbe49ea903c693240d46b602591aca36f08f48db51b9809a46e28d9c04f236514860258520a09708f4825519f8486467a084c03b0211087e026821e844301341104223809a088a113c04d044d10860278420883f013c20f441d809e1072211c04f084510960278424844b01341124209807a08228b0c56922c102ae01c80aa814f00e4053410f8076043a085c03b021502fe02480be81870124061517b807645ea08fc04b023d04860258120824b012c09241238096048a060c049018102ee02480ba817b012405e40a9807202a2056c0390159043601d810c823b012c08e411180760442103c03d040d083e01e820e841700f4105420d807a0832203c03f080d101601f8404881700fc2054409807e1022206c03f0819498e33092628d73056c35c91468e571cac00852a381b24a7a950c0d923694a7e215881aa53b2c7c1098c4ea53702ec0499299812a191294bc02b0046)) (q (ReplayFast.packedGroup 6 0x126c899434d827e0d3408e5507a41e203c28a5505880a537c1f784aaaa0701f4a80c0790a4553fe32d85e2a9b7536c08b54dd89325372a7ec07900ea07720f3c1e7042953ee01b8431241d0ab6907877d03ad0a8e151863d0559459e8b38116a9f3052c50954f78cc21ac2a7ac029043e53ce37082208be317c4110868b0c3553c62ee8618a9df008c8c954ed8bea088aa75c14d06e953a621f8420a9cf0534a72c4450a45538e07080a6a9c303848c954df87da10ec20254dd8856104aa6dc7bb0ebd536604080c70169535e32d86ac916f022406d80a6916b22dc45a807ea9ab1a4438a54d381e652f2a68c013003601faa67c42b0932130aa66c08d011e19123bcc03303b61de43bd87530e82000c08254cb8bba101aa00c443280151ae11e946aa99306c49f348838cc2220aa63c141275148fe06d9192942700e4070807e898b10c4066846d010248fc2624a01876e501a4fcca0113f2284c2b0855d13f9284e4fc8a130ac631a24fcc5530a96153c4fc54c5894e12a432242bf857e0b2432254c389da0462144c27b01450a0614086270511530621f85f5252952fe39f87bb06c946be07a91aea97b051c085451f80ee147aa5dc0250175492e06a924a90bf217c69181711a5952e615282ab01c6029aa5bc823106152d609480eb022d31163008c44a967036c04480baa963033c041c083014152be09d80f1021552b60ac8bbaa7cb0dc49f28374a957037c1628304a953006c03180a6a94f523408554a5811202faa51c75d0231528603a807306ed527e03d807d06ed527609e81dca937050c08854998706525e0ca87690f89525609784eb02324934288549381e6043a2fec5fd18a128b63008605145952463a680b2a91f45c43d0548d8046029aa45c12b02311f463e8875ca913151c6055487888a186251aca350bfe28ba9b8d3711515521631a8530a907092410552ab8ca20ffc9554a3b8aee134c296488385f61ac243fc881110601fa43ec87d10fe01fa518ca31147617f451b5481828a0442a3fc87322ae0e0aa3ec22305b1492e3a0924a8f3f1e7c174547b85e61ac2225c65107ee112c23d5479903a489c1c1547788a214ba902c43f24091d0e3a18510a6174c2c26142dd8c7218f416e54758cce1782a39c14109f251c621e8522a40b090c902546f87da1022a36c461096109061208222a8d707ac103546981c6464aa33c26f072151962f382490bc14d663639358a8c7038c24754618cbe0384248545f9c7a3d3c0de9040a8bb0374970545ba8aa0e5aa2cc45b0aca14eaa2bc39928ab190c29f54538cba1ad61d987028d671ad431c86b2a8a3172c90c544f827a047aa26c1151e9d512e09f8122a8931ff4430544780e60472a22c6670551510e0458394a883116c29f543f88c212aaa1ec24505f950ee06882e9014248f43cd54398c1e499aa1bc6e709bd50d641d8788a86720a43a35431a4ae2062a17c7dd105950b6221840ca8570c243a2542983d6087aa13c3390666051408553598c0a174a822c66726b11a36210841d208a1a32a12c08901b6464c05393f50176508e22b8695270d508634782d8a83f03740ee541d828213e408f541b89b603ac08354198c7218fc2474495892a18ec24654178912120c322475584de0e5a081c10306ca1eec3aa54158286042aa09c03101a61cc2259c65b0c3112b625684b2a823011c0218f8ca81f186c03c8524a76f01e49db400f822e003c10a540d887e108a946c6912519502e31c863f09214e1e3369386905f0524417540980fa0c12a03c66b0e11501641a8746a80703cc08554018bba10229ffc08b014d4ff638b871f18814fee1f68404a7f31c9463053f798062ff438f8c06816f020405b53f58112036c05e53f3848e08229f8c5dd08194fbe7708ed304f634b29f6c6d30daa1b1c5ab53eba2fa21729f4c30f23014f9e04380b4a7cb051419c53e381be0b148bf53e1869a048a9efc34d027e0dd2981c6d1260546ee21d91baa7bb0e8c4e453dba7b60e741cf89c0a7b72b6c1d489d6a7b30b1406f82fca7af0eb44e04cdf8e36316263dc14702212c0665a8c7b16da337c8c38b00a7ab0ebc576430d813e066a0fac30d03ea0c929e9c0e101594f4609e8122a79f0374060468d8d1a19129e6c08b02c94f2e0f98286a79302440b253c781b602b29e2c3d527871a0438853c1836238d29dfc3b30e0618f41cb53bd82020c8a9b1c6cf26c54eee1d792c0a773132c9b052c18d9e4b029bec65126f94ede0398304a76b0f5c1358398a767113423d53b18202138a9d7c8130ec94eb62e491c4a75719ac1da8702a47f48fc05153a981ea047a9d3c3b316854e961e68bb8a74719ac38153a18e3e315a9cfc5b708e94e7638b8c56a73707cc9ccc3f30bcd4e5e039810a947b040451e539583fa1b542ea53938612212a9c8c63507114cee99d8702a71f0f2412d9144a71b189c37e538b84c20aa29c4c26105b94e1e1308644a70b056c1c3538383fa0c829c0c15326ff1334296537d87fe175a9bdc20506714de639986fca6ef071c2dd9208a6eb1c9462b537382a627c29b8c1d313e14d6e18783c526b54dbe99f81c6a6db47a432247398162112415c87390c6d4ce699c8714a6d7115c20d53698c6214aa9a9c6d10cae4d4a9b3c15902d14bb636892eca6cb19fc8c153638caa1bf29b0c11509e7) (ReplayFast.packedGroup 6 0x585e2048494ac2b0564ac756138ed60652b08c3f301f2138ab07c6950955583623690ceac1701ec03c861cac13563c9d78198aa7f54fcac75607832e1da43c756058f82580e29896018c62212aaffcfd329263bdaac6c4cd02b246da9c4c159158546deafb958e854b0984ac69389236e0a92afec17509c557ee28284e0abf3094441455f78dee205c40e884b244e18cc1c455b788821012ac7c5492b6d43360ad91888fcb10443f294509de34334778958e9c7f417c71f81bf1ea15566131955889030984ad3866d04c24c9c1028480ab4f199c99395a72be157d622b95210961123624a843b09194e1e266815b0a9211349c39146abdf179caf785e2abe7009c0158162abe34c9c82295ef88861012af6c457092157ae35f8828a343197c8d055e9835a409aaf3d4a12339579604f86590509578e03c807305f95786224847aabbf3c0c6df818120653e768108f9d036a3d02aeec659105138e67a581bf1c71576e7198f45037e40d21a6c0f5069957660c6818f2065575e24c919887df0fbc23350cdab1e136426e90ccabab38ec7a681bf20b5574eae78f7d2ba306b470655cf8352069473c55cdaa925732778cef109ae3bd2ae6d02d1e8606fc7185549aa923dbc0d68e0aab973e7c81681b51e85572674c8ecd037e37caae3cd7b1a1a06fc69f4145828a500aae2c1771f3d570e13283b1072d57061d89316ab7f13342c984510a6538260d68e08ab7b01d40398374872b09ac1ca55bb9dce3f0c0ba8d9eab73172c109850eab531b4c1ff95a92b6f1334ad755b59fa640ac0b78db0ab67495c3ed92a6ab63060c0c38d3aab5f113429855ada99a029aad5c183030e34aaa5cd4b901160aaaacac5492b2956a6a1885d6ab4f0fbc32255a581c602b2ad1c3ef0815565e1258374a42319a490855958da6192430284cd07fe11342e994310a614a26aca9597030a4a22ad0c3d725ad5676ace901aaafb55d4abe8404a3bb009c8ee531ba6360e4aacfcf9d02f635b2acecd9702de3ef2acdc0772b3301ec0ee5289ab2e05e47ce4a1b94364a240c281891a5d565e75581731d7d565680f8ee702da3f0aac9cef71fa605d46d855918a9a141489f52e98c82190c97454218282047a30ac61521af03940ee4cfd843a508267dccfd19f61d127b6d0e71eda13bc86b558fa1ca3bdc26d90ceab1b0aa445b82d6ab1713342985389855222dc9c45589a9be178421f9580947b28f45b6521b85b2486c1705587a3ce088aac2d4430731560e2029581a8ca186c2f0557f8a4605040a68358aafb55d403e8443040e178aabdc5e322a2179aabcc375066d55de06f8306aaeb179ca328206aae720d42f755718cbe1a2422b928f095648fca37848e8c6f113431b8829244e20648ae556f8e6e14baab6c08b01554fceab680f306724fcc19a556da84e082403c824702160cd2ab5c213068a0adc3cac7950f6155a6078811eaacf04fc091813b06695596187815b09a645f49a1556388b6197c99b556185c61aca2eac64f0d9a1752aafc461266d55762328536aab74f941995559840207c2aabc68909615556a218754a44b084c91295538bfe49f2aa8c2610cc219128f8c66108c247c20e4c6810b3a02c40e48710a88700940148164a86b0b9c129943505090236055808d2885552e5548595194954a6185839f26611ce634187388ef304c43bc41038266040a3f2c5930fc94d5e379935683c7156c0f154398cca50e2a93c4352a51503e21c9526a63f1b3c98f42df83620b7a971c445281d4b562ca92d4a48f133492351418da64b8a875d0eb228154e6187954aaa6704bca9c54c3885a54ca144c0d1051117c612185f0a83704bca61453d88ca14f29eec12f2835337e3908cdea7af0e749ee43ab87564f5a9adc59526b5553e2208522a43319ec90c54f1849253c2a96c43f2a59543e1d9950ea997110ca6554ed848653b29acc64926b152c60b794b0a8a319eca2853e18cb650e205bc0c7016d4eee2b093ba827f04fc9f053658b3a4d9242ac12910a920fe37b883ea923032c17694910f3154de06d9536a47f022491f5429847a50a2aa6c143280551be21d946ea94b036ca52530188764c028dbc1eb236d46ce21d91b2a09700f4825554b84ae0f1c1c05549834a06a4735554787b20e42aa2c1811dd94e1e3e287370a6112069c38481054d4e2e179938aaa8705642975541876e1c0aa9fd229070d54f622285268a270914103450f90921eb41a2405d8a1e0174289553b886a036439854f1888653c2a9cc4ed01de046aa9bc08927ea1a5405d55358d2a4b82a99c4e90932104aa98c07d00ee0bf43458306aa5f1a24182426d84da0b4c94c552d8bea107aa95c63b09614fc622193f0aa53169424f84c2aa4f08ec09c8740aa4b038ca84552381be4b828a7d14f09851d263a481daaa430b34322551f87de101204bc099012e1912a8ec68908ae197c322551b8cbe115c9479519857e545e06f917ea63f157498f5515889211d29a5d2ed06124d2a648cc9115762a8c2c58ac2992354546488593198554562cc858f192d544e3498644a2cf050c0ee42dfa99203bc8b342d785be190416b55118cc61c22a87c3910c7a1c223b9c3d5016237ea246c48d09221994a3741c98ee60722a86c0dd256d1dce3b988788a7b009c01581630a79542e07095098116464a899ce91226e))) (q (q (ReplayFast.packedGroup 6 0x310c2c6884d0a5620e4904815702aa054c2298be90e5a1d6438e8117187a049c09692a50222485477a47d186262eccb5384f187660e4431e86b488ab138437683268803212c39b86310a610c4e18981f90dea27ac59e83f98a9a5a521bec5050b1e3ff2189c6e3183a14140fc89eb0a9a0564491891f099a1bd4b53833b0d9210042e486dd1886163442692fb1032205c40e8be90fea200442592270cd2138426f920906260c441fc870307360edc0b4881515ce0df4a5a86530dc21d6461d872d0cf21154414440193d615340ac8c1d099a0cec61c86630dba310c2c6884d1032205c40e878d0fea200491384e109be482427883f308520fac2f3932703e62b9c1d1825722be0a1ca5a87d108012ca61d182570c9a57aa141c64905ce4e54930828290ef022ca714773877246120fcc1f90dba1c2638e8c4283f307e4b528c2b1da61bccb538c3d13d62ecc32e877323e20ed46478bfd16322ca4542859d278a21dc3848be90abe11249534709ad4e0ed432e87088ee75a9c32e89eb0b9a2b9c90c8b3d0202461c5f4845b0ad22a143848c9917fa14eca49838b23f62c64968877299331a2464c946f0915486635a96a6a32f19fc0a883cd0b3a51fc3884ed3ad4e1b2461e89eb0cba3b4caa08b3d02020e7c9518be90abe0ffcb478b19079621743e187c124ae1fd491886e709c93b4eb53865d13d61b2457383a304ae4a8c3808be90a820ffc3718c1d0996141426f87f710b3495c3c692312bca17ecab0436383fa0ea476942e590e61c420fcd6bb07365a9c364891f187a27ac6158c390cba4e645d983b507661b8c5738b3d183a040426585050dba310cb5c92a325d62fa42a0809f0cb213843fb87fb0ff21f6c3c688350ed621640cc814f276a2c6412982872bca07cc0fc82e50bc6179c2fd860f07e61bbc61d847d06c6172c90c91970bd54e66b538c3d0cba27ac1cd83790dba310cb6385412d922cf41dc810127325a3c58c539986161b241e5885d0f821fd43d18323064a1bac0f9939909c95b26b5386dd18865b1c2b48be90a8227ac48f839b0d921b8c1db8c1d15ce14145428659013e095c265815122be166c3e187c10f8a45e43ed878d0fea20043b4862d0cfe11e414395e509c213c40cb80d9046204c48cb56c7a5d65a9ab62c09702c55aeeb5d8c38a46f1b2426585050e8a48dab61c595258e4f128b7d16f0a595b0612b8ae6ad7f212c40b852aad7b1384920852aa86f0ffca1b9230a8671bcca1956bba30a5a9ab5cc6790dc230eaa19c5cb0cf250cab5bc65d0e0d5ad68258358ad6702bc17056b1870e45c4412560182b61bdc9c795f70f82580429956af85c61ac2b53d6a718815ab60d68e6ead571a0c224883aad530f645d956a78e2e5a9636e8c42a28f056c2a591470f8a489c39b886d0dfa1894ac55695899a1b241858159073e5a5429886350c6245f41c356a38c820aa2b50c65b0bc15a7e33082a6ad3b1984154561f8b96587ab4dc5ff272917be33c85ee956716345595699ab42519c11056978162380ab4ac30b0d9218ce40e8737244e0e1c31986c2a70b45c49c2569381ba02f2b48c23f06015a3e335968d8d1651ea152c2f305495a2e05382a2ad1319acaa05687ab4a1ac2b42c65d0e01211e9108846ad070c3c9dc84cb2d0357b43ff5569827655a2afcc09f292655b469b52a78fb6495c2e486512bf24a9ab08c6672c214bee2c692fa997b166c65e567f8b9245f2b3ed42d0d5559462c892688e1315a43845647a3c24da2af6c6f722ae591a3c3c1730f0d05a60ac854d02d13266b2895ec96531a045944c93a2de494a54eca9d193216742ca8c929933334c2c98c98965319fc5944a9d958e2af42c88a9ca3f71a2c8fd55518d165542b3dc5cb08a2587aa8dd51b2549502603b9408acf319a435a5677a8561e82b3accf9285546260ac9188a91f523ca94564dac9a0e62b39c38d0c89591eb238848ace3183c35755ed8cbe57b281fce811f0a069481f448f88ae123a95ed2bd023159be1d991f6acdb06346ac566b876a4c5ab34c14b03c9551e1329546acbf150cb2f566788821032b32c6630bcd46de26691b6acc700fc01e85e6a6b31b241ff92a926b1598606e917eacbf15e49345141899a450296fd49f25bd57ee26595fa89e7132c2794219a43608648ef4c8f84d61a2c1798c8f24c60f5c9da82d90432477caa8565d83d60a9ab2dc65f0aca116c24856598aba158450156578fb611d2b2ac5cb0cf6114441451658cb61abc8b285e2ac2308142f3961126f5594e34583e6aca348fc25755fd90c2204cac784cd10ce1fd443487db2bfa5872b22c30f0d9e5912b27c4392a0d593613283beabd757ac1c3564b8d9e1bc4b24c4cb26a1591e31986bf070159162659180ac87056c0a88a2aac83152c9bf558b8a96562ab1fc4370e8158f60ba8d78ac7717ec918551587fe5452b1cc695096158de2c59268ac6b1124414563383623a4a3c3c16d09c1085610a87870eb958c62a5962cac5f01f4110562d8b2649a2b15c1eb044158a633886010bd9589e1c58fd48f9f1fac3e78400ac4b01cca46469b88c214ea325c3ff0da6172422685490c96495c3ed882924621a6c23a56238ca6174aa17d42f2c39588626f87f90d85587e33d883aac3b15249d9561b9026563a201c02d080655d2b0cc69508c219129acc3ff26b1) (ReplayFast.packedGroup 6 0x588209dc2652889048609d81208f0f02c42ce8e8283f307e40468b888713094c17395e48647158494d408d811a0f0436483890f0e21c41ed8b190fda0e6c1d989eb167a0d74184810106461e943d088350f5649845f447ed90e22a143f98787230a30e41c4808d10e20f6c3f64be98db230ea438c787071207e43648c430de621c461584cd0e3a30f432e86b5167a0dc41ae830917d20e6c4f5854d02020c8c3d0942b19f617242e5856d187250e461d4be9abee1e1a438cc430f0e0e2404686c913d61c7461e865d0d6a2cf41ae8309020221c41cd83230f4221bc1c5914d17fa4d9454248718f0e0e24621871d187a197435a8b3d13d6461461c9161275621c45f44787a7fa310c54287870fe730ac36d8c1d19da27aa3c3d3fd18860e2404683db16322a147c1838b07821b248a686db17fa307405884cb0a0a04542cc93b90ffe201c3f98775039607343c389ea9f074ff46218a851f062fa47c98c2b0db63074962d3450b1e4b143ff4f93a7fa310c6208f8317d2157454281f90db60c0c60e8505022a57ec29085751f2557eea2d83889f070e2404693fd18860f6c5428c410d921c8c61e86870cbe3e0c61584cd0a961b6c60e8505268a163c3ff91e10fe658c4295964109be2ff4223814f07e64a941cb94630d560934a3dc26505f93e0e3438389011a558ca2d4ed382a6563a676c54d099a14148b74871a30e2b9a1c4c38913d51fb68b08b190db22fa4a428c3a871321c43f68bb3061e02341e08a850db6054467687c11f060e2433596c099db2a1418786f703f21b241818c1d0996141408a884b19d6148467648718fda2ecc04683c1188227ac2b083a72c8a3b4a3f6cbb3011a0f040fc8c4307c257acafd839b13d621c461584cd02d2307438e87ed187921c64388c390cc64a8c5f4871d187a1a2ca3d92db04ae1f0c3c696af2bc921c6364871d187a1974345887117d25814a3dd47b15cd581696d825710b21f0aafdd5eb2bef310c38e9217187957ae9fe8c428ff71534afb96050ff54d663649358abbb096ca13444f89a20364224844f0e561f9c263557387364612a8dc35d02020e7c19154b784b60c3c36484cb10961f0441f838102fe05dc91b54b5861e0e22a42d553296e4512a3fc6892a3550de3649436a68b14142c7934488a70c3c37a815b062658142295427a4420e02911c3a52446488691086fca32f1a148cb53cb8b1e247a9ccc6c92bf51ce61e785cb0e714da619c80f3284d4d661ae8309075a4ef299dc03f0072124a97dc50526b1454699395f1208a08148a8802700ea0934b4552db874654e21a2c2130f821ebc1a252cd8052058a396c3c7061e164439652a790ce2184425881326d1200eab98802a43314fc90c85388f8f1f1c1c45261842649f43748344a433116c2ba52098ac20e9cb2251978cb659c239cc2130e711fee0ac8453a90a0e22046c1f9171202342298c4307a62a12229c7fb08a627ac2788b3d020207e45c4830906ba0dc4364933b0db21b6c1cd8c3b0606307419185cb09961414b3a87a0811b1fec22989eb09e22cf408081f917120d741b8808d1dde0ed4a4d9493021e04448138fcb004601cc0b791931b4d02363fd8453232e27ac0fc8b89011a2cf41b8835d02023bbca498392811b27aca8795c10ad22b9c5f4808d013e2a140f08dcb1b6e35cc0d481831a9652bc697519788a61fec0fc8b890d9230ac2669197188613c459e835d061248244f5854d020248643d0832307360ea498b8ae6a4331bd4409942b0c621c3c29552098ff6114c2788c2b13d6133437a81f917121b2459e837106ba0c240808cf51dde1d14a4d94930f42409c7e581710645465e61584cd0dea114c3fd81f917121b2499d86d907360ecc61d89eb167a172c1ae8309020250ac3d08322a2df04542c7815324124b6c29651598dee095c22495dc8fdb19743f692f303f22e2418786f70d92172c9a887450f821e84a9c8ae72a8245ba3f6c6df18751cb6266867f0e2221cc8f095ed2ca20e6c2a0870688a72ecc0fc8b890e5a310c1e3830f0ff61b2454287ed1856114c2cd859d183a2ff48ad8461229a15a40a795f30dbe2fa44f58c3b0e3a30f432e86891f061f0c3e092570f1a1e8c8a28c39230a1914128839b03f22e24364915922df2cf41ae93bca2b32fa4aa095ef27962b9a8a2c6c925993e0e979934288a72a145d986f703f22e247c1830308a630727c1ca850d9207e45c48bb30e5a310c3f68c2b078e0c3c3fd871d187a19744f581511f062ff423086df0d1230ec322867904a2460c8ac83889f0719fc8cb9179073e2b9caa08b3c8fdb165448f472d97661cb454287ed1856163c769c6db18391fb65d9872d03f21b6c1818c1d0a0a1fb2396c6db0e5933fe12182249933084cb14472d8dee0c0c3968c1c923f0f1418786f7099a056c1898533109b18d4318917d22891fee62087fb0e2e310a3fdcc410e4647cc61e47ed983a2e245428599022a0f145fe8f830fa31184290853e8e5b07e45c48a8508a70c3c28284cb0d920f149b08cff25f90c4e1e2830f02b657da0fcc1f913d6153418984cd1766114c1e083d72d522c645428c430d0216540a9916f0e21114e1898bb31246247c0fc89eb0a9a1334b53833b0d9259ac57386e30606307428287d1167a04041d484e10fe21fec40987ed0f5258dc0fa8bfd0dba)) (q (ReplayFast.packedGroup 6 0x4d44540881719e91006930808d0e4a10020e3c4cb194a04542c188070eea071a930d223232e49823c9c7930571465e8cb86c90db649b44f48c1b150615841d384cb078a4fa28cbc6c9099a152c22985290e460c3c8cb89ad054a49961e091f2a4c3488c0fb92650d9207dc266854b08a62a42911d2f92446288e36d92610d921334511854d08a62a3a511c9bd2796288a932d26d186d10060fb840118c24a8c61b4401811a150c26686c903ee0c3c37b8c6113ee5a24334870302b22bcc1cd8257104e1f0420087c4a4c349b461a5223a5f207dc63051c7878a1b24b4151b7878a32941cd9680a32f2a2c2298c3098e7195c91149fb98e615842ae89fa98e7288c2af8c72998333042a68a22a2b3150c2ac89e8a08b30d42a689f49f27309c95a8c1a9f0718042ff8b6699eb15dc0ac937e994b160c9b04c93992615842ae89e08aab15642aa89e099272fcc2af89f498eb198cb314af9813e2be2635c68b17ea1b2433082f304c2569c62692310bf61aba4c6c09f1b912626a478c3a926f0c3c1e2933090a7095ca9f485196862c241738ad490470d745844453878a114a3fdc30f24c91f76626860518b5101e1f684068e5b455c8f0872c8e771a249b6472da72214ca386c6552c690b969cd8286854b056417241f783ee1c5c1528c35078e0c3c4fa870d182e0b9637b86c9099a1fea152c71703ee1c7c620870b06f20cec1f18a8f24da07dc38b89f502a21c7462c82e506761cec33082a5164620fc38b81f717e6305c2af871d18b20f1c18787c30f82495c41a87f50f461ebc61d8b470e5a312ca1b91450996314c36f8c268e771c5c0fb8bf313ea2bc460b825707464b6c3e1878d050e07cc3ed873b05c6196404f871d0e2e07dc62c86c90abe5814625865b0bce49bc1f995e1180918269638710889f3e0c2c88c9283ef07dc38e844f0ba71974979444f93e20e8c1cf8aed2d122d0a0fbc2e5230a1c7438f87030e0a191c32e866b0cd2150461e8aed0ace07da225c08d195107de38e95390f8a1cdc0fb8ca5142e174c63541f7aa721c7418786f70d9207dc5138a2f099a59fa0fbc6c92a721f1439b87c1061e1bdca9486c92a721f043fa87c30fb6495c38e871f18ea262466a898d07fe1cd439d809f246250dc0fb844b08f611f4304844e8f5b166c660470d986a05644fa43478d160b6a172c34705ca1c5c60b46238c025142238c65d24dd0f8697587010cba311a1a3c71f05ca0d1c606871d05ca0e6c1e3870b061e1bdc1bc833b0c460c541ae83710e1a19ac4f28c0b182605641c1922710f63e0c5fb926f05e60a3414b83e1162654746d38cf521861a0412d8be308e218da386c3152689188e311866b2a822cda311c6231825174e2a885d28c470e6c32e8c0b15c254e43e292f90e02279439b8be30a82174e0ac844d0ba61af429845d382b2095c37b844d0cb218dc386852e89a30564267c5512b5d0d1e1a3863b0dfe14da1a3c71f05ca4ee460642e585ca0e6c3648717078e0c3c37b871d18b20d1c61a84cd2bda21cc7c18c05099e198493791f513ea0bcc2fd815902d22c8c8db8c270fe62fcc9b58c52899f0b941bc83bc868f0b941cd87170e3a31641bc89f5077a0eec3308347180a1a24230927124dd0d1e36487170e3a31649fe83c7061e19fc31186bd09a2132c267926d184e2fcc2af87dd0f5a20c42e985010dce1bac1a3811309fe1b7c207885118a51f7633083c722ae208c9a191c7029e096c29f8b230c7e0bcc24086ad2c76312a2e9cbf3127624dc364830f0f5a20c4429872d18960ffc2e985ff0dbe314a2e9c65108921bdc2e986ef104a20b41b0835f10761f7412f825d08ea11ec39584b72825188e36487170e3a31649fe83c7061e1bdc31195ed0f5a20c49368bf30abe1cb462585c90f560ffc3a3c7470dce4c22396d0452be2183c2328c532aa2498459142e585ca1cb436483c7061e1c7c38e81f918624be44f8958d17dd0b96172871f253e07e2172cf930e5a1b241cd83c7061e1c746008c31099a0b927c9c72d0736465c1db8f930ace1c7495192eb1802311c5768bef0cfe1724a9c91590f85465e9a2866b232d1cb61cd9439076e1cb498786c91f26197418791f525f249bc38085fb05c61504afb89e91382278426682572a72113432c94330f8627bc92b860f246227b2afbc3c7061e57dc572958d15b957de18786f72a721cec3e087c517ce1cdca94c4cd288b0564b01530f8cba465e38085671f251cb6a1c83b707363e4c32e86c90e024be42b3865d288a4c3ca9c87c30f8a1cdca94867f0e5a2f9c8ac873b2c0a172c1718c2d232e30baa94cbe12c2a2feaa1ccf9306760dc432e839b078e1c2c1878379268a50e4344926f05e60a341f0951d0c8a1184a94835d19ea57dc3e0934310ba271c0ac8b16abef1b2418786f70f46212c61d84cd13d154a659d89c916122ccc0ac825b2a7d50e6a02865d0d920f1ca1c944518761e848b893432a52546e0ac8a82a88b27a439689e2a8732cec3968b34a80b19749dcc5670e014d161bc83b8a61f2b943968adea537165c60d4f938e3e0232172d5ed0cfe16441724f838cfe16443884cfb8cfe165c3884c3b8d920c3ca8d473b84ae1cec96d4c3984c20b6a5fec63b0c7e1ab25f4d30f0f8921c645b82da8e771cecaf247f38b96501493e47ed906a49f23d5c5c907fe) (q (ReplayFast.packedGroup 6 0x197c90186b1163a0bdc635845b08ae029461b8c0718961bf44308813183231ceb168a9098d7197c8fd4b1d849a17ec57983af0cae197c3788b2505fa038c62586fd10d2495c41a8b1d24fa190c62a94630c1e0fccb118c4c989715042a9849108b630da58ec5fb0cbe20d493e8c55234e183c3228c07189a111c9d649898cbe18844388bbf067657044c486b105e60f9a4c4c33b10e22efcb2995c08c4330ec31085611831188637c8989077e2d241d6830922920cec1b886c50c422c745fa46218676188461b856508b647f4aa8942507ce0a5c5928e69218e0ad484c4621861230641d686f1277a13343d087a30e8a219c31092ec93132d241d6830922920cec1b886c50de233cc61d89892176312c5fa8565183230dc9de84cd2ced312e1d68b1d8caa2c7437e4c3b8e4a310a58ec8670f464ef460c49898aa6158c61b926d17e921c604681f71831216e330968c90a7151c2bc9476909715449d9483f8d1609841798871055120ae32f86b0904f113441447ed8ca65a6a3efc6f52cf51f060c095d88807199420147a984de5612377c0cd2a4d174e369937c891f197c24744818da648c2229c6532729100602484ac868b1b449a542a580ea18720f1c653272a07f4415408d8d920a94046872303c610042298561074e120436c830f068a195437e886710c245c43fd8b152c962c721a2c6c9054a023439181e30802114c2b083a709021b64587834517d91206349871507825914611919705e6462caa844538902078c22991f30782100436c86c9061e1bdc4f389ef138e132c41f448183c6023422991f30782100437c82a50d920c3c37b8c9313ce27844d684cb2c8a31cc3a383a1138227b424089c888a7023439189f088031b6c0f1c08d08020e9c2e981f7054a596422986c917ea195437e886910ce218492b878d0f4645c461d87fb16922c946358af304ae0a1c413885903e6053c626853f0cb6078a2e9c08d03ee15563918c5a83c71194af741c7a516416c766818f1af5023615286c9061e1bdc1bc86ef0f5202342858555038e15d44fa8bf30db60c0c6138d05099648dc361874702021fe46258b4709be0fcc99383bd15e20e8c88341c7811a071c36d85d303c6132c22982a50d920c3c37b86d923e60f04af687df0ffe329453d8a8909724d4453e87c1229a053c1c141e38fda0a945f28a811312054449b8b390f8a5a243b481e315c51fb64f389ad0b06471a2e9c5d3038f1ca44f886db15164dc461183c502a2071a1a2c3c30ff60d143e186e90fd91ea63778453054a1b2418786f70db24ad43d486db23e60f044fa8c9317e6314c61385cb099652dc91b884b0e8e2c8c08087c118962d1c2408a8f15e20e8c49b47a988a61bbc95a86d90d920c3c37b89f518a6172c3d486db184e2a3c26592a6900f1fec9218c988f53114c37792b50db20a945f989f50abe14a418786f707360e7c1d18b4715e24544625874709961b6c7c94345861e0d143fd46ef854a1b240fb8401100e0234285855918c22fd442991491692040461d87a70f521fe442d84e50dde0fcc1ff85fb25ca3132429c1f7054a02345fa837906765a24579809f07c62a440f083c503a605446b9956d1f45201e0fb880708a6501463044818d160bcc240480788a607dc6308cef256a07e2229c80708a60a9437c89f90d9207dc18786f7186e27a45f383a70db6195437e8c1b10ce132c93048078d92114c48f82a5061e26b453d83a710a5114e22988070db646dc2658c1aa36f4b1c22991b72446201c364830f0dee49c2963c45315054a9e8be8936a4e324dc3e09261a6a21b646175223873e0e8c61a8b3b2d122b928dbc9e908a70c3c8db86c9099a1534229922310a60a9453d51b7a36e1b24266854908a626b2911c39b099a201c364830f0dee488c2a4874724c20fe4b0a83a3102e1b649a88aeb9682314cb448aeaa4c327b48c289f4a4470a9437b91b707f20e8c56e82a517e65a2459951b7854a2782429c4cd0dee0564b0a92e72a7d201e8db82a503ee0c3c61b8c6117ea201c5a4968913ee05644298af2a36f0a940fb830f0dee0e6c61b8c6117ea13342a491850e8e31328cbcbe515022b8c2ae8c72a31718ec358483f8b96084c41f87f2a2930d745a447478d9217243d583ff0ca21d1a677c72918b50a9667782a50e4a465c0fc4a23899a152c95386fd0c42189442588172291247e266854b08a50a96152891f144626244fa4a23923e33bc5118687054a0d7436489bd18761b6c3d48ab910b614143778cf58bf6480a48fc2a519ea262448f92a313d133d648f92a31505288e1529223011a1ca4545898913e1247e37b82a507f233bc36489ad123e15f451181f899df0a940fb8a9113ee26261e28988900f1bdc1fc89f6880307dc4fb42a5854a1c940fc9197100d0a962008807054a023452a89c90db60f140a881d3038e2ce2152c2a5080249b459d42a588021b2426682a5011a150c2298a54854b10041528a23a5f2288a152c1f7061e272c52d83c5054920fe374850e900f10040fb8b488f7f074c0a88587107e1efc8c54401a4c2023440384010e4a142c364830f0dee078436d830319ea4a8c547927f184e33bc26592fd194933d639286c9061e30d460d8a830cd21c0c26591b6900f1004930808d0d9213342a18453135a1b64266854308a60c3c37b8a890db6) (ReplayFast.packedGroup 6 0xe2c38a41458762570c9bd8145259108061d88200a68b0f342ce8710a68702945ca4a6f80de00f401d806d2af129ae534808d14b9297e52f808d14d52986537808d14c1080693b8200a64f4c9c5c6533187664612993c08d176d4c3e36c8a889877156461d53098c0a17fc6274a7194e22e3a97ecbaf011a2e12538c08d1771298e538808d14c54b9e5de808d17254b6e11882e90f3a1e043a0800503fd4b4e3918c22a58f1a1c90152b18bfe5142299c4d302b614ca0e6c1cd0a654a9e1c7945484030804ae147758db630220e6c81d0eea0732945c66127154a260a88386a4f30e9c4fb4c978c761aaa191c3c90645080610095c08a1b161c64b44e5a0b24f3c74841d183a202740cb40ff8a1a03fc272527187960f445b952618e2e2a3a921c09f033148de34484aaa463142c0fc520b9072450440c86e724ae120220bc4170955076e09b81db24160d92911c4612aad48362c99196a3fb1a2c179882aa38f059c9ff8265055147162b985c084ef18d413b51b787fe193c42595fd0dfa05ec0c6958f248245b21b9c25306e5469e26d8efca32f49e42a592c2a31715f47d751778c321aca8b6c4cd07fe15242714803900613d28b2c71918ad458e26585030dee0c3c08a9348a2af1574240924f0df945463938c3e8e67455c399938d0709211e9dd8151108d452634591a084030e3c99b94b90402477a822c6a90c892dee1e98b7a9f27304c60786051829341660b89e519e7154c6054ca5a08a15842a589e899332ed45d69141175131ce70c91d31f1e1a947b0427784ee11ea62ac83910321f6c22683ff0ca24e7c8a04c4b907250c42e94c3b8afa4e0258ec6910955262604892b0927f10f421048578122058a424c023023d20fe0a98fae8ffb0eec7ee47df86121b5c42442bb847e07bc15d821e8fbb12c422f94e88f4f0934a4347a58fc61292007c75b0f0a003a397c0810165188606f95172a5e03022eac44d0cb2027c23c8431109504260a1810886b702ac056956d2b4a4f4c0118073021a4a2212cc4f70959095601380252af9066624083ff285d02960528c611832066412a914916920c244fb86c90e06197433586630fba2bcc0f18c4c84ab09540cc8871177e516c60c8255014a31844388bbf033217542b38c430a1627dc8b08bf50abe4da40f982590d920ffc2e9882d24ae1fe442b84df09ca132c07c8c29066a1b7c1ad92d318a9175660c89f722c22fd42af9511241a2804626956d27e62bcc1ff802d013e102c6e84255833202946308705033230644fb80a518c221c45df825501f204045a4833903e6461462685d50ba61cba2eac7a5104909560cc80a518c221c45df85d50c42306461b84cd13ee15343d286c90fe2138cb3c82548c4327dc0528c6110e22efc5a483a927562bca2eacc19186e133437a81990d9202946308871177e0cec2ea87f10c421e941b88b4919e650aa3d2c813186e3064b3c8bf52b1e053c9df4621833202946308871177e0d6c8a4833303e61884397d67917e918863fb92571832174c12c45d5983213344fb854d03321b240528c6109c2138c2858c430ad609565fa83ff04b1066660c86c913ee02946308871177e0e6c1d9914916920c2408093bd0f421e9c3fc8199186e1bd42a684cd0e8a4e642e5825483330e6c60c8871177e029463083b316921b244fb914906124ef43d387690f4a1f6c08083b515e617545fa855f013e06640a7914d180e45b462185ed8ace14e22eac0a518c215a48b180a518c215a460c8871177e0ecc5a489f72292040419d8371029e57fc2ac926d188515561d98704897b008c039810c83c70ea40f14285813e2bca12cd1851899029605289f684ab315436f8c28814b15543628871177e18840528bf50caa158c12a8c5504b22bcc1d786fd10d2495c3ed878d050a0d84626848118310d8604f865b0c1e0d82142c09f0bf60a14626865b06c317842f183f303e645da142c5fb013e0a142e8847b0c6a5584af24285813e558414042598d0a2fd42b18655128a25041d895c30cc209948d4814f297207cc1028201189a477c61b95a918310956052862110e22efc19d85e904aa2bcc1d895c30cc20994a5c81f3040a4644626883f0bfe175459288250ffa554a12ac0a517ea158c32a8c3b0b4221c45df86210d8a25144a08943127e0ebc37e886924ae1f6c3c6883506c2301c3448285164a095425e8c4c84ab09ac04f86990cb647ec223847b08f20fcc21885e70bc207cc10185fb05020a1c39d80d90c5e096412a80e9098e17ac3f583eb0e5d0d8636280a517ea19542b183af0dfa21a492b82750b961bc44388bbf0892471459284bd189a196c8fd8361011e02aa25ed14518310d860528bf50ac60ebc04f862118321b1432a86fd10d21f6c2248479097a12dc23d83f30de2172c8e28b2510c2587c128867b102620d43c68871177e1a644a28941128624fc1ff8c73189a30dc2f385e123f607cc10185fb0502477c2f585ed072e126411583291b660d84967479189a6162c92940a593121b144388bbf014a30ea142c2532aa649f462685fb22c9029657983af0cae197c05286410cde1a243458685180e2c9462a825304261f7c14286b30bf649f4418873327763062142c09b04a60b8ca92828507321e241e08791056d1f7ea058c4b0aca1bf461b87df10c1029657983af0cae))))) (q (q (q (ReplayFast.packedGroup 6 0x48f405194111f1e085c234846d27f63e2a10bc43b1f1e11b47c54051808a3d640028217043a010470c82cf05863d84157800100ae3df4b4c80511176355ca1d818d02f63a9c79d80f310ad22ee0228f59008238641618f6100a222dc10dc0451eb2010470c82c31ec202fc336865f1f1e1a944634051817e010470c80451eb209d413c827d1ea6355c8258665278d00160208e19008a3d6416180bf0c7a086c8c888bb000a0a8c06d808922a9001645d80bf0542355c33586670cda09d400280451eb2086c8c88f53008238641618f61055e0144000805300aa016402b892f25b650ec493892b1276242c976944923b522ee0228f59043646447a980411c320b0c7b088bb04f648fc6ab4005808a3d6410d91911ea6010470c82c31ec20abc05f863b000a000402980570d32554432f865d278e355c13d82eb11961e743cd8781247a07fc0508315075a0efc7be421b808a3d640208e1905863d8405f863b282217d47cc821b2aa2197c32d904b278e3d4c6ab827b118a22be2e886af9f1617de21d8406843750440228f590bea3e640208e1905863d84350892e817f010470c80451eb2504405f807701be086c16582cf05a602e47c3864529824a547cc86af0dc21b649f48b8f133e0f4c457421b8082386405f80db1aae037c7b08075008a3d64a08821b043e0894a1481ef0bee17d47a982a71f321abc136c27b27d2231a10dc0411c3202fc7c780df00ea01dc0228f5928224fe4a62821b044217dc13653f98082386405f80df1f1e01d40228f59282219040f7822104db17d49fe40bf808238640228f59282209b405f94c503de509c9fc86e1043d4fe6a0880451eb2509c2fa8f990082386413680bf09523e3c11f8f610d5e4fe2a13d411008a3d6413680411c3202fca6281ef09523e3c110823f04864ff67b086af1f324fe6351892e817f02fc0138025012602548d5962f083d09b60208e19008a3d64a0882cb04da531405e53e98d3e3e3a9eacb25277b0f345865315851e4c522bac575288215ba890d3bd224a126c89053bd8942127c88f53b3968e1c5c5a2527987d6104a10ac215022d48ce215920e8a23037c93c44c3886a130c9198510998333042b0854b143d4eb635093a18dd2315a9cfc6e718ad4e660409490a713125c2c28a9ca6f303848b352a1827a4ea293cc2c525c1479e070919ca3bf03748ce516581b21a94176516181a61cf28acc14921ad455e92d83bca26b03748b3505787160eea823d643271226fa7aac257284d01f603d807d06e9391e19594809a0b4d0c62f4ce7977e49e46304cb98da632e21e1cbbf07862e5266dd4d1232533360e98a909973193c8ab447d88a211f2659ccb30bfe32e2665c1d313ed33263949398998b09141044cbb8b7e0782655c237254107e60fc8c3e947b28f465a428384a60a0a654ca3f16de040465c4ca5994a16f42dd9134994b415c2db9050947304045a44a33947e28cc2ff8a38990b2dc45208101197531c66308c5b0e46317a631c71722c930ae345904683f307e46554af78e3e2b2a566cacd2bd630fa566cacd18ba1c6c62f4acda7fa4fe2565c1f918192b166528d04956b2ad44f2948918192ad68ac89eb0a9a30aa528cb1705ce2b92505d64d0725086e016821b083d26e631c952a931b1c5c49849158e3e07e44b4444388865412458cadb013e275a25ac461096920c621e84aa86e7195c1b9470797722ef43918bba868b0d145dc88310e0d22b61ff8db88e0f1c1c67392b518ae33bc66d47078e0e4e8465481f918ad1c1e38788ad0b3a3164936929f0ace32145058c630a7214dc2af863b0e0e0e2c1da8af72ada2632456cc590ace22b429c8537071618ec38348ada4da159ca8785390a6e295c45888ad13722a4c55491df0202157ca3383b52bf22912418c34508974e7462d4345977220c448a8a8b068a160c22586db18ae1c94666444b87b22e3c8a68c5707b60e2c8b086d9230a1b6c6658cc91656327ca428c70868b0f645c78345256a112a1a2cc3d229a1b6c230869107b20f6c1c786d922b649b432285410c8e316462b838b171e1bc46118b1f13e2304c6278bef022a132c2e58213290a0d146238b430f2e4f547aa444b8896315a48aca8b1802166436d8c229063245436d86d9273e125c9d688310b32332c6629457255a1b7438a92d116562e3c31c8c5704260f3c058926d1c8e31c464f8225290a479c6644831a73e4eb455a8ac515524ad456689b90db22b2c3678561255a1b7499c8a51171e0e6c109926d239a2a4c418865526f14eb62c3857f15694e7ea6a8c00922b29cc48a86db17a924562cc94d5179507261ea81c89227244c48a807ea737029c056866129994d76078935ca7331c8462f533b8c8618f499d4be997d22afc2c48cd697d315ec2be8ace8f2b0e8c04f8be926410ae61a4879505714c861d19320a72b0844b595313889a4c4a15bc67d056d4e4632b83af0df94e2e0c08db6a69f02ec970934ea6d3067c7414f55aace4da48c88f54896b1a4425a53818c5e1c429bec59b0e214dee2a6937ea61b13349865323873e0564991447d8b2614ba23bc47d0c4a11da92ec6510d9a153c37e42b787861fec109925d056d4dc61248208a6db09bc1cc536188b231aa9a5c339066a091c99951cd8cf647329a4c6d702020c92976c5630caa4bb2964d14d0d22) (ReplayFast.packedGroup 6 0x19244b786d30a9a0054b4488f3020200e44aa83ff089a45b478a87f70d3e595a01cc66b000e01ac01c803d00de15ac99d88f0802b004c44d92b5131e315c4b7854d00de01c463a861d000e01ac01e803f06022324173801512aa15ac32990a70ba241a200ac039007e101a009c2e90112250497c801307fe2422009c3172d1201bc009807118ea187497c92b500da00fc36d8523002a22a44638974802b133400a8897111a22442a492fa802b01c40368523002a14144bd8949118219243029242802b01bc0388c750c3a00fc89586d909a9004eb4492b5000e01b400a8013007e01c434c86db28a65a14443891b122e4204291890302d6223c28281591fd10c5e63a806f00e221fc18b865d0d0e225636c87478c321aaa18bc6db062d135630285ff13350c5e03780710c3a0ffc036803b007e148c45d83170c0a231444a897a862f0ffc01d803d007e44ac78a90771a06135426c83170e8d22ee01f88bb11d2231e282912a90ff4ad463a806d00d601bc03888ed0c3a1b6c29188c710fe22ec47288eb11d215acac848c780de01c463a88ed0c3a4ad401d88c712f622444a489750c0a04042b5854d1e51231e038806d0a4601bc63a88ed0c3a141497c803b12a2231c3028f2491db224c48448958a0a3c3a31bc6f50c6d223e2b58c7500de01c444a86d90c32223c473c65d0d0e1ab244ac08912ae0ffc4b8488f92da0ffc4a84653807600e46d18eeb031e42c222dc689287d02264c68939111e1bcc003806d00d600e401f806f00e231d4466892d124a1a042e480891172094c32988951212116c24788931226246c486892108a24724b2f489598ea223c49280891172194c00388cd04a642042e4892d0de601b4035806f00e211c4489890d2d56209424085fb0d6502264478895124231d44928089121219442e4892d0cba001c46686810de6485c9d587010736240c2b3888704b618dc48d48958e3e24c2044c88f125a001c466806d00d600e401f806f00e2116c24788931226246c4868089099a114490b93ab0736240c44383cb04b64622449c56b24f5223e38e8930910331d401d803d05ce22044c888ed03fa3b444498968910331d401c803f25f2223c44a81fd11ce220420388e4912b00ec01c88ef112a25ac4a68101013e34a2447c03b007200f401f8d7f20c63b44463809f111e2252463c8c7128d223e1ff809f111d2456260906492170c7c18e8da491e30c1415348a186122282465c54b0d9e195496188389127040444948c7911a040447248b587fe157445a48c5912e040447848bf84d60f5c67e48b5a6a6493c8a945df8cb2484a136c1d30bbd001e136898d000d179632d85e4800f24e400388b51261116e3348039007e116a45ac90904da4be448a449398ea249222dc45b0ad2124a003c93918ea249449888b524c622e4174800714de0ffc037806d06ea238c01e803f03fa41bc1ae88f8800f0ba4037806d00d601c400388bf126231d4492920b123522fe45f88c50abe221a45fc26d0ace22fa462cc75007600e401f88c51332226c1ff8f111ba20634080809f21ee23cc1db88c8918b5a1445a48bf922a24c245dc8ef0c0a23c245ac92d0e3a09b2457c043257d22a64c58605130d229e32d85e69143172492248999d9235dc0ba8faa8f9b06e40d88f4e8f3738f40da8e068d5f402418f90248c2f3e8c9e08f468bbf160ca2645d9a8f214b221dcecb2c7a3eb2203c3ff013e3662200cc6d20b909b61368940870734b4761816f1d5d0a7e2cc90ea84db09b414f82e980da01ac037807112250a7e49889030dba023447c426da40e250210dc6571ea9022604489850b0a257210bc6d3255502a63878d2e811315ec2c8896080331b842104007800e01fc36e8089015222d410b869508c21b8c3708019084212aa10bc8a70b2e1b8c45440bf86161b5c2ae8655017d02a6371800700fe02a42cd891682070ffc8a940bf874248841c140a98dba2502044c00700fe1b7448d88a10b2a2502003c6dd000e2512028c04d0092190c31f82e0800f001437189110b2e2462002c04f08010006022804128223d6470c80bf000200146ab80510112197c332904b000e3d4c7cc80a904da3d82054c0df2d21022605f94110112196c3578f8f008a3d6402880bf0112196c8258f53000a355c23688bf129e09ec2e88f610d523e62044cf8f01123e649f480a88113022402880051aae000405f80411c3201147ac82430bb2176c7c58f5308da22fc13d8f6101be0c02054c051000a355c4638953013e2262044c051000a355c0228f592822412c0038f531f324fa44cb89530ba2085c2038f8a80a300146ab80bf008a3d64a08866d0cc2199c0038f9900a2085c9f4895280a302fc333866d2822101c7c58f8f282201147ac80bf0cc2199c0038f990cda00146ab93e908da254a002c0bf008a3d64a0880050cda0a7c33086671ea6001c7cc93e9115e265a003c243087e17d430b4005808248fc70c4001808238640008d5701b60222000c00104ea0144002833b008238640228f5905863d8405f80070006015402c805704f63d4ca35904b062a0ca419785cd0bbe3dbc7538f8b2346040c3da809f0f99022600082750082386404491928003014405f80411c3200046ab80db01120a8410d80a88003010470c80451eb20b0c7b082af0002014c02b82e90f36)) (q (ReplayFast.packedGroup 6 0x24b606180c1004a01d410f436f80e60dba494cf05063a41d2260c959134213044ca49279d8a061c6974925831a35ba490c3ff2552174a48fc09f0202157c69b4843a096210c8c8491b8492093c19b48438c1e5a823ccd3ed16d21b5c657400b81961e743cc87810e9a210c00580b29233092c12382a2922f039414a943c922b197434386aa92271a9406c84c8921b04bc28a924d00d9241e2a3954291f7241c95a8b17120e173447d92f9161d241e3948b1891f72c6c58986052b2a12040cc882d0ff223140ba89c68c5318b431496be8f8b49c458583c716191e3e31d863f09065334a71421997de0b9c587405184d64ed41eb8051043108562ca852c801f0f842bd9304801308ac007874f0166002400582148c5f0914199444f8fbe21ca1f0c90719be21e42bd87110c5e1c84483844f0f1e1f1438087050cd619a41f08aed17de23ec48689f091f70e6c47d81fd050e27c2483c907089e5a1245dc159117524360ac9320917721e43e288ba889f113c484c71f1829241e2d0870b159923ee9d38bb8889f23ec38f844f295a27ca227c44f10f215ec48348fb90f215ec47d8909089e241e38f8906889f1c8438f8c5704d613342a085a10a521c2c2b6844f2a3a4fda484c71f1775241e9e18b20920745ac38148ff8cf21c4247dc57b10f21f1445d839b11f619cc38d871f18ba15ec8c292170e0619a462388d517dd23ee2bd88790e2122ee9c0838489ab22eca3784d491f3197435548f3847a58aa23bc6850cba1912172c09f0fb61e341728476904f1bd44134665815602b401193968807199432291d504e2100c01748f18116058a477c5fb0fc9212e32c884a8b2f19e4208859722e523b618493548e7700d401b86d50bad128e208867b0b16114426987e10945001e003873a91d7001c91d484f800e213a474c00723d11176003845c805f001c017407f800e01fa473c06503b9073626980b10399119e34396528133026423348e58d9a48b2471c12d022d238636991b691bf160c8b148dd8de2288a449c67711251fee02387fa91b71bd49864675835a19d20f2c14903c901ae067806a80770c2c01d43738de20dca07fc6c901fd2366328951491af1b3c90642778c4e09da46ac54318a9234e367919691a31b3c48f43238d9e0c8a466c3d5277923263859388918f19fc9a248c58da645b23f2c67b0fc9066632881988bab15442ea48c38e3e33ba460c42924f1079e11481e6917715ac908472f818e1cba000c04300012166369885891731bdcab247ab8da61eaa454c3c92c01226e37b8b28912f1a54afa48938c9a50d2448c4d322dd223e3679146911b18f497448878aa25822386c6f10e191e1e1ea878687f31bd41fc48818d9650aa43fc6cb2725192e37a864a90fb15849814833800e1114126923a900f08dc92547fb81ae48ca15bc1bf025203ac27782b729451d265b78ca9160a28fc1b18ce28b0b16145488587180d16162c4858514f90c0618083af075a2b52393c3b32b41086600381610c7e118410c46ad833e385a33ac04f00960694329cf8d09363e3a2f2c1ab034e38622d9c04f0092414c71e849b209915e62da85b320a5135695784ad2a6e502a249c83928621202209c2bf0c41101e07a944725c10a7614e829129890fc619b83be83cb52840f243ab875648c461f8503156d0eae5538aa50a122aaa1bbc42b086a375a18bc49727122a742bc8ac286030eac4e442b78ea21f4c05a800d08250aa6075941a83c700c4069873e811301dc03a861a80e319d420886010bd620cc251406f886210dc891406d825e0462035c16f0e9252c201fc66b05460aa40f6820a807b0fc4a7440138d9e152c961958a800f02244a080070dba29ba003c931000e24b40098723127100ee36883a12bb900e63939374800f238c04480071281005e2698530800f01bc0368377007a00fc00388a71249001e498800700de01c42e686d90c31001e01d8925000e233400b806f0db21b74110892911f20d7401c403b807a00fc2f2403984264182009c01311c600e493b4013862a004c0358039242e1c0c334800700de19ac1808c75007a2334492892d117224240fe82e71229004e0358039242e001c03787030cd60c0400988d9132622044614039807200ec1d9890280730e6c01c800703c617ec15b88cd11f21fec3e1883524fa1b6449441e3807200ec00383b72102239c0f142e9830205b46ad41e383c624b201dc03b056f1b7401c403b80721b6401d806f073600e463a80710c320ba432e86870d5a0b8c00388cd1252240c47c825b056d0ba601d839b000e0ba449888cd1252240c40388f885d3241c62b88fb011a25b20f1c01312621ca4490403b80721b741da8c75007624c44928929110e238c47c88b90d9617fc184835d03c505ae36a938280771b6401cc089128100568908e871d1212647424013892631d4003806d00d601bc038801311be21f400a861d00724be44684039800e005446e92b511ae234c3028649007600fcaca819907fe05d478a4015800e022447092b511ae1b1c44986db11a2234c46a855f099a141436c92ab0bfe236a009cc750112001c00b803f00de01c400989a5256a263c00a865d11261b6c4aa896f12fe0ffc36c86dd044218644ce88ff23ea084c4b3858b2115005600992b5131e226c63a803b007e01bc0388c570c3a) (ReplayFast.packedGroup 6 0x34da6ead5df030a062469647c183221f046bc4d7d9ae21f047614a31a06e3b3c0c68d7c945b1a64516498b9baa262a516ca2d146110f621e842285230a449954d7582ea35d27b5c181030a34727adc18f1ad93af675e8aee96370934abb48fb91f62c6a788c3cd24a93af656c887115b52b1e1e28ac69b9b0094049947c96cb1a647c1860516c910ce7f19117037239f2217c433085e447a357c6af1d7a3b0418c8ec29b334b94222877c9a63198caba4603806600dc0188d30819f033c7c5406f8c0601bc214d1310852449a663c047198d311621584311f11262e7888e99025a3b022fec5fd188a3122178c0df13160bc405d80c1004e025458ec421163904de7b5812b026e3d6c3518f7081ab37346cc40cf81aa033a7c5c0cf01b203446ba4d27806600d40188d269eff069c7864f3d949a0b9c5214cdd99ba06740d18f9899bb3cf40d490028c171a8c7bf4607895a10f43bd406f885601ba301c6070c16180c66e4b05867e0d0c8084617960a185a744ce891c6d3dae09581371ed517f630285fc9f0306cc7d04f7f9efe06740d18f8e8ff706b4702477d8c36184c12496648ef71a4422fc4b1095a117c21041d781ae075c3bd877d0e821fec0374f7f9fee06a479a4f5380863d4a561c4a121a9185e30b8ac31c3a06f47954f3f867a3cfa7abcf2d03463d827aac19d034e06a47f34e119ede068c7974dd5826238426e6cdd50d4637327a9c047008a3d5a357c6af06360c748054f41a03a3efc0ce8f5e92cf16bc4b34f11826604c40948f42931701244c54f0f9aea1a7c6be4ebb9d661a7c75d4b0595862c140d581a71c093bf66ee80cd1a353bae8d2952107bd3b4606380d31cad3b1634f8f629b47368c34f8d9a819f3b1406780d71b353b166b680d3203903260648ec501a603346864ec59aea031c71b40c9819e035c0648d189d473ec434f8fa89d133d240df90529d0f06940d48e5a9c5f3b1c34f8ece9c2304dc0958e9c9bfb407434f90229beb3bac34f8ee49bc729a41e38a909ba309141258336816f06ac0d280b71efe126c7c04d899c5e3d040df902093532a343028a86934f2edc5d59451175d268e4d389a30e3a26a267eccfd0e4645426bfcc0518a61f9461a4d038d32340a4d3c69918c61c8c4d3421984322b726bbcaef05ce2c82697cec71d4606946fe4d0398e2318c38e8c5c99fb31043948c5c99df03bc0da949499c7069479a4cdf82620752669c6dd2681331e0208e10998703ac08d4cbd835a06947cc4caf835a06947534ca9834a355a63ac2b1056a37d2636c2cf07bd31563528de298771a9478f450d8f8a2c9211cc57d0a1908be6bd8faf02f640d2116c22d045e08e41159084845f08b483c822f213908b6116823b046e41f25b7c31b063e41b25b5c23b2c7d2da6161823f043d003e266800e90bf0e0c0c3885e965305dc0bd8d24870749ac1c14b059e663e8c0d28e24958f0f3c5864ac3958606dc0d081b31c0d2b0e30b819f033a383a004c2b300111f363cd87cd033a068c70c499593ae26b40ad89e89327264c4ca479b95861f343cd4ac39c3a3cac0df8fae957b295459e81d3139129ce2168a72856f10ac24c82b69577365476f81751f752ace7978e9d02ea351a539c4a114e52ac60468a048a8b27842a289e88573084c2cc841105711e4626992dd0f21232e36b93b090df11748ea47b1876a4762388c4d30b1e14b2333c2610c3f199c322452b8b2a152c36787b10a561cdc43588790dfa187c388452b8b2a1ec446584cd0a961c5c367926926fe14ac0a986250c5a1bf4430886f11fe4df460189e713de4dac5f847b187aa0f341e9859511961c5c6318bbb17222c845f893b50d16053c41587b105e62bba555c3d5138d1ec62a59641237a4b023d2c6430a6d0ae6058868306920ae43d886350f492a9e09784ed0a2929ce06382b694df07b41034a2395022a442c68a82851b0a3414c94c4934b008c05d49a1890e4ffa3e6c19f0f9909ce014802304e5267e2af8216933b132c9af499b82264a040ce81a51c5526660ac85d8932f1a9496749959f5e16f47fb49938b5616bc7d448bb889a22ea4c8c15914e5263e8238a78931b3fcc2de8faa9317037c03f495192a234cc0688ee492a3034c06c8d28925f25444978ac7198e163c66949879a7236cc18e8d889137226c6f58d3902f235a244dc89b1ffe063c75c489b82ea05f4793469d813e193412b844d2c2a056423cc819103a1f6c3c6922708f2579434e889a930b0134121807e92ff074c61d81532c2620724bdc1d302a2525c94447f386121fca2fbc5f70955201e09b880692eb054c52248bb82b20e7cab788ba92e31b4c8b4958e91931684464496f92061c124b6c257296925ae0c681871d9925a636986d716d524be4978cbd157924be2ca8ab2924f249c6b9902f031a3b12493c92f0306249a4b3c5bd0b7644da4b0cdc11e0a060481a495da1f23c1426d910892b313ac486495792ae1a943508ff892af3efc34f8fc692ab09ec6de49538d4242b231bc3a30c6d25464a885890b0615f4661495192a22b0c2bb8aba92a316042bd8ab0929f52ec10f494d899a45f24a4c159001d251e4a385bb0b7a44524a3d03d0b6e40ea464c8c90af6162454d49419e760694716463784ae196431b488782a6221a49cd071216a0c7477e49318a6a0592497d38b1df9))) (q (q (ReplayFast.packedGroup 6 0x3d5a147c445245508b603780db0d32038c05680a705360a3c04795131ead075e95682bd2a25036e502806f045a147c36c869903ae4fd4a9b80db29665354166941727fe402461d41d78db21a6480481d68a3f2814768422d80de1b6411694250c0d08b6504822d060615ac82e422d80de08b434c806f0a3e4fd450286d90a02402442f8f1e8a3f281403786d90d32147c97189ad27fe217a504ca050db21a642e292e3135a37f44d981851f61281603780e1029607724d8c4a3190e153464a44a3940a283c2a58a08856f033415b422d81aa4ffa037c69900de3a2425189b10606540c7ab856b0aca481c36e81671bea08b24dad05d0bfa02fa251ce890d321b640379009094526c67448ed08c1706fc72b4409804e1022251c3031d464be44d742f189464ad44d841d79b121a8405fccbd1c7d01be66986990db201bc05f94d50c0e0b1417f9409276e0bc205fc6990db24024037950301aa0c1c7ab8693255a0af4903860b06060ab47448501017e4ad40b381d6817f1a6403795031eae4ab490386dd1d1253ac1568df5066a08b40a780bf20b9182e7429474855b368c95691d2845b0e0c4d741d7936a338c251413199ba3d42037ccd30db21a648048e891e820c0c0eb86d92a060354037893f004e00ac05d92071d46058c713406f8dba53ac6fe89b3026226ec0188ea30d2253542d080cf0db212ac31d901f08c245fc2f09207059e01bc1168f53055a059c30541d78db21a6480486d9087a3a247a083030b42033c6fe89bb13663a8c01881312a06035495b80bd018230ec01386dd255a0b3cadb94eb045a075a7a0ccd30db21a6480486d90c0e3a242808ea306063c7e4d792b509461a7c8344ed18b8a0c0a744c14b01aa0772743c0d11da1382685486a5224d370e87d846d1b85176626685d89b1338246c440bf87823a1c74489d713c227944fa80bf13913a267448187030632bc6834e89ab9e57444b04e87abb6571cae48e89031a3c7a704ce871c123d8272ec1c71cba57540d48f889cbb39740d681a9030a37ba72ed5c7031e572234fc69f0d4a46fc7b181bf1cb9075e7a981d699c71e6c671869f19b93c7e4f08ee58976278a763cfe902de05b469542e99aea1a941744d759aea3acc81b8fa89aeb35d481b816f1a6535d66ba8ec69a5f34bc74481811dc92ca65948f9c9e370e8c1d38af09e1f305c3918c149dcb35440d28d189d8b1b741114ebb958a3ec2751cea31bf926de4db8f5e9d4726ec0c089b29adb1a7c35290a280772b4c5788adb00762b5215cc3cf057110a66b6903a83af075c1569023085138de0c88ebf02f23e8224ac4950cd24bac2488459081138be33682930c890ba6174927490bf37f44ab8ee502da217a46ec6cf11b92196432843b02e606246914e27987626b2709c17502f205dc6df4df5877a0eec14a94eb066d338e71b8df5033e338a6face27033a384a6f6cf9b04fe3e826d1c2c523a526be4d789f29337266c78d4d6b930a3e2c8194d3b815a0e0a61dcdfd12ae067461d8c558d4a3b1261dcdfd1e821a8478f49bd937a35ac0c49000937b05bc0b98dec9377368c3508c54936f1a847c849b5936a17f469d906d1d7526d67878ea302ea38ba4d9cdf50d4230ea4d8c9bb0e4626f24d7c72313e9128e4d889af136a26cc25189b69fe7029c15094cc9f633fe47f9499b93363ec47634ff98d4a3fe278fcf1f12ad266e4cd8f1a9caf395c3508e8e9ff31a7c8584ff3a1561a8489d4e379e9238dc0d88fa89e3f06747c8485f9bea1a8c61d443b90be10ea78dcff51e3605b4828499b830a05cc75946ad9ff2266c35692809dcb255c6fe8ee502da1a8478f4fab87320ef2772cfbf1dca05b480e4f099e36377c0ba8ff49bfb41546fe4ee19ffe06747cb4ebf830a062c0b98eae9b8b3d340de8e3a9adb37140c08f089abf35b46af8d29030e3b826b6d01b1ada063475f4e95a47e1a44258928d08c602aa09bc1371ea608b41564e1b965e2cdc596808d168932f665e8e951c35365eaae91dc801304b40044d5f8302060c6cb49859f56357c6df816f1fb9064e0bf81931ab1039e4c282cf01cd3eae0b8818b1f553d6e949853e9dcf3d6c7738189030a34a2518cf0714610ba67f982e902de34a2836c1811ad526be4d884bb135d40de0b681811ac53dae7b58e009dcf367c0c08ee69bab375481b506993de27a44f184a313cd41961c583bca0c7270417389c6a0c34b9c60b505da0ba2a3282fc1771f593ec60bc8fa89ea33d4482f81b51f6104869938c1081e303c4090505d8e462a3a742d01f0c3d00261a08008860b0b041824c4588563114a7d81a51d0940f634888311639331e0218cc6a047075c21782aca03f1104a8f4e9583523a52808c1410a45035603b80730a4500de01b803101a9402622295010c353fe64cd8f388c1733743058b289eaf50249db852296533d5c0d4819d1f89217e4328eb702de34da1c1c85f07062ca4b368ea89fe70ba47554fe99aba06047564fe394d2074c5d94f07ab62370c0c08f069a7705b40b78d3a9abf06240b98d5e9f8f27cc4e4835d139d3eae0c38d669f1735e40bd8fac9f1335540c08ea49f070e7c1d68bbc9eb7407c7ad8ebe854f0cbc1534ecf851e0a6c3224dd5a0361a8c8184d7d8c764d1a31cc6392d451f066ea8d7d0f8234940c98eca9bab37540c381830316) (ReplayFast.packedGroup 6 0x12242514aa393662a8c4dd4e4d9f4206d47a249bf937e39348204f519e163e8c0e08f2a9e2f38cc0dc8fa09bfb33f46fe4e37a7c6197433582fe9b0717f4623930918ad34b61238358998b00cc0188d2c87db0fb4a654b5d848e081a485cd2d1216360a5abce371c5606cc70b450b96ae142c2818b5c96af2d442848b5694a70e549a74a499492294a4b3c96719892c6e7a88f4d03663862354c6a91635259e4b38f16998b259c82c85ab209d07b60f68cc49dc316ec7704f51836e3d324dfce4d137d3d367418fe703623e1a7a0c4ab2a6a12b2664c12f026a04e474e48c39992230a78fc3cd17511e7e15e83e485630ac4115879e9e373c6c0d093689e373f9c0d58e2c9c9b39347aa8f3b035e3cca78bc5b70b4e414a785c1b503763d1a770c5b71f5139360d0819d1f0d238e19f88e29c5f295454783a114d132be6578e02995335ec6548d1e834b3a0c7c381a5208137167178dc5207d25566b8817d1f4109e613c907312aa42824eac2b5056239324dfcfaf03663d3a4d5c9c7137e0f541e889aa937f27541e789be9da3082c15142a580ee0a92762c21d06b1363e6d78d530682363a13cc2791b3a09fc8334a61a172421c1a08f7884f309f413c8d8492a72a945308ab68d9b1b3c36686d116a515164a98544996b32d4604850b18493afe9ed93d715a9395e13d900a996b14242818c1495cf31044f583af15cd32961d68b3c8b6b16d46524301860227d457883a9168d29e653c8f1b15b60ebc5de4a7993ae27041d289f484c7098c01745b58b4616c42da905894cf38f40de8f4e949f2b3c53c8a67011a2aba525c66123d528fe72b8a3e83ef07dc0468cb49493293c524808d14953aee7f38f0d02ea372a257c689095e4a92751d23f0156023c2584e9994e2315a70fd4af128137ee62b8b8f06ba2d0a6e4cf6b1c75343e7858fe502ea37224a0ce991d9a35ec0ba8fae8b5f16bc4a04c759bc23c740ba8ff68bc331d42f082b1056a343a2f0c5e11a2d31d663a81751bf60ac415a8e1e9bf738941598fb498eb31d476d82b31bf53a6674c8eb902de34e274cc18102da35a2744c6851d09395e72b8a1c9d0b38248bb4e5793be02344ea4a7194e2304a461c8c318ad391e0a692149c7f3e5cb198ffe9c6f06dc0de8f389c0338045474e2f9c5e069c0d28e809c5f3e140d58e169c4f3dfc7534e09888a1aca700c72515192cd65c0835d166937f601c8c589beb304c62383ff17dd12bea8c84ae85f70bec1df4d8d899a5af230bce93033e3ffa17bc617114901fe17a82f700fd0bee17c82fb00fd235e32788d69b1318ec31f86b08c1319e43044d258c9e234a671c2b5273133762b093bb11ca2ba2661c025259931a694982be98ab315424842c98592474a62ac4592c2d25062d59050857b0af416386448ff757546348f97034a3a4a3e6c1b91c691f168cd83b88a1b1ca454643c38f8a0f0c286479b8f9a1e6c4a081a90ff52b2e22b92928bb3056c2ec4aa382ea255a4dbcc55136d2a7607a93cc91932b2c61f4317862e2a744648aa28bbf157c2ef48e18a962382213d5d32bb50c1699e8426847f08fc182400f8a86003a3e6c14f0f992a9e37a9654885b10b455349718a9225c265ec591253515e62d18578885f10dc2174c838252330a32cc689255d0d8632c836098d306a40d68e169877068c0d68e2a941f3c445ca4239953a232411c48cda7aa23341e48bbe894753342514a0993e61c744fb4217899a085a502cf171fde05d46ec49b59e12127c03749b1999230fc57b81f892a7151c2ad855918d1219669f818f1d311ef6686818f1be517861598d8c8a3f1a6c949853a894738bc8c94483a37e254c89e446b88d63ec2239c4a3136215842a98c8288d726cc0c789ba88c7118c89c8deb08da44b2231c4631ba611ac6f0446388de11cc892443b8876118c0b981891ad1118e7d7817d1af511064fb89e90b1a279a0bfc44108c605fc76581711d6d05fe75f817f1d51118e2208e370306417a220c4411d863afc78144419c6e40cc0b68fdc887737ac7ff816f20b5109ea148332819f091406742f1887621941788d59031e3aa2178c17d02f23492116c9f703af1c844f5413780661ef2067c335041d01be7008d1d02ea38aa01bc6990db201bc0a3848303ae5354348830301aa402429194710c0e110441892af0c76118c01b80bb058a033ca6985bf1875033e2f085c50e023ec417889bb0bfa08b42398e08806f075c348806f028e148c418863b060651c49578441084e168434c86d920120354a818483136a534c2df8a050e06147c08595ad1c8e0c1c0148957137600dc6fe80cf1d8a05bc09b4a0583ae26d403781470a461a44418846128e24abc2b949b583ae01bc0a385230d2220c431d870120b9217e42f8ee1034606a479c485f9f5a3d340da905a851f356469f81b51af508b65f9872317e1075e037814703ae120c34c86d9045a0a3c156852308820354a81830728ea26d428fd6890221120e36e80f0845b1b6403781470d320c0c804822d2806120c2e2856b295e30ec82e448380de051c34c86d92012500c116830328b216fc97c8eba845b03540378147294e08b2178d48d282908b603783030d321b6480485011376075c6fe94d312ae05bcab48c3b05e1075e03780db81aa051c0ee406f99a601bc34c80db0a3e08b4244848303ae)) (q (ReplayFast.packedGroup 6 0x32c465087e51559448e26d81068f130e8c3c448f181ea23c2071c0e321024e6a890cdf3031a34323dbc7b706b1447e34384b2a203054c0a88bb0a08b1a243845015980602345d54ffb8d4e41127ebc68710551ede370962b066d0bb611b82ed0f6e0d92790cde51e423fea7c0c50d15153cf679e8a8a9ab7356cace47978c720a8c6be87970415372632d95749b8b2954546835d14b9286e38f8a9090cb1bfc8f647bda9e60d620c2c185143606ac0de88651b8906166e481850f793d167eb91011f023d12770d015204d2636770898ca02b0d0480a51179c022a1288ac6610d0e220cad651098d424e7a85fd1050dd642fa882c6e90dce42e2855d0ab1c6544060d381a11e613f5e8178f73033a3f5a865c6e70dd6432a25ec0c3097a0302259c6b309661ac287ec6b121f71acc84fc6850c3141f612496a1041941ae11b823120d512be83e8a74891f123c22b91bb095d41f60ac8abea04726cc62b8ef59dea1bac83e44a3a046128a6b6cd6d220a1a8484f50d58d6631c23e7c4310f9e132284ecf0d0302410201fd185007d425e6d98fd502ea3be277dd09d0dce425a77acef50dce3bea862c68b00fe1ac2856c96711912dbe5b790aca1770e2c1dc48c384d648ba384c8c30e111456375851487a32e0c1e88b12a0631b746384b4798ba2d1c1ae8b929dff24cca834dfd8e1e34126b2c6db18e133f667e8dfd1879226677f8dbb030240c23cecd6511311e163c2879c9aeb35d42db85bd113141f63748f24a06f18f492f50258d1226e4358501381c6404a811d02302f6063475650239a5605dc6ae4f2b847608d483541719e56061c0b88d3c9e5734fc0bd8f2aa0274204ad641ef83de5972807d0230325401e088810f00e653ba7e9ceed1b4a063c85d4ce39e4e06346f54189846e338a0c2c189030a341a004c0091fa5401661f90d51679130e23684c29daf00cc0188d2a924b40dcad589249d3b13fc36f914a86873a7476b83431ddd2dbe5b781832b893f768628ef8924b24948124f29867a3d6276cc0cb01b239ca6c5cd8b1db206048094f1389fe1b7c20f4d779ba606047894229a00a403c11490068543060475041f783ee0d12149c293054219126b5cd7718ad26166df907d1fb92556794913f09b644ba004cf391c563f0c0048fb690472c2c4118b2082fb564c4aa817d02f234aa4aacd5d031e3ab20c9cd6b130a064c4aa46ed8dda593a76ac48508fe53148d591b29acb359469a816f1d6935960c0816d1ac92f3e76a8f44973b2e745e74f3f808601047064dbd9fb636f40ba8f009c8b01140208e449d833cfc7a14925924a3b0276ace9f0302352272bcd711cae406a5b7cead02e23b0218ccb6f1daa0c6477750f78492081a86ac35d1711431681681811b6542c65dd835d16e51d0e21a8742966b2cd460150ad9f923bb40b69024a15737e40b68e22a15310d428a4999861e2662851c2650cd618e46be8644a14344242768f7ca10f3f7c78281751b8142060719315282d41f60ba8f0286df01d41b74f2182ea3c824ccc4d313311bde12b86f72c3d41e6208921f097141de38f8b44a0e723645c85071a386177a837c725184941b65f1809f15c13afe9ed8ebf165d29465288c30a0d306348844f839f062cbc1d38b469ef313a42778f7898fb31f46305067829e28ea82fc71d17e1415626984cd1811413e59b8c1506ba2e0a81fcad502022b826b7c2e7162505ceada8d6f031205cc6ae4d6f9f3e05f46b7503ba7fe03542e34d5bab3e05c40c38d5aa06f3694aa29024a047524c3e0501f85e20e2c50d501d91021e82449c09f089a224a804c689247e4a3c7514ff98b9619f44134ff396762e1c1ae8c3298fb0eb45a44c7998621c8c61947e398f21c7463e44918cbe1242252c67b08221f8c41a84a5272a47326c6c1011b193fbe60492fd18493dae5c38f6b18153b1e3708d048f13095caf28789102645c48ae43b7876e584223cc64d04ae05647638551089a027c23c4637889a18dc1d185068d3b153434e4f8b87462b9266bc2e7162923ee47d8b209747335c0468ba29ed702346194cb9a42e216c1dc48d98dc231423c1c71d18291a761d1869c8d6f1c7461945078d6e141a35ed191187118ce5f1808d16fd17dead185f6802f0c2c36281590aa60e9c2698f6b1f164b6400b453190b62b8a283c6bd0d7e18cc29844b78e2e30ca23dc6f706161b5c9f541e38d9e195437e88670fea21a43ed9257099611241ff8cb911b2174c26f847b096e08d40ff85070f06078a644cbbf0e2e2eea5cecc9b191202345ce4fe98e2e2fc27f2c71718493ed66038fb18e2e300a7cec71716413e6e36e8e989eeb440487e84eb1ee93e46a8f853e98e331c46318d0318b11b4636786d1166d3e2e430881310ce1bc4269855328893e26269858b0822494c3c88819106a1b9ca284f87819a453c9f348db90ea21ccb2388da9eff18142294f6b86161b2c3194f6384ae0a1a319c6f70c653b1e26984d092d71b9c37490c489173b1c4b5408f811e122a7afc26b28f53a2674486b08e1330fc3848c3c925324a485e4d6189de35824b5cec11ade05d47cf4807900e3b1a4b0c96112d635ec0c18d389eaf43247c383412111002606580089dd33f146d081751dd13d4e31d863f0d55370e6e1910485bb0b7490044a39b4a3bb40ba8fc8891312247f980ac8913) (q (ReplayFast.packedGroup 6 0x1be42b9950329d6035446892071ebe0bf42d78145264a371414a892491a3059c53f894111a2298a538c0372a0614049a08541173e2e3c8cb8c570db21be48b88c23182629c408a9177240e0d14112929d1eb12e7e36c950301aa4d0437c868723e638745cf8c91240e0bf481e8661235214d43cd4c9187be216c1628f54973f1a1ca8186d91c3a038c8f994eb26821be42b9865f28fe4b1c8a393e30bf6051c3cd95cd265e0cd47f98b35190e164c4b043c38df231c437c91630b8e14048aa8b9d078644f25cec14728062c6ea728c908787171c1e193410a0203548aa8565163640ec29a8b9d25c2488c5cf8d04973b216c8fd865b2cce341438b8c250b36448258dcb1b1a0a1c5c2cd8c2487874d0428080d522aa15941f185a329a640ec1e18ca7147d0f0e1f185a3224a216c1e192e1034a488c5cf8b9ca24b0f8c37c83bd124e25848928d04a32f315c37c917118f2224496951558a82341425b8717194e2e444488c24a28f553c2919419088a480a81ec0c10176009c04a903c9c3b382488f49bf937e30dc2cd8c1a997b24fc7a045978aca165a22fc68908bd26fe2ca858f1851168e4df8e1d0b451e46208879099233d4c29f459793d227944f389ef13ee278c26685969537465c8aa458d8b1a324254cca5d228e2e022c6ca9b192232f42c6859515312dee0908c50953f0af43584a97a6ba512c19a4a5f8cc246a24a9d1ed152e162c55248d191a22a7c4a9858b14bd105e4748417005d0f1e1e383cd16f629d288cc02d0445443e88c910f09b63c32900cf6b17612c2e5868b0b011a2c82468c58f0b2623428f6c58f0b263202009c15b0d9e0c2c1d086fd0026218431a9384a39b1b744f291cd13ad21c643889f2a3d727dc8f4c9f10e3a27ca8ead1d51751476e9728df4a3ab18cc5f851158d0e4454b4351cd9f4627ca8e5c6d913dd47269d58a42a38f0c249ab41039392270408189ec907b4f14129883ca37f0b8c23851bdacca303a8dbd1dd288655f241fc595107d2ac61858101293118161d99555156106663028198a357500c19a50a180ea09148e34ab1a30a4fcc9df499182a626424ecc59524151afe12d938f0d7e209a4e8c9d1156227627bccff11e7613b47fe40998a6a477404c4f759eea3de48504ab787760a9c1de4a9f953e162c55b51a5951229741098a4ca157108425a4ccf822a2e4a5ebc11517211196af98464973f1c5c5c88c03184a04542ce90ab1aae06047534b9d999e2e742cc8b9f194602345eb519b9c2a1bacae64ccf999e166464d4a9b997a2a6a8cbc59b0b3a2fe28aacc290b32301a824c92722aa2582142c28517e935de6bb90488d77056c35d51938b2a46262c88aa0a2fb054c0ac8a76972b3ff43758fd488fb054c23e4abf879e2e52531ca63157d23b61ae88eca02b25248e5945097ff40545c048d1973232044688bc695bf2ffc0a28ade842b054c10a48db91b6460a8bbc3c5241145ce0a98a5aa2e326bc4f8516fa76a271a69dc3bd1a7545b60928123004601cc05e4f4383823d0a8b5d05d151518de0ac863696df0dc46e28b6f2ada2492425c09f109545a65488a8b0e322a3a8b1d10b1a091196232853ea2bb2fdc5898787183145560e08bce9e373c6c4935153a65e0f9c645c34f06690d4692c95a106a20fc23d6c7ad19154546230960e90071b044014d7f9afe309a8a7c93324694406880914baa3629a28a3cb85170e1f945c6411faada047a438c9d710e2273a89fc9f5227b329c4fb42018cc2080423395c0823f22dc05580ad0f36008c039811ea25b44b453f513194860ebc547512197e22bbc60a8c49013e0ffc6e9511b9522442e9308a8ca20b0f54590479d8f3a1bac24542a78cc2098417982a72515322e668858f19b12ae655c858d15812a6e645859b1535432e0a98c3692d7432c4b5911aa17f441485f910aa1570cec08a85211e9d263e0a9898e995f0f349b34a2b995e572250fca1f144a163c5154a1f8b2a166c50f4c69a3a6037c63447ad8b2a1eb271cd4af0222043ca4980730046453405e879a9c2b42ac71c81ad03523852855d32d20b13e8e04689ce9e373c6c4b04f55877a29e42134a31982a04045a24899835a42aa351c8990d4628c26afc4612c712c6e58d89408d471a8c6af4f5187a62e4a63bc59d18ed335e66b8ae29c9b39340d181a91e61168e4df85a31ea23d547994f1b835e070c71ed1211c650f1e53a83c714c9389e7138ecc9c3b06bc7a847cd8f9a38f40dd81af0386387271ec7cd1e363ebc0db8e3c8f9b44c489e87cd1f4544f60d181ad1c4944c678d9040963722dc58d879aa25b2a342828a80a24f26b41e689d6a24b166c1e98b84a13b0d541f14a078b3a166c50342d585aa0f9283ed09d1b953c2e14d95a487970f2c4eb4dcd87a62c2a622c6a515152c6e091962502491f8e3f18bf488f341f410343a3874611e24cec14f163516be23f934c8b47068c785451d8b4616ba145c5830a3907b614581ec932f017c622462b81b2265a073c2c101cd02de05b872e84d3373413444d58ad61352314c62b0c5122e61e288b88f23162c3c849498b3226722a3c547129125fe2a3897e92431b4c490490d81de1bac4864c638a46171a3f1cc630fc532c61d38bba994f1c5c4f9421b874a086a650ca17145e0ffc4ff4c8793d227bc4d689e70fca278a556cca7190e) (ReplayFast.packedGroup 6 0x12c3cd8a29021612d4033410b803a006c02580490f36058c1bc8a29003e013c03386dd0db600dc4be8965068a2f4447e406780ca0074085810d1116007400d804b00921e6c0b183791452018c053801f1cba019c2b389a3068904360248065009e01a429284ad0db6007c031804b00921e6c00d888b014e0074a5e8d2f00ce043426043af837a3cea17bc04f009641347a790590b6649220c2c10b00cd04362c4859d12c5019e445801d0036058c024804b195228ac4b081810716517a026c1a91c69007e0268935003d0136343801f1116012402591f311ce01347678a290716229421383af0df61fec45e853514bd01364738049003a006c0258163137d007e49e801d003e006c0b18f0a80431a1c322401fa8a60194031806700d20bdc514801f2952336c2b483b5280d007e44582f714521c0c032801d021a018c0ee801f00420124025806700d259ac103804d114a061429a8569080a3c6cb32838d0d6611dc30c42f78e06019403181dd0092012c17b47038cba3c2c1c587029e17018c03281dd1d9f012402589be9d530ed41cb4e899f2a06c47484e63857a0f9a63fc65118fd25162a78f88809b018c0338f5f009a0bf235dc54f0d7524d64a28717126938de1298ff883df1a2c0f7404d809a012434582e091cf018c4734417a29a05840af84610d12196c322826f082d38467f48bf49be71c5c62441db83b6306266cc59d0b2633626f1d5cb1c2206a40ce8fd49aef1c945de4cb193e632c462e4d3b8db63092663c725177532f68dd84aa88f7133423d468d8e4a2e42336c66d0d190d7659c8b8506ba3092653d59b0841327e36b964899233e0c64889f499371a1c8d04c919f0632441d089d699233e0c4e44c7f899a113497f4c6588c2488c344951924dd2f767e481b51ec92f4e78f8bf497a3045418b4bc587664c6a5cfc9eb173b27dc5b7c71f13e52c9e04884268c531b5c26683090c512b0e7be819d2069241e1628e36833f1e6ca57819e83073ebc7ef8183030e3ae46b494af284a1e6a3e3c6db27a113ee27d93408c6f154431b46c181ea4ca2329c43502721cfa24dc6531cd6438424d90d88ca7194c73184991cc9194e24f8ac287d70fac7b643178ca6386211cc239062d16b62d685a921b918d618189668c5b19748fd454782b2151c1f086c10e6e241c31a862d0f8d003e1e0800e963715749b14b0b9072205c3fa8c4b063e231216dc3e708ce0b6a54acc7f152a31940e48b268d9b1b3437e4a718cbe115c34492a5299a3b3ca344a6d87360cd41804a639d163e340d88ff0802b005494384db2265288e5db8bd117a629b43f28bc4937f1e6c45249a59bc60f4c1e28bbe8d1f1a5434791b2932f023462b45bba02e16ec848498b8db6327a46dc6db006e171a460d01321023c2a362c42b08da4c2c46045638d8a158c9c846298c52236a493d18527462ba2468c14f23dd003e0a7800e8c134c6494c80c286cf0f342ca8608825b04b4a6d83668fcf050c19a47cfa5e629e22cbc34f06e110be10680250155099e5858b1284c7099c131419f833e3b346f981b91d51067e2178e03033e3ae2217c1ad034637c21f5c4ed09d643621e1c5a325ea1f32071c5930b2a326a05bc0e30dba1be405b8c7086cb411c4ef898f17b90d464df8a22816f02dc2e341efa06e0b6a0edc717182903262228f53106102de2d786f901c6234405b80c906ca2e742b280d5227a076ca2d903b25c225849118a9a83b703545ce85652a06076c33091f1076203048e0879b0a6a40ec1c587bd06b20f0c0f741db973a540c06a82fd077e1acc6c494e70f6e0e2c29f40c9973a540c06a868b10b61b8402883d72b424ed4135967302c2196c74280c9256e486c825835081931a2c9118831058655fa05bc5af11a21be42b9947f0b1a038ca8180d5016e030406481db04ca4c5c1cb94d3298e109c89e83ad22a64ecc63e41db8a020bf43599037105617ec1cb86850b2e534ca848960819315cca3f80d50182540c06483b12382076c0a0879b28860e2c3de41db8a46451c14b8e088193540c06a82fd077e1acc70494e70a46051c0a087b7265e1e6a05bc6f90ae651fc2c6865f08d2540c06a869906761684157868b10b61b841eb95a1276a31ac9b0882b2406404c49f83bf29a6531c217847f088a539c30c8315019257344c585cd227a076c6978d7700be13243e787e707d61d348268ddb016e3a2a468c5af132e15941b28465134a2e7406a8a6307ca2344466903b124e44f2531c0e3132e15941b28465173a035437c885b1eaa298c29a92b7246e1b8449f4a638df234ec89e49a5aa061be41de83bb0cc2216caf88e890c42488c2d783e5119a2a6c0d24997aa06035437c857302ce16bc468868b10b620ac90183bd14f2111429181411eaa4f647a248d187ca168c3e689a52841180e6e882fc8b5f1be488d442f95964adc3708cbc8787032419d87bd131657343708359005a09bc49f81eb2b6e3fec6638d27017e08ec21786e923690d960a093a91635076e66380c90c0652fc1b290430f72076c4cb8d2e81c7171c1e186f914e245ac2e383c314e21b64a8194eb01aa1be470e85af0aca2e744d6868701c647cc468920705fa198410091a91b8a14d424548d187be216c1de833516dd16be34395030db238740718a710df215cca3f92c7228e111430c8147135a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d640f4881903ff563c8b989ca83d317ec2e68b5912d219442a483ff089a23d447b92570fb6174c23a961d046a034c21b81ff010a09dc0f4877f0f021cf43a5844301421fc44098ed314b507fe5ac83ff0ca21f6cb0e844d0a9211d406992570ba607fc2d085cd12d223d447b85c9104e192c337849d16da131c40d88f90fd22dc491e88e108861fc43fa881310ce562c37e827f0105110e266854907fe231409a84de83ff16843288b590a920ffc22688f511ee20e424991411896206440b823508721f6c3fa84752c3a231406981350e7a01843bf881f03d2192c40d8aa7241618320f4c1e904ee07fa1e8cb5907a22d345b185cd12d215248a085ab18fd0f465b185a716c62d6446a8b4c82d7043ca2985b51825043e2da8c130c9205ac324810f0cea197460593ab25f22f8c59b8c1513ca29fc82a8ae10d9610048e388190e6e2e0c92b87db10f2212c9e283f316261a2c9da86e10d56510c60890f70fda46f2087c9e50c92043c0b5c9091819043e33a86490cba05ac60593ab0dc60dc482783d10d1618b497c968717c6154408791f521c2110c6d9846d21a1043e94b810f21d236cc77c809902ea3f521e8d04f06e20f441f390c88ceb1924605859514fd19260b58c188c53578c86b416b8b6a302c6098629181e485c2e48b370dba2e0c184904f182a1bd41cd83b515c21b6c0b59055203918a64f28c0b14fe054c2da8c130dba413c1b8865d230a4bac9d586290ad6445483691b71ab918a60a98c0d23e615f4b13420b84ca52e4aaa90a1041516d69d582838c0a279420182830dba413a141c283181e100c34c86630b6a303497c84f3236e1b741b8920705fe18a42d9cfbb1dbe2aec0b693d32031100e3c18c1885071e0c60c85b5181a302c30292070c9217342e486990dea2b84589867704a63e4c59b85b3050620941cd883b23b2100a314cd6f15c116d63948c148b672b842298b3686c7315c2d9836316c22d2c56b8a5716ce1334226815320e2133a1b1c10106c62b245748cd50b2a0ea4782436382020d8c57f8af513b229122d9cafb16aa32b4aa583a903fa41d22b4c5950c51153e671910c8a7b379c8348f228a5f2f8c6768be48a4f1b2436586c716a513ce63d949b0b8d10060a9931286fb163c7bc403d89e62ef45dd852f08d20df432e9115007a29a427386dd0d264ab40f0840b0802148446483030a123852200c1e108021e6a205c65d120e1ac2200c1e109ce55a49a0944b0f3a275a01ec37d0cba10045dd852f09ce1b743498469256a059c534840b0b7e1b6495689150d622a7c5db85fb058a435c01e927300f6050c511951f0a4e2dd42cc80148a4f4b1480a8bc888171b7434985c726821ac495682c50f350df62008bbb0a5e139c36e840b256a059c29385bf14d214f45bc8b77139a054c1be453da4024b145d645278b8e00dc5dc440b977623243948bb888032eec29786dd25d62dcc4eb8bb514d211a45d684cb0a0a33b42af899f176224842fd92b50a7a07cc0f08fe308161002279cbbb0df2153c29784e709e6149c5d586d922b602dc23291511abe108405c959889e714bc279859914d113ce24b84e70dba1a4c36c8bb714d21c1c5b9811509e620dc4d392b10bf62ed432d86aa89e720142798bac8a9f2eec0b38d77176214bc36e85690a9e149c2d98a6916e6275c28088908b67139c36e85c714d22dcc4eb93d10b1e04540a98f3a8ad3139c5be89dd14ee2f7c08a855122fa163c4488f3b0a024f442e3452f8db62eba293ccc7176514960a985530e21130654683cd177512d60bb9034891f4be44d8445da0be2fd212dc25b073e0c2c4bd445996ca2d1220bd37f0a5e100e2268be2871f30c42ca8a8a870323349288a90847b08f469641e5a66a07948724333ab42323c1df43179b1214fa182d4c722990bee1328ea885ef0c3c1c04005800a105a131c00504c5093600290c48403001410040b7800a02da03fc00500fd080e00282fa83bf00142014185800a53e2085c0051065001e0028006814f00145094069800a23aa033c005109d019600288e880c7001422e402f800a00ba027c04f160a3b82027cec11e8d012e83e8fdd067e3ca2024ccb51c29007600e83b10d0e197c35886ab049a0124072920705f9012636d8049003a0ec48f986870cbe1aac22286b107b6578c29140498b8e259c32f86870d621aac126801d07621b748f98a850db60f6c1c593d92bc6048c3cd401d9fae47dc34386dd0cbe0074ae183972bc6190cacb86d90666091417e946329e21aaa00ed1f30db20014343865f071e191422c809723ee1b74182801d028a556443782f901e60cd403e8619192d007e2da88c8803b001432f95e32b2e0cd419980f3048a00bc17e820300ee1d1a00dca71091d00164528005009e012c03384ff00ca018c00d81df003a007c4b38978803f16642c18962803b018c00d80651116077c027804b00ce13fc17b81d312f201a44b1401b80ca018c00e801b0092012c08580a7003e239c0c2879a821b355c0d88d1e80d3019c0328063009e01240259133062e13b4745867503ba413200fc01f009e012c03384ff00d24ad4086897d13061c8c4c0410d8b322442034c0690b1e16644af406992b6164c4bb406780ce0194034852680cf019c085d26d00ca018c00e801b0092012c0b281dd0f35019e473804f0092) (ReplayFast.packedGroup 6 0xdac3d98757190613ac44d40eb85e203740ee8127293a002475280ef01d6045c0da8f2681d7002469b817b130a0bc406e805b1a1e5274752919d02fa07740a58f210dd607842d0812729fa1d7c3b087bb102210b450280c72b7608dc1b540c7a7b20a346d1405b80120bc406e805b03ba0bc409e814902963a940be8f21036602ce3758a8c80b7002417880ed02ea016c09e8149029635540be8f2103661bac096810114fd016ea0f82f080130bc406e81dd05e2078409382f1027a3ce475b8d67001203ac0c4811b0ec220440a58f21029205f40c6898500b602cc063418985e2052c790813d09263ce2059c079046e08cc7e180b31f65016e2d0805b0a29031e09382f1027a3ce475b8d67001203ac0a58f21006222bc21a8ff481670a54abb95e32d0a455a004c0f9013605d4247800881030374a4e400980120cec07c809b05e2002eade919c801305d404d80f902fa0bc40058009293a3ce41a08fb700de02040638439067653f40ee814b1e4206243a780b3055e089436c83e6831305d41a08fb7018e010421c833b013603e4019875b281e2154154836e8013026c07c817d02660bc40c68985001601bc04080c7008210e419d8175006603940c495bb1e12168424e84c71f6e002415993d10e5e139c3a782890e823c8421584f91409131e07c809b02ea06344c2833b093a3c24099806f018e010421c80330a661d3c3a6874116d6131ca9d842b20023ce47908a0509f2467a299c09b00de53644da8ffe898f04cc063804108720cec0ba809b01f200cc3ad874116d62154215836f898e40020c4c09b01f2167a005c0f9013601bc0c4809b01f2343c21c833b031a261417881750292077404d82f101ca0dbcadd8f09062a0ca415a8fb3046209ec00591648313026c07c8d0f087201bc178817d0a660394add8f090d4a0622299c0f901360bc40ba817d067e527479c4439813603e4299806f018e10e2299c0f9013605d4247c2f101ba0ceca7e81dd233a04f40be8f3906820cfc7db8d0f059e253a21cc33b02ea03e404d806f08723c8444d81bf09f63ce221cc0f9013605d419d859f0b4201bc040804105e214cc2d78289091e3ce2144c0f901360bc4acd813502ea00cc09e8475023a435c0be802b1e1256ec11b86ed08721d0c800923d09b63fac202940108d20a247d945af80de343c0e18ffe8b3f0784178453389ce0cec08a93d11e71131e50284e7233d12761788237046205f44178fb2892713ac7ff448f837e3ffa082c1052362337a23ad3df00ea4672221c5db26e110e609a8033086a458221bc24500d10ff6387859e87ef171c4f543d1834226b2192c5bf2cd10c867868eb903663a9a18fd0f51ee606fc73742b985720c7c0d481ad1a965094707431f834a50946e542b9a0823d1c6b981bf284a38d213fc2c32a4509de86481bf1cc104de06c8137022a541a130cf4d04bf097c0dc81b51c1d097e71281bf1e6509768d390ec847732946204095812a14fa0ffd06313e107ee2ce8599144907e615c81150b3210444014195935e01c64f184491dca27cc50481950db21b6c4f7807113cd06564f18a09032a27a495a89eb0afe03ea0cac58b01f71b6c4f340a181de2562042c2f304c25a7a01ac52901f627dc0b3898f183215340508035010a339c1dd819509e651fc0fc8eae832b339c2b787fc81f727dc01a819525f2173401a80a101f60654ab88c190a9a13344b4852918fa0efcaaa820d09e61d240fc81fb2bce3c0c2df8eed0dd63c020fdc5c70a0213843fa886711ca31820fccc190202321452d88d7169d065607d80a1006a1734ab88c191522054c294823903c207e40e98faf292628e476640fb814200d4132951d032a4eac07d41e98dc60c0a07dc5290472306463e80fa832b028401a82652a3a30642a685cd12d24eac63e8c610c9e1bf44308813032a45cc52d95bf169d0656327854d0dfa21ac3b488670fea133408084e10a02171c0e7819502a616ba0e8d59b0b8d03f687d882a81f731846928c06810b00d429492f9010a0e6c4b74085806a4be45a48085183102866388035091e316a042c9f7188604044bf8a908027152c009403598322fd42a483ff099a00d40f48529010a277c46583652c361fc2042cbf50a920ffc22684cd04ee07a436a8265010a206440b873724ae1fd443585d30106138c18f925d01422902042c27717ea152422684cd03fe07a441c958f010a09941ff8651135a232c43e87f715a202861da866b2b6502162e6852902a6287c36f8a32806b07fc0f480fb0ba203f43f8803518de280c041c4cd0a9a232a01ac0fd0fe21f5c0ff80fb0ba207a40fd85cf006a0c2c13b82750daa113460c84cd0a92587446588c50886137c23a80d3063e10e444e873d247a020c05080852a7d03ee07d80fd83d20c2c36a8c190b921bd4266874481f70f4412e825f0c4e07a418581ff0daa20943b287a104fe175c39d85d307fa0fdc50e89730aa205641cf8aaf064a0c8407e80fb04761cac0e8873087a307fc1e884cd09a6328c36f8cb287a307a418586d50b921bd43a281e9104a09fc2e98a1d09a248a4991427f8f420c2c6378a03073e4d2213bc9f703d22fd460c918715e507fe0ff8bf4846b163c29941ff98320ffc2a484cd03d2120441687f9119627da0f4cb4d16b207a42408825102607fa0f4cb4d07a2)) (q (ReplayFast.packedGroup 6 0x26dc22c84831b89116624d834317f10ade2ed85c10db215ac95a86b71546192c4d991dd265e059c37f95830dba1b6ca6a816b0246059420e810108b20ada35bc6ad0d6e040481146b798162aa42c7898a8d5b2d8452b858f0db62d6a34fc17317dd1a5eacd86db0a4519d618080bf1f0519b60b58c311516316c2b48b428cd7153c782818f1b811946701818f1d25182e88e81bf1d01120e24189b70d3e182a327ce530d4a39ca325c9b3137606346b6464982ce456ca864631827a18c491c83968c630d4c1c8408b84ca022c1cb42b7a1c639b47b882b721b518362e081e0811702fc98b808b01c2099443b81e103ba052c389860c868b315c1a290ea8c0f254c60541659b8a2cd42c98ff28117099405f887703c203840ee814b0c1a1ec48f3954d066a566ca12808b0c0e568437186e102ca49b4015866d095a1a5c2c685c10d6626842fd911b227e18c44ae8c7d27660eb46bf463183b62ab2306d4170b81181e05f8877262e07843d883e723fa31c20b2c16524da07822edd0eb0906315a2ebcb5f16e2166c52c45c39a2637dc0c68e5e853f42f47b281bf1cbd04ee5168a3518ad02fe13280bf2d3a428c63840bf84ca5a748518d7d0c7204ecaa386db0db20e5c29080bf053e2464999429fa3ee517430985c30962360c14f8483136e41740df869f1d1d0a7e62b8c2318020a7c54545c383c200dc30385bf0a6e360c6118c01151630c43f28c4e817f0994b4e9547072e428c2eb80bf066a170ca6985c68baf2464a7585c719f902feaa38265072e1b6c29086d9054647dca14969d1afa04ec05f92e10ba201d401687968ba34b849688077163902fe3098d83017e37148d290848b9f2f7485e45c384ca5a748518cfc8b6b466c61f427384e65b1225ac183033e05b425a45af8f5a2ae4568459f9c222fca047d3d329c219a4047427784ee3d9a2bdd0f31ef606f473b455b886a541a2a3c4110b32298a155c66105551516547855d14f5113e379844f230514ce7bb86a51eb913562b592eb09a9145605b85c4896f1c944f9449d8aca1e9200dc65f003510be2a68d8c85870af417f41c782e64aec5f1417f82022cfa0b9c1730cd61c020b9c469074610bc0e7817f038e05ccab6900706b65a14622899a82e710bc0e7817308d205fc0e383a31486295448f8a7e82e70b0c21781cf074652040b9811108d205fc0e392eb0e021974b0589bd0dd22a32161c3a3292505fe1d1900f074655b4803817e838f10bc0e7846907464bac0e3956d200e0d6c4cd86a52d0a2bb45a18c47230e304a0e3c49d085e073c25b82c3035e071a25bc42f03a623240e783a318f6170a24ec3a3077110be217855f0ab6154460692b5181510be24e842f2d0a12da283c1dd098f052c2e044b78746185404f846925d6566c20694fd15d2579c30e8ae107fe433c85393ad225d1276217809f093a0e8ca49903f1d9512761d1842f013e026c00482f122f61ab4521442f88d20e8cb42842f093a35e41ad86a520a112769e986151b3e1a946ef4439ab4a02b4b4386b300ee01d484f442f88d20e8c9758439085d124e4ba8afe88730e8c9758b4315da07f4623442f885e4f4ca7e820f1b0d10be6bc842f20190e8e1d184390e02197431d870507360ecc95d8a0125d62fbc62384930a6e30c2249cbb915da154431b849318b619e462786df1772308c6578a8a8927172436e86db18ae2e3c6118a8b0d8e22e21d1c4390e0a0e6c1d992bb14024bac9598493093a0e8c56d8bb517622efc2e4803d025a2c321d1ca0125761c141d984392566124c24e84b718162b8460c83a30ee912de50092bb0e0a0ecc1cd84392566124c24e84af186e1b7450092bb0e0a0ecc1cd84392566124c24e8f6b095f1a74b0a8af3103a1b749138ad9126e290a24ecbf50dba4752249d2bb0e1611749758a010e0a0ecc9598493175a2ed44588bb103322eea249c673256610e45008493181618dc5704493a5d6280421c92b30ce61adc31b815915d25654577448f97522f9c96a8a7a88771b741ef44398e0219748f484390e0a0e6c1d992eb13da27dc4eb89f30b921b1c95a86db0dba27a44f389cf117226b221cc8c90e02197431d92bb25d61c2436c86131b0614dc2a291430b5644ea216d42d0d6510ae060868922fd0fae32a844d0d7502860da80a086df335c611436b81a61b121a1c11307d50cf625b8c34863304e428a403fad1200fa161d01f0f8101be004806e856744044ca42b189ee51c2154c57b0a8d0a3609a9122851318c428342338a4e1e620f1c55d03c5077e02282b0825b1bd4449406380c6077a067c0cf066a04b20c4c34303123b6c1a08ea083130cfc19e8e9a8217042c2e0412d968a0c6449c411ba35a1ef208ccdcb1a2e06fc6a540eb895e52b40a88bda818f07040e18e0c80135094004405b8586474a004c00900b610ec28e88c880b71714004d13511360bc406e8009010203ac02d851f018e3c22075cea502ea3552063c2f103ba052c790843503c216848ce817d024e0cec021833f01de0d040da84eb0142343c08c835f0eae371444f914b282654ecae18d9123c6367a02dc00905e20374a4e81dd233a07840a5817d0b423c8437580eb02ea355402d8dd92a664934216405b85e2037402d8d0f293a002407581751aaa384c8ce817d03ba052c79086eb024e53f406395bb046e) (ReplayFast.packedGroup 6 0x4f46a980430d4a03641718137024e16845458de701fa18ac40d82af092e127c9e78d1a81fb01e403d843106ee373c1f685dd01f911de2d58de688d704dc0a4814b1bba10ce0598dac87d337746f085a711910d7e6a985a71aad0bbe09b814302960bbc09b89ad07d2377c09b835f0b6e2a121afc3e91bbe050c0a7806f1a6e03b4019813d1aaa05246d88137024e16846f580cd086a010c24f84eb01420b7c1af92bc87d3052c2e081370b622a12177cde51a6a05e44d6421d8dd634aa09bc13d043a04f40a481430296049c03c81371a42354c6a38d09006607842d08d511aae1bac0dd8d4b054a351411b80d90d4a24cc168c4352a0e166440d4137836a06cc09b81e0819f55dc354865b12d6033a152c2a527b104de02181490286052c09380790b42379c69c8de11b66347c6e58033086a1bac16893d91b4208dc09b42d1824e01e413a82a51b4208dc06c86a505dd0a96a5582c50cc2188210ec1b10372355a091c4db1a9a537c20281231a9d083e69584db1b52537c20281231b5505f621a86eb0141048e1f494c2823716846ab890d1b6504463758da881c7127c24c8e7a807f579c86b959b03c253f40ee80a701ba048c08880e302fa0b442a08cbb0ad6159c01f811b0dfe083c30d82a5044208742198e990cda2e3a219cd0503be0b5e77486a518e9087610e88bf0f89083e2ed820f15464cbc0b3944305ae473c8dc869506c71b8c2c6420f83be28f4811403f807e461410782a50c960d8c58042d1ab3612549758173054a11ac5f7411b8246435caf3959b03ba53f4053811101c605f40f08cbb0ad6159c37f82d11a0a10cc9979443023510cea7e959b1d8e186c5518c57147a3bd2168c1df0bb60a941108ee918ea1a945f78b1f18622a2cb618c1284434cbc0b3966b236d077e0ef8a8d0b2a30ca0efc71d071d05f607181110246077406e959b29fa029c0f095e721ae3624359903708e211dc32e8619049a4bac8c28cbb0ad6159c0be81df05a208841f2932f2756425c5fd81530b2a357457c8c66844319746c4903708ee10ccb3587a9236e088455d85e1162110ce0b388cd1cc243240dc8fca85a3126c8d9841f2cca00b48ee8479076a0f9446684331cc2127c86441df94fa126c8d9841f2cca00b48ee88f308f22aec1da83e50bc229320bec5670ad611c40be8a7f152229f45468a5514f62a0c36484490b220b420bec5670ad611c40be81df180e2c445fb8be12d862fea0efc1df01622c945848b13161e2c5c2ce86cb08920b46375842e83bf077c2ce86eb1d21077e5a48c19186e04042628e0282fb317c6018b2103be28c4b4b40e38222048c0ee80dd2b3653f405395e721ae446c638817d01c6409416883451806118e0588b20868b0d140588b250e2e2c8a1a2cc070e2e3012168d0d72bce566ca7e81dd01ba048c08880a702fa118c65d8c71206e1acc16e81ef049a0b4442d865b10ca12cc1a28301240a18c410e8f7509fe2d1c7f28d0488c7435c0ee812308c619446384463a1ae0774091959b29fa029c0888c711b12446c06e902508c60efc272854e88c731c40ee80dd21ae40946c49461206e1acc88d959b29fa029c0e7969f29ee216c34294f10a6e0cf40a984c508c6384454a4675980e3ec460246519b12518429b89f881c731c46c4911b01ba038ca3086511a0e34740bc8191192640946858d15077e415c42d915c8ca331c46c490250ca2139629b833d098b164c2ca8c0683bf16748128c0281c7037406281e10b4232ec0ef80e31a0e346468d8d11006610d43758237168a24cc115c1012469038e06e8cbb03be078468180c50b42073c018822b098a1bac27283bf01c609d472a8e7d046e10d449982ee89cb1bac5a284e50cea37e2272c6eb006206340808e531ce608dc21a914e81c731c406e90251b12446c82b92830a7e038c19e44c59bfe39fc0c681751cea415c714422b98e2409481b911b07820b7415a86eb1bfe063473a83bf2d3e53dc3428e5911e608aa15ad10518bd08ae27289d50e1e2c920efc139026637fa0becc71206e03740628ed702fa37dc2e18e511a2639940ba818f07760efc7108e69071609d4b4f94f710b632ec73086851cce23cc21a813503be390a0bed11b02fa36cc0dc81c31aba369c82b86751b4905f66388d892236340c062822b28c213140be8ef708de167a0bec4c502fa40dc359818d031e3f4c84c83bf20ae5a7ca7b885b218e1a1415a94f12c1a2c3a262d0df031e3bca115c1e10b4232ec262822b21c23bcc0dc81c3031a3f3c8619057216d131655d909b1dbe070c0c6909520ae424a115c0411dae13141df830121723bb485e8435026a127c40d822b20d651ac83f44c59dae40dc35982752d3a5a7ca7b885b0d0a23cca7886b70d7606e424f84c51f9a415c86046bb9df243240ba90571fa91ade0e18ef921ce420c21a813503bd0cf619e8c3684bf097c0e081c30376381222cc1c30382385a1a2c3e3243a0f9215bce2b037e3ce2091c69729fa566c0ee90d70db2447c30d80dd014e0784af3812302220ada091d0d703ba566ca7e86d9223e186caf385db01ba029c1a28123021245ec4ab89b7036a41721a2d0d72b3653f436c911f0c36579c2ed8c5708b20de41a281110d6d120e36c86db0ef511661dd8f83217d048e36c911f0c362a8c32590570dba1b6ca6a81230846))) (q (q (ReplayFast.packedGroup 6 0xf7c38a40ef963638bc58d839b23ed03b688d8011816a29ec53f81111042004454384810bf62a344d4914515162a2432e9266802303bc9988a7f135a03b454280ef151a1b24088811715061334008881d0ed61fd405a8a7b0abe295408084e10a02171c0e7918527560e6c1868a4281df2a340778a6914fe02343718a5c8023198c0768a85135a02d453d8a7f002229a4b0a93b9150500460768a85022e2a0c9d58010822f198c9dc4011816a29ec4d68a4302221e8c3fa80ef09ce03b453f855f1146227c26684cf029e055c0aa93bf14aa1b5c0808083075207d427083f307f60fd40089665101e07cc18c8326822303b454280b514f629fc4d6855f1146227c3b3878b0fb2205c08b8a870cc6044454184cd09a2133c8c28a69029e0e6c1da83b314862954279809f0baa212c080819b07e6073cb3294651a62171c0f9802523820a040558806822f205c3ec80ed150a26b405a8a7b14fe0ffc0b9856715061334268884b239229a2088c66301da4ee454240ef81da2a1405a8a7b135a03bc2b3817281df2a0c37a8a81151a29fc36484cb01de0d442c586d90dba29f45448a5d29aa172c04683c114d24eac9038605234a29546e283090a1d03be05a8a7b1506113453f8a8d0d9244b454084cb135a157c41c9141085e491c40c8817150e29541f9878d0fea198c1db9665148607cc30287cf1ec629a2076c0b514f626b42d081110a1a2a2c0778a8d01da286a088c56d02e502d608880b5222d04469518111016a2a3436d8af71521044605a8a851f0202d453f8a8d022251fc53e411195022a1454185030a861e44544871f0db22a4205ac11702222a4497c8a7f016a046c534808d1519046e36c833b14fa481c8b5865f003a1a1c36d92c71b8a0dc4304940d0935045ea3f92f922d5044697c910a81df03bc53e4107899612e420885030fc103be0778a91151a4a8c53d871f150a159c0b989ac81df29fc95a86db150a0eac36c92a3150215fc544907914f503b654680ed242e1b7453f92c914d503b6546914d0d0e1c5453f84610d0e03b4ab18a5f266e0e2c4d68a7b14864024898865b013e2a1c2fb88ac81db29a404680b58dba2972059c0b30dd61b9c6da40b39b5e1ba46f440a18166052409e8d470286052c05083350169028605081e105c6052409e806d1a7a050c0a581cf00e601e41cd80ed01de0c1c19b81f3020e0e2c6a585c10a8247cc6ab870f15e627dcb038280820f059ca0283bc81df0a5419b40ed8166052409e8d47029602d66a986eb168902ce0508149027a351c0a18d2100da34f40398079062a0c6c18e8d491a820a5417e83070a2642ec1df946b14de1a2c32e82e12a1a5864a2140a1828604f469080330292351c0a58d5300da34f40938d45046e354421a80d9016616846ab86a50dd6028418a831b063a35246a080b5246a0b4408089ac8143052c09e8d530292351c07686eb1a8a354406c8435046e050c6908033024e0db43dc80a1241e01146a140ed898e02ca05ac047008a01046a78d431a1251ac14e950c816704f40a5835f1191028609e8d451aa203640a58d53086a05246a3823702863484019806d1a7a049c03d87b50f721d4c90780470082000c6a78d09051a5174a8684a90596353476a9504810f1b64681406d80ba078202fc23f0582478c15d94290555017602e8137029e04f40a48143029616844d684a300be021c69a8d33043a01b469c4087829e05dc6de8dbb02fa3702036c4350141017e69081771a9101761778137029e04f40a481430296049c03c807b016603b42d0837700ba34846a98d471aa2355c21a86eb01de017c6848087019a127c05a8f870e9e11a43e5880d0246145a02fcd57054a104c63486210c865864a6a84a709fe0d4202ec14b029204f405980ed0b420bbc1bb8079026e053c0a1812700ba34d46f3803300be139c2778dd701de01b420984a718d101b66ee8daf0086346c77e806d093e1d3c16f8b6b0676363c8cf8de881df18f414c86ff2bc60ef47d5920707ae458a02fc14f10aa1d743b087510f9201b4152805f0c7a0a6437f8faa80db377468d8efd093e532202fc2a518d2371c24b83fc80bb03bc0a58149027a02cc07685a105de0ddc03c807b026e050c02e8d2b1b5a36cc21a84eb014233bc03684db0eba04443ea87d3041e11a4242847f0dde104c689405d81de052c0a4813d016603b42d082ef06ee04dc0a1812700ba378469c84350dd6046c27384ed1bb6017c28b880910161d5c3a988e3022e041c6e58341130e245c1608d9280bf136c6e991bb28de537c36c93e10ad645a202ec0ef01da168409b89ad0286049c275806d0ebe1d843dd881107da34cc375831900ba017c080836c87db04dc07784eb00da1d8440880ed0b420fa621a831886ef35146ce8d951b3605f46d040fd8b4a2322076c0ed02960fb41f440ed82960ddc6ee40b3829602cc6ee80b3026e052421940b381da02cc07e43ed8b6e2322059c43501b2050c6938137029e04f40a48127135a02cc5598db31b02010c07784eb04624af207ec0ed026e05240a1814b1b5e34d46c2831d066e2952076c46b026e04f40a48143029601ec07e8d2b1b5e351c07684350b6e36cc2758cef00da1d743ea87d3122611a410740fd88d604dc0a5823701662a343748de901fa0dde23b88c881fb052c0a18d350066) (ReplayFast.packedGroup 6 0x47442fe40878d3231c467e80870e4607dc14e8b910542300c36d86d929aa236c82e8c2518a2481c9e881151642033c109809d0b1e3d6467f918f1f321a847b042a18d3231c436d80ed010e1c8c612869918e200dc24b829d172207dc67e81150b32481c2e38b2127a202c4639429d8d3240c20fbc69918e21b74043872317762e441838c2520ba0f140438723182a48244d740e787be5352043c69918e21b6c34c8c710dba3174043920720c1021e34c8cfd18e2021c0fb94d511b60f7c06780e7013907de62e8c53180a309c3118837100a2e4c787894901d9039e073869919fa31c482e8c5d03ea309c5c98b230b1e1b6446d8c5327a218041098f9919fe3d62073c699240e31c2067d4d50d224534aaf945d137102963718004813b1a6463c8c3480bf255402f912b09ba3c9202fc4d90635001600282ef0a7e1b6c2f6863b0c7e017c09e90d70d6231c202fc00505de14fc31d85ed0db645342e385190a36017c638911b049a0f0a02fc00505de17b436d914d014a31c2002c00500be1b6c1f39151013a13dc2e3409d800a017c8a686db07ce357c2888695082a1b7c04e94fd0965017e002805f019e027636d959b013a4c744318c70819f017c2e285671ac9017e002805f014b1b6c1f385c70a32146c03f83e3254e119c936885b0d660c5cab680e702c20b6c05e86df00ea12ca02fc0050db60f8c953926d0b420464acd80a500be027629c85bf1d39017e89f859f07ce216c9e994fd2b36002c23384e72a9a4c7419a803f060201cc093814b198a3cfc36f84ff1e2612cca6f9295005a017c7fd8513217e370c5a28b911e56242c530809d2c9d029690b838b0bd9026e0348f12800b03b436d8005014a033c08c8d05253e0f4c04d8f5082330374a868f5a819f029436d8005061a033c24b81f707a63c441ea8b8f28ae058408c828083ef1b6c682411991861a2c135959b29fa01a490d8f130dbe4462067cd0507a6033c2308b80819f0f4c5c7955717010296002830d24da02942b385bf2b3653f436d86df09fe3a7499994df10ee14d4aa6829d019e54347898119005a119413b81f7066e4d2c1d882090b9a196c8fd8d050542167c89f809f15bd0a862ce8787221e2c4a0fbcd05166a413c2ce910e819f0c3400285bf2b3653f436f9333053a3a74aa685350ace07dc067429d98ae186c4b540cfa4463194344866110ca033c25941f7800a49b4acd8e9d2a9a13fca7e93330dbe1b6c19b934b03e60e6c638922318ca1a2414e863d0cb612cc7fd896b0b3e44fc0fb81db19ba21a492b85d3189107de65b8b030e6a3382052c005061a14dc8ad955d0db653f4acd8f1300d202941d18d8918e1029628d803f0a3201a46c489f0800b0c342e3851b054253acacb824f2b7a03b405280050a6e456c36d8bfd25262e3c62b81f70349029618686db0d662e3c62b83d301490a862e285670db6458c2e385c50db6159c93685a329a600146fe8e27054244fc0c081ab034e355c45b8e18854340b47a7833f1a0a2e4c04dc717172100162d194d30db6159c28d851924da0ae404d8c710b3e44fc83e842908da0a847a39039037e599c2028e350cb6009c232824d000a030a150c1a905410c767b3902703524322186c30d0db617042b38d02861b49b4186851b0b7e1b6c504831d0d321f8c1d1803e863b05cc681431b89ae3c52189cbff17ed0c362e28567060f1b6c68142ef8d8246bc2e342e583c2259a16fc30f078a134c426823509a60c4a165d45d28d909864ce8261075e38b2160c3431eda3dbc2748f68857706d40dc8e16855739ac0d88f6e85331e6c4d6428d869631b2143c3d5157d0a066e68b24812f025c498864480fb01ec03e91aa84e306a469e424ba93638e2118c1d3231508761858f7f04ae0e74b58420182ce3f820cac9fd032a289a0f6d6b5066d05f60a88ab082af598425640f182ae007c81b839707221acca698335123608fa00fc1ed02fa007ca6983971ebe035436d86e32635007e2e3801f0b8e07b40be94530462007436e85712ab61b6c100832d01e2087488b89670b6908760be80df27b23d7c1c841ed866a05f40f6868723ee1b741ba807d2bc60514330889483db0ce419a817d28a6092cae0839125ae578c17e81ed00ee4f841ba88f30dc655fc10e424b866a05f4118823f869e53aa118d453043b171c566420f97ae30920facccf184d01260248010833709c4017417d849618ba0abc5c7215905564fb91272bce47aca29913e80bb00fc9e9805c826f054c0c14123986e310c0768b490736306408dc10112fd045e2be8401275e4c1a07fcc37230a00d601a8c4c81db02d40088e00816b004488d80ed150e2a3405a85ff261d02d60088a8f01da2a1c53f80b514f60ffc240911b105a1b6c3fc8a81225a4c7a076c0ed14d203be53f8011151a023452e86dd223503b60768a7f00222a3c36780b50a8a29ec44f8145135a290c898939110d2219c3ed878d106a1fd454680ef149a094c1c482872bca2a2c0f982310cb60d842f394ff05ca2a241f985fb0b9619f407f85eb0e1a4662077c011240e446a076c0ed14aa004454780b514f629fc08b80ef0dba219c52e8a8d0f464d644d64117949a004454781170d0e2a2c3918a8c822f29fc36d871515021b741e084cb14aa29741848a7f00222a3c36786f10db22a246e295b88223)) (q (ReplayFast.packedGroup 6 0x4f848c2805d0cc61ad41cd85670ad62fb433c848e83bf0174b448af325d6159c331805d0d6a02740cc81df186e0a745df41dfa5d615ac5fa409d854206648c2805d0cc61ad4b44839b25d6159c2b5809d03be2fd461b84af177d077e62d809da5d6017415082db00e2461433186b50736159c2b582df099a2fbc0ef8bb901da113412b809c85bf4bac038856718610b6e02e968900e22bb2150c05d2d122b84331805d0d6a2eb40cc92eb0ace302c2b58be30c6e198c02e96890d6a0a8460c867318250a865708bad053b1e2431b82e30cde1ac20ccc19913c90a2637180d4833326b4975856b0ace46141cd805d2d12198c35a89e113ae27dc1e689c104ae4e1c4f440a982a616546b4405d80e2066402e80a9230a0e6c97585670ad615044f880ed05122d2c5988b6116aa4bdcb0a428981da4e945dc8bef18620e3c45d40a980ba0664379918507364bac2b393e10152272465c89c7079627a414486cb13ae27bc4f2830b10ba172c4a64289946e276c50c85cb08f502a6975805d0332159c2b58cb901da02a45848b3716765b0c59940a9a5d6159c331856b230a088402e819909e632e415980ed07020f947588fe702021654605405d83320a2414e82a125d6159c331856b230a08849f083b502d613cc2a080ed05b62cec5728101013e0b7c2ce8bfb08e21a248048d23015206e402e81a327c6343216fceb91a72017491f819e85b703b426681530b2a085475c88190e6e04043ed887915aa2d0442588ff07e60f043d48dc885434bac2b386630ad64614110816b09e62ccc0768be70202054c2ca8eb8853b4bac2b589e125d627242b39185076a05ac2b585410cc627a48db89ad0ad25b0c8b789ce851346141da92eb0ace05ac2b591eb168630c45f7839b04da2bb20cccc5f230a0e6c97585670ad630645fa89f7186e2d24136819915e50a0e2cd8595183509b604f8101110e03b2047d4e10812023a02fcef100be01c49d041db83b6305a127c24f29d5090e1218cd9192a464c64e42439582462456842358d6610fc2fa82432a5a12cc01685f0843b0e5c31e86410c8645fc258420180e23a620abc9d1141904b603889f0824333ac46f409d879a4332043c6f10892479458d4071813a1ca4464823508d202740438699024204b495a828904da01c407684f302a61b640ab91850cc608841dc91f905fe255c04480ad05d205feacd94fd0c35055e36c92b50d32184c2fe81571d7e0ee4100415789e61a6495a920705060bfcaca817f136501c6043809d046a0484096826d0512087403886f5139227044f686dd0db63dfc2e489cf20aa2204412407188d21a6433180710db2481c34888db2b12055a10ec087013a08d4090812d05120a743b9837104da1bd41448527043a2cbc59680ed0db60b7c59c421d8dea0a8401e86db01da056c16d821d15b20b7c57142db8dea2e2c16f8c1e854323ec07686990db60f7c01b86d90c2625ac56383c916e50a7636e812c84db0a2495a89e9256a2cec57284690d3213cc605826d230e481c36e8c2d05fe29441b88ff3230a198c11085b285134ad49d5829d051209b214ec9e513ae1b747d14289a56a4eac076910105121b7470d42898db2154437a93ab0d960a2401e8bad176e2c3426686dd0c021fcc5b942898d964eac1cf828907f21b7436d8b8311723fba096c121046a027438e80870d322d240968af323d630640b98567186e06669d583f9177d04b6090809d0e3a08d4043869923d62d240b9809f075203b42b38c19186e04044434121846a027438e80870d320e8cb448567024247ac5798c19186e027c34e8199177e4cc462641218746159cb44860504da04844e08ae115b6056425795950736249a090c3a30db25a242b386050242275c01e88b1175a2edc58681990b962ed4ab9812c82431b7409086710c6e3e8c4f24235813a1ca404388c9046a4be44f04235810e027439488c9046a4be422e4235813a03b40438729046a2322136c6dd240108d611a92f90dba1b6c2978b7e846b4ad497c8be6813b021c04e80ed046a2bbcb4489f304da2fc414e89f32d1228c460a8b4523b215ac3d892b507362eec159816718660c2c2c9854d0bb2002475b917b16ad09b64f984bb02e609b42b384f314623c742c98c3284db30fc0f0858704d908d6076809d010e27cc11a829d987e07842c384bf04db074c829423593e608d4619826d25f22fc2136c5930aa210048e191d6846b27cc2b3817325462fc20fbc03d17850276076809d1866021c34c81f7256a1c220fbc09d010e07dc61f8c0318661b6c8a68c250dba27cc0f08b910a4209b20fbd2b51865027604e85950b1e34ec62f40cfa756181204ec09d010e1a646018bbb03ee13545f8823518be1304067873726b621e45c888ff11b108d626a8bf1089a056c36e86db29aa236c5c88c250782073c08a936f046907de0ad8709187e1b6ca6a8c250dba0f042698b91061e0454396876f0ffe4dda04ec09d010e1a646018c510db21c2462f84d50ce6117437081f718bd027637a80870d32172c338809d0dba1c249d58c5f18062bbc26a864d08ba113441e8b210e4e1a548f48ea309e6027c5188d38813b300c33880870d320274903870909aa341422e81f79722460c43991e1019f10044f9409d96422e442f4808704261a649d58d6b05fe41ec67f91912166) (q (ReplayFast.packedGroup 6 0x1de02f807b00ee004434388f9088a4bc202fc01100be1a44a6a80850816120a042c05f00220224a6a86dd0d221b642b58035256a1deca82877d25ca04ec48380852d1218144d6816713ce0f7c05c808f013a16fc2ed858f13d102762e390110261023e8ce944b026102161b88fc721a601c4650405f8022022436c856b08460274331805f2b06560401380890ad64ad41f7802b006a4774047808513cd023e2e3954f01aa050405e8298810b00d44d680890ad6004495a81950b1e461433186d90b7e53f4a27817f2d2655ec1be808f040a0ca44ce82c30bb5017e04e91850cc6004404486d9084615ac01a92b50d0e47cc02f86b10dba26b4205932f0152279c1ef8085057a4a5ca8f8125114e0a64197843702ae16642a38015142902a600893ab240e02aa04ec011013a197434391f30d621b7405483df275602ae31495e318c502a600886d9013a1a1c32e86b105ea186448a409d806a004436c813b256a321a047c0350022171caf386dd13ce3f1c9e882c0811300442e285c102961a5a02fc0110cba445201ac05f006a1974008868725f2445436d92b509e647cc36c921708161b74997805d0b2e02149d592070d6218a44a08165091502161dc83df010a0bcc35e405f806a1974008868725f2445436d92b507465a24a2987cf02ce47cc36c83c108161b741ef805d00be0c4a041cc8d19022f1c0468b9880bf150490080ed056647547f785931ad200f404f899915b101768fa87dd24e500d695a810b00e2304c97c869f18ae1b242a684cd006a4ad402e96890c0a059c4c88ff726fe205c3fa805f01f219942718d6908da2fba02fc011256a059c36c8c570d92017c2e389410a0202b426f808907e6476a02fc5bf27a618540bf8ffd1dd24424801405d98ae2d0c008854d006a0c5408084f300ba33a426686f526fe205c43f86dd171d01760a980ec806b4be403880351f36004201ac0110db24ad49d592070c0a0bfc279805d0cc646141108255015600d4174817f154500d600892b527560174302866304aa02ac8c2822109e6481c17f80350d5a04040418eab1a52054c249809f1525017600892b52756481c30284f300ba0bfc36e803500e21ab4080808300be171cb338df51dc5020e00893ab240e3cf42c786db06dd017eaf3803f0b7e582c0388c571bf63bea02ec2ff25d605cc10c835b1dce566ca7e840d00bd00d60388c1280234be406780350152023c02e8103033200442ca8083168a30545188c4917e22c2c7824083806a02a40478529013a020c08781588107027401a8199011e02a400881530b2a040c294805d26f6060c32e8fdf02ce082c04181fc813b00d40cc808f015200440a985950206033c294805d042a4dec0c187370cba5adc43c93c5046609b49d58439013a25842df95e70a7a1bac86884db1df109b675f885b161908ce1bc839f1d7e216c5844215821e2cdc1cf8bac8333040c90b91ea82070e6c01a80a9011e14a402e8199076a05ac0fe80831072165407640839032495c081808315d209b459f4083902e1fd440c87db089a0ffc2ef808315a907f6266823313c22fc45998add17d6153408081fd0022085440c881724ae1fd43d1845508a506661cd8035011e056414e89e1175215340cc429d811e02a401a8159099a14a402e829d165e2ed44eb83ff2202133c9208082853b023c01a81590a92066629482b3033105665f18bad13ca15440ac81998332004201ac0a9011e017401a41df80e2315a0c1c07118ae2fbc9058c46819f13cc054d68925f2060c2e393d303be023c294805d019e566ca7e80ed2202059c14e865d054218a434586ab0c321b846828ebd23aa027c05442a180ba5a2497c81df0306171c0478529019e44040b3829d0cba53f4acd90fc853b03b4a7e959b039e0e8c2a08615053a18744ab429d98b64e945768bef0f2a2ee20c1c1df0746150497c808f0a52017428085bf053a033c294816701da44042ca81830736066464c429d83be4be4b44808f00ba2fd46268c1907fe13341d185410da625c426f814f02b21fdc9df8adb0fb6212a0efc3a30a824be4047852900ba27844f689e50da613341ff81df0a02450426f84410fee1b7c92b89f3228a27ba0efd2f913c201744f689e507fe27dc04785290b8e033c4d6959b02ce0acc2ca840d1fd906662ca88152452105a047c08f03324ad402e85c7053a4b2c6058c2d17ce599c0ef83ff02ce0acc7f6429da56a017461b808f0b8e01c4618865d01da0d442ce8bfb23ea11c436f87a6838f1a2c54f408fa56a30cc61b80ed03324ad402e81c7185a2ec4acd81df17ce19a42b5808f18a9077e57289e9181618148c38b3a838f4ad44f4819900ba30b45728f8b04ae457c3e1922710f61c744638c3117f655c4605885917cd066695a810b10b65a2427992b518164eac0b389e907ca2cec880838102023ac2085c071186103be2e28d8902163d4a02fc3a3038e579c01f814b0c3a017a04ed67d081a54c4216405d83be4bac04e866300ba1ad407782a103325a242b3856b15b62ea404f8bb102ce03b4b6180a9161a1a2cb4340ef83be4bac04e93e105420174b4483150ace15ac37c829d15ca2b74575836701dd0a76975809d27c2077c2b3866303320b6c14e8257230a0e6c617867901de457c8bc87c30b3a1e345fd91bf2bc90b6e0ef92eb013a) (ReplayFast.packedGroup 6 0x3a642a5868723020f0438a410b87421c9446480710de2042c36c8e9916f6041c64f863310ce2c6a085c7171a09041e24e8c9a8207003c88b40ff801e0d1423140fb801e0cf2075c00f1589023e00781da8113199c768408586a6047203dc6890dba216c0884077801e2b32008c575001f0044044800e8023003cb3c801080933ff479181751bcd004603d80110e121b74038807b1d31003e00780490022043c0f0808500ee3afc1dc808e80ef004403d8709002201ec03b88c8810b021400888c90092059c03d807780ee077a047c2b31f41021603d808f02062d0c390810680ef01dc00881e1021e01ec0078049240e0bfc42890210e521ab203dc01103c201ec00886db0109033e2368be480f703ec03d80cf0dc64d0a03dc07b28a6040a03dc0eb01fe01ec0248011125e33340b383651f5d03fe0088c4281f7033c0088af681d700440f040cf81f6317c067945301fe004461f807b009207840b380eb131903fe00886db060503ee067807b0092004461f8c3328a62eec26082a8819f023c5a2407b802227ac5ce807b01f5022600880490ada0e8a03dc08f139202241e084f113ae01ec36e80ff1359022602489e9011200444f5808f139204b4067810b13ae543c1d983930a82419a085c089025a033c1bc801113d6023c4e48049074615041598a3a819f033c008808f139227ac40e8737244e0f844fb921707360ecc36e89d705ee273a067c00f1382023c4e4825704a6275c4e383b325ad02264f2801113d6033c04483e10e6e21144f088050b02150c8ba9651081e278c085865913e1042e00881d70111033e02489e8811301244f48089029e023c4e493bf00920aca044c01100922ad404489f709a600444f585770a5a20749138819001e275c4e0825712da0e144e7839b07ba485c4d689c713e219dc32686bf25222782044c0cf138e022404789c928a627c2067c3db13ed0226024816b001e1a6400882af05fe07fc4f5857709ce012428180890716240c8574089801e1a6400882ff03fe3f0401b822c801f5a24007403599164d2a007d3ab021e00440f0800f0092023c59d8107167215dc01a400f8db600445cf96890dc60044464810f03c201241b8800f205a033c11c8be9076a4c5c0b5923107ce156404494230ad9003e00888c9021e07840248ff31b8a341441f800f02cd033e1b883e3019e409a007c049076a4c5c0b5800f05f5041e008808f167901f62f185e70c22547a024c10b00222324951807d0092046c0088cb506060784076905903a6278c4f289e713c2041c8e5411b802232d418181e101da416466581d316dd012600888c9011e1b6c02490770205012600888c902161b6c0f080ed00921b8c6828b6f03a641041f383e30aaa2f1429a862d0e11042e00888c901da01f42c285830b0e1b6c5fc40ff878a273a04ec2870501012607f92170022012408583030139042e00888c8813b00441724049813a012437180f8813b03fc1e09339013903fe085811b076603fc024c11b002207841e094571192042c03e92070db64b4418180488237042c07c8011022f232436d830305c903fe07680ff1a09043e008808f1579042e00880e383c2038a07cc9a501f1040e0478b4881ff0f4c0478b2c81f3283c076407d802201f423080f9060603fc27b84aa81ff004482240f980220b9446440e391921b8c31a4085860642b203ec6db00220c0c464808f03c201f455e850b20b21b741b89029010a160c6e2407d8d221b6c23080e30dba0eccb37968928b6485c36c807d197a1df497293f3005a174485540e381c600440f086db0606232434891f30816453436e80498a420122071c6dd0401033e04780ed16920f3459740ada50a038c73e84a1222102ae9b6819b073102a6055868d01da12dc05480ab0e4a0abc1bc87bf01ce300a055c6dd0153168437c8acc813b0044384408f80ee00440478c3f18be27cc07681e103a616240388c57013a300c33f80a9186600d40a9845110a6206439b887907c2460c1e082b5172241cc345826b094a1b8c612409d80ee023c0088c3f18be27cc07681e100e2315c2c481d328fe2fc40548c33006a4eac04e8aee815301dc008808f18be30fc18a89f301da16240e981e11c7202a2047c07700220c5404789f3177603b40a88c3f03a60e7c1858c151462156412d949916420f04956408f802203b40478077062a30fc4f981df0022078436d921723e64a8c1818e39076a0e2c08f8d74811f00440f080ed00ee023c61989f302a6485c8f9932f046230fa047c01101da01c44f88c3d18624eac0478aec815328c4766409d8752045a047c3a9023605aa03dc011173d01de00888c900f6023c03d80ed00ee004436d830313ca279c36e84cb062a0dc47e389cf19f233dc3ef87ff0515023e36d8cb4811300440f2902a80ef03b400881e1062a01ec0e980770b0602242d386dd010a1b6c1819028811300440f092df12cd021636d835c80ef074c00881e1062a01ec03b86dd06e2413c816407b80f6286c008871f173a33340f08315268630dc60c8e39246204040f48ec880f71c7c5ce83150a52004409180fe80ef0c5408092311d9a31ec82c403582ce0acc7d7401180221b6c01a405f8a32074201ac01101121b642b58541006a4ad402f807b00ee566c2e385012a9e00dc6cc8a1713fe289c517813b042d))))) (q (q (q (ReplayFast.packedGroup 6 0x52c3598279240a3dd213ccbe515c609e49f7809f09b636e215dcb51154a328c640859d12510ade3718ec5084100661f186e300310ab6a3f914d021d0a5607280dd20490a2ea4f926f00ce391c2e3425390b60852028c05123f508961ec801c8427182c7c241f58af2416c2de913883e3158467941cd8d66110c358419d909202f20ccce3f05760ada0b2c1651f5a38ec0dc905a82cb30ec30b4103a39a096a031c43b003b4ab48f986db0dba1b6407694d500e2007202ec25306e61e4a00ec1031845006e36d80b1003a171c01b851502ae02c436d801d0a2a066436c86dd0162084c1ed86db003a1454389806300ba006c74a85c50b8e01f407892c9021d01f61b8829d18f604c44924063842602c436d801d0a2a1b742e3934107b61b6421e806300fa0dc414e95cd0936067203ec2130dba1b6c058801d0b8e4d04078838b0f3603b2031c2ad018201d470e401d803a0a2c10986dd0db60f6c38986d929fa566c11293d1096618a486b826514be1984ae18143072e3d4c07b82950c3207c4031807c803b0a2c10983db0e260f04058801d0dba1b6436d838b28ba566c22f94fd2b360b2c999814f27a2108c16080ed0b8212cc31480e514be459c2238535269607d47f98165166a208c08a81cc859701a4259428b84261b741ed801d0db20a2ca2e82cb2b36120a145c28b0dba1b6c9e8821307b6007436e86d900e20b2c5c7914d02ae04540388c790b1e4dcc79d42cb80e2040c1454213a40e01c4a6a801d0dba1b6407691f3020507d654c8cf503ae2e345c08b91170e25145bf4103971e2c7c62781f9180102c64648251003a1b7436c86db03ea0f6c08180b119fe463435941f5a3e60942058c58301622e446288b21022a084c7ac87c7268216ea058c5830e4a14240eb818303a207d41098f592682424200ec01d0db602c429882fe8163007436e86d90db60b2c3898ae305fe198452f805d0c1210941718b15170a30840768bf9042602c47278e490932392a171ccff231a2ff202ec661110645fc02e42cb8db647cc17f424385f64b441cc401d8db6481c17f86870dba1b645c28c21162a094c00e80ed079e090a00ec6d90db630849038b150cfa094c2e581690cae1bc41818c1d13ce309436e8b850d0e00740768be50e72158c5fc88691c6e20a428a8c1b088e0b2c29f4243984a2e141ae8b39061223b412192250bf60b8ca6b8c1e86071b6c83786db02d107e6109867d03f10c0636e825a85ff01c4611404d837e013217dc26b26310bde07d800f0b263ed217acd57037a347a14ac295026100f601e8bc085d30f8c63583e685cb39345618fde848719f4ab5400f801e090a16fc00f0ce90b6e00785ae8587003c2cf41f5801e07d215ec00f0bad0ad600790d48477003c11d42b3801e0cca154c00f19210a860078a6c853b003c5a34299801e2ada147c00f1ea10a2e007916a8503003c6584271801e31da136c00f18f9099e00787ac84b7003c89f4257801e0c0212ac00f1f0509460078cfc8473003c5734233801e29e2101c00f040508c600784728077003c01d422d801e4192110c00f1415086e00790568433003c1f84217801e4eca10ac00f18e1082e0078c84840b003c8e24201801e27ea0ffc00f198107f6007921883f7003c4fc41f7801e49fa0f4c00f116507960078ce483c7003c1de41df801e2bc20edc00f1275075e0078b9283a3003c591419d801e2a820cdc00f1385066600789f4832b003c2b74183801e314a0b9c00f177905ae0078cd082d3003c6134159801e32720abc00f18b104ee0078b068263003c1df412d801e2bf2091c28f0246068c13841239aae06746b44121801e0eea08fcf7721de06f4739411b964e058a088c00f0b4652bc3e694250706044489f40c3940e07ec5084095812a030a088c6dd0f9a535438a8693018201cc1e1410f801e15ca085d4671985041e08781070216481c0fb410f86761b3c69d810f01da4f2c7b5410f9a761a1c90386d923e629d45ed803d176e2f0c32f8897240623bc5e6410b8db630948f983c1241227ca054c10b09ce168418180a90aae01c462b86cf010e0c3cb22821b07360e845a28a97021e292442d8a46821f140c08a8120810f2994046807118ae139c08d80870b1e160c2cc86d9174223245cd915b08b6119465380b6810f01c40878c5709ce021c5cd811128fe14545cb81cf07d62c6c5d08861229a488c3b688d082370e9c4e9410f8aae043c464408780e2315c04381118d1a30fa043c6870db2021c5d2410f98ae15742a58b97020e2e82043c67b0b96240436784cb23020c2c1888b45021e2e849368b970caa2c6c224808710c21bdc1288ad903c6569c5c5410f8d72189c469410b811a01c49328c56811b01c462b86cf011a042c1e3830f14ca274c1d381690ac20544423873317422b64439866119f631945cd410b802e1b3c265808d078e042c4e983a70ac24602085c08d078e4824438408d974e2b3c8bb8a3e802f1c5c682810b0996141400b8e1b0e4a232436c808d0d9e01c43788e9916f6041c8f985cb0c660f04361855d0f56460410d87f917160e6cb088ad88217023436784cb00e2042c5c78f6b021e0e9456c8a5d0b1e22a442d826682171c5c5d1810b074e28fa085c8dd0b1e293a00bc717021604445d18017147d044608583a10996043e36780711ed6) (ReplayFast.packedGroup 6 0xbcc01c409185f200e2042c6b30071015e002835d053a208c8278dc500ae132c68283e7050e1a042cd82170e2e34042278b9080f7007400d83de80f31a5423082152446196ca8c86b080d73094682871702d1018e7ce81d080bb43cc7bd857b034e5434819405b9ec23f140d88e5a80b3006c03d404d8382013202bc01b00c500f606984c28073304c0ab8039007a015c62d403d8036016401e8c3d00b632fc0ab8a21003a02d45ea805d16560c8c32a926d17c901761ee8997171d00f602d8c3d003a02d40ab801b020601741ee8b8f22ee2f64936803c80bb1b7400d8103016a055c5c79177161a039c36c8bcb03f22eda02dc01b016a017400e83c102ae040c292873710d62ee42a586cf074e016a02ec0591845016e9c6888e8027056c00983a10616189c31283872452562a02cc1570db6112a02bd39d02ad00be02b802f1cf206ac87a4057a05e38cc0e1903480a703d4a7a8358808f02dc16d402f835e5ab2015c7b7047a0cda008c59902d50036a1282e5070644d41cd9425001a064c6cb809101e600bc0b1810b0a2202fc2e280cf0471003689a800d012203cca6981630b8e259c1cd823b01e202c4384400da26a011ca1280531326015c0c38fa90736509489a8187045e011c00685c7002100360698187073650940a394bd00560ac47d384ef09320dac7d295b708fe11a424294cf0fd61fa43e5923d29ba0034051827504fa37b46ad824501be0afc17e4057932652bc6ac81231ad2358c0958a8501ae171c0ec8147297a1ddc074875705623584a454053a26a52bca12817b024603b2023d135073652bca128171008e0244079816300a634fca6985c71aa616a454281af1a96144405f823880ab144405f4053a95e50940b8818729a63d2c2e3804701fa3d22023cd57030e3d3a012c3830205008e56983d515e5000e01280010006008c1ab892c804700940008357004a0b3c0018001008e45b401184fd2225008e000935d004a0b3c169800300b64fd40119329023a01e403992b7017a250413486d9049d008e01280030052008c05e8075008b1b7c1114025800600949e780450002000c01292d11f72210402290170002011c84684f92122423c2dc8045202e000c01294a51b2605bc0a780af012a0f440228cf100aa233c0ed890f00d62474341845100b900960298025008a405c02b908900064fd46c9820f1f7205bc1e84025808a405c02b908900064fd46c98047211a00041bc826b004a0b64347908b00b23ee407a941d211e50642e390910b7207ca02cc16f02b900961bc804500ae42240018c6925720b2431d8fb9072a00940ae4057808a000c9fa8d9300a6405c02b804500020f5c9ae81971db9015e022805300064fd46c9800100ae26247dc4057808a072c80b405381020002012c16f03aa364a001c045000603247dc805703ca014a001c00100060b3c012400380020d5c0014053920a24740ad80ec8007015c0238059222607940648ff100061b6c07c4003808e00049ae8f190006014c02a93d1209a05b40d0815d03d222ac082837b06fe237202cc00100b2512c8cf8125268200a45b4808480b3129c000841b09f201640148b6929da0904042c6b30bb5016600084f90db6015c99485c701f2251c4914057819202141358057059e0e6202bc085008a000406493b526ba3b747dc80b9026e0e6c0f280ab202e05b4000935d008a3b74903805300b2015c48e81db01da250c295871b0ef102aea4e8000810b00040558025010207d2012c353010a02ec0128023044e1b7c092408586a601d4039821f005202120fad4b30192011480b8d93008a3ee40e5c16f111102ae06481cb004f037405d8027004602aa0e5c0c9026e072c0008889094e12a470f81d5852648fa0e5c0c906f200040238ff122260754826815d02da072c78c95c122f5075606e888d073105760298055034205743b181d4839705bc91f8dda826f03240f2891d0396228c09b8888839703240008043008a011c05781cf01ba294c45183c103961dc441a801b128608742f793b512561b7c9e840c983ca032400041e5800207d48a681e5284a1184a5786db008e0a3c78c8f4122a2444c6ed80dd04a20604826428f800213f40fa4251935a2aac44e424f935a22741e98884841f262400041f580021f440008357008a423c2308045000252bc76e94250a7e364c95094c7202e171c84885b9030227aa0f2c00103ca0d543e841f388da252a0f2c001008a45343718407235e001436082cf2122405c84785b91245065e0c0888882b337cc38b88b515dd033e28e81f4819303d49e440b39c120852050c27102b1019e06486e30142146403380b30db60852064c00b0dba4564a7382b48167093c35940a1829601dc128953d0d661b74acb407d9efa440c87c8dc1022a033a00fcc650cb6198432392232cb6116c34480a10b8e171405b8305019251c4a6980d52a06053497082a1003e108436c86e10be601f4359833727b207cc15c808f05860a3c0f287350275007e01695f3083208247428219003e568403e40a1829e073ca2e954d29fa566c8ef941f0542052c05085c10a82065c3b5886d016600b4af98209240e08646e0833112161b3415e40b388421b842f980b3041d04b62cd8c250e2e04b20b9cc8902e509e632d904b0672197c32d959b081a412c9e9803f027a)) (q (ReplayFast.packedGroup 6 0x26e8ac87e721ad02461d8807101e1022624b80fe810f02c410a82448107091c8e04073a78a0742029c5e514cd00be37184fa8043168c07640198042078401780e700a6008400c86490206023408495f302ce048412a959b007e04f4039926d10ed01ce33580ed0106456c03940838106021c0df8e9f031e3522043cdf9031e3452041d1071b7e43fc7818e7714e63dea00cc1030042023401783c1039e014caf9816701da150400c90d70a22048412a94fd2b3604f46af809b083a3dd412a8baf167205f4604401980a600840b3801922a25434081808d2bce048412a803f027a13fc7ba80870dba004c24d8082810f00640818021011a0954090805302ce00fc09e8f7509fe57cc2b2959b080a53f48a8950d005e14d408495e7198603b404381c7042a07bc13a82070575021e7ba84ff17f2100c299864f037e005200cc053004200bcaf9959b00ba0062039cf1308390066af9801880bb1b6c36c8420807b084c22c8e93037a3e5a01dc31f018e3df40de8e78805f014c01081090206579caf98167024209540f0959b007e1684046801d00e6049c09e802f08c249b443b8405092e03b47a0803b119a0adc07c403ba1ea43c48778f731b6e43b4275825d007900be08180530042048412a81e1007e04f400e959b2be6059c076950d063e03e4371802f0aca047c43b8bd3080a2a6c6e0846d21f100be0908103004207840468255007e04f4029959b2be60074076950d063e03e4370841f1eea1b8c0b3805d181249b4100402180420484029810304aa03b4017885713125094079904880430484029810301da095401088f1284a109a010c071010e048408180530122258412a8cc301da02245e78427035200ec010863d0c820b34139403b8a22095480d8d7101a22d741468e572016362c114803b29420dc41ee92e080770f941f182af06760bac3c281e68043014c08182550242059c04880ed0112109c2888961179e06a480d8d7101a23b0c09480870f8214d42a08cc3124a00841f283e305aa0abc19d86450146083435782ec80430f0401086470146004c10683dd1cae00ea044c05302060484048834d124a0d54009408780a6059c081812101221f0429a82552be6022407a8263010e01c405880210f3d021e02995f304c6059c08181210f8214d466181e9010e1a8a044c05302ce040c09080910f8214d412a80ed084e022405881631dd61b741f240898242014c081825502ce024407684270a220a8c31c8961179e06a43e085351986032c04480e788760f92065c2491ba9024608182550242014c076917b01e6046a043c6390546187ca414057809a06bc0e18e0680a7014c04882a9020603b4090808705ca45ec02b9425113102460298103012204841c1409180a645ec15480ed0122048472640918242021e02982a9206a014c08180ed010e0e0ca1284b4810f014c63d85c7010d014e15480ed01ce014c090809121ae04f40548e23036a3832054c1b9037e3cc2048c2a90242014caf380ed015201040dc81bf1f923ef47988237019645ec757803302663f6424f85ab0d4a206c21a80911fb502a6154812100a6039c05481032bce03b472f8e531c4608dc0da8e0d22f637e4019813302ea3b643278e731a2a07d42d580e12bae0c947388e75046a1bac72282d080a70aa402980e702060aa407681211cf206c47be8107827a00fa073c0e70552040c0909135284a421a073c07101520374af382a901da0484a4e85cf00261b743718287153502a6081808d0c190246081808d829600fa043c10301da074c464407981aa030202bc10301da393478b917b284a0e0a029c1211fbd005e4e382e70335001e058810b04f2001c0488052802701e400d828b00e201e46e2904f053a0de470d830b00263fcc36d835d002e02a4802801d00ae0f04083808680f33714827829d00ee341438b8079042205cc0468ff3000a0d7203cc29d1a0a1c5c5c8821700ee3714038904f051e14ac7f9800500ae0d7413581db0b360b0c0738b35025601e40ac428f853a341410b83ad04b50a2e8588e1a8423413c14e8e1b002642c2073c309053a1b4437883d326ca21d443987af10024784b188ff3000a015c1ae80c9099604544509351069213d46248c510422103c07385f880730d1c01c4287855a00e213cc28b007101460288038803f007c01c427584f200e2134c295007107360e68038849f0b2c01c424d85d200e202cc0590071041e083803882ff1a640bf4235846a00e2077c0ef00710086010803881e303c401c4245885600e2120c317007108f615980388477319401c4239853200e20e3c1c7007108be126803883df07bc01c42279c3a00e210fc2a70071085642d8038841f124401c4203a23e00e20fcc4b3007107d6812803883e740dc01c41e9ad3a00e20f2c2dd0071076e8a4803883b3362401c41d5a3fe00e20e5ca4b007101fe03f80388343080c01c41979d0a00e20c9c45b0071061e421803882e3119c01c416f985600e20b5d2730071058e945803882bb20ac01c4007800e00e20add1fb0071055ea3f8038826f488c01c412ba3e200e2092d51d007104769f08038821749bc01c4105a51e00e207ed2a50071039e307803881af1a9c01c40c98d1600e205ec689007102e63438038816b1a1401c40b18cc200e2055c65f0071028e32d8038812b) (q (ReplayFast.packedGroup 6 0x1aa021c00d226a5094a7e959b003a1b6403982a5040605fc551400f80c6003406e850680130034004808100c600ac2e0802f00ad0026004800f0057018c07686dd004e00ac16f82f70b3a0294614402b80e204dc0ab810e804f01c407685990b36163c16f8137186d003e02c800d00c600242df831500560ceca7e85a101da509406e913523be0a9436e81dd066e049c0388085001e16642cd858f05be453461b400f80e2003c74b8f351e6e3cb47978033086a036411b86eb1dfd003e021800f12a2348c7558ead1d663ad40188026801f320c3af87bb001e3f048d18fd0801f320c3ac87530ec220443ae87d50ebe1eec9ee800f1f7e0fa47dd400f801e468c7e7400f886a0364264831908d24fc47e6400981da003c36e8079001a03740ee814b0a3e1b74a128009011613fc0378acb0919022e07682db0506154c61b400f81da066400780ed00e601e63718a1f0d36030a039c01b2399003e03180ed00de51640f8800f0db64a3430382310b3207fa007c0ed04ce003c12c85c080df14e40fd405981da006402c80070262095c032c0a91c45016600c93b5001a037405d809300de0e5a015c02b04420062015c00d01da01548ef86e306b244d400e8335066e00ac0f593b505a6078c01080f7052201942c64027846e1bac2ad4025804e4ed4135809c8043453408c400d80c6171c076800d0f9a1e6c1aa84fa801b018c01294af0042003402c86e30036029403883e702e2496c039815d021d01ce0768025295e016403180a500e50166006801b004a52bc006805900f2051c01095030a464f640594079ab8631ea02cc5c700c5003603185c7004a52bc0768079020600340f180190042509402c83e500e208e202cc0370172016410f80b10c1101e601294af00421b6c37183e2804b0094a1286db04b6018c07680a500e21b6c178894100eb043c0ab82f6804b50940768025003201d4010812300f20b94006808b165202fc13e89c08117368c16280df043901d60128019284a03b403c945b0eaa04441c1813f13920e5c31e8641059a09948bf8257003601d450f8207125101e600c806f800e04c2012c02500dd01ce075885e80df17140314025a84a018c2e3806f004a0c140a080d503390096a12806f00c6159428a80ed0246009400d95c304b60b0c4a0809f025a04ea012c0630b8e00940f18071229a085403c406f80c614542e380ed00de0084039801b006e009436e808783c608541ef407384ce250412d406f80c614542e380ed09f6334c13389410601018e03194af00e602bc0fe8ab5284a065403789eb03c2033a039c1fd032a07f40f080ed156a0592031c1fd01da07840ca8ab510bd015e9e892a1027a435c02b8355073201c40f94057827a077404090d727a21b7495095690206015c36e909c80af038402b807104d2076429f858c80af3aec03881e50701013602b804d1c1e06b47a3405584be0982029c0530349001e0398091000e0dc4009805504ca03b404b808b010e0374031408b84ca001c02a809100260dc4039809701da020404581bb035e3e7c203920704a5022e132800700aa0244009837100e6025c0409425011603b477790271b4e068c0c08fcb235e16b41fb409781da025c04e80c72bd23982063c1c3035e38c204ec6c10731025e13b81c30382382a045c0ed22f6021c084913504bd021e18e81af1e8501ce003801b07ce01c410a405f803a027202ac08b0122017c076800700260dc402a803f028604f477c8f6f010e39ac0de8073219242f40c8818d21d236cc3c7829b0036398a043d4fd284a0a9404390968117024402f80ed000e004c1b88055007e050c09e808b1ede01cc7359425212e086c043d45d003a094a039c1b1037a3f5410d90c880c701c404340558122001c1b8801300be03b481680550356069c7358f6f284a45ec7ee40558122017c003801306e201cc816806301da432402a82ef2a9101ce816807301d9018e1b8801301da40b40fb8abd03a60eb485e80632192086c039cde31faa45ec0b68ef880c72e241e783d31632481c682405f8036096a003c05f00c61b7407682f701221b7400383d700c6017c04b838b25a2053c12d80cb01da031c07d82df042e0eb40e8807310e607248f0818b08f9031e36e800707ae018c04b838b25a2031c07640cb81da09b417b80c785be03fc73c40978dba096c02f8063000e0f5c36e80ed0122025c1b180c181f60b7c0a980ff1c59022604482de812f03b4a1293cf097a0bdc4a0405f8dba096c031800707ae1b74076809105be03fc02f93cf010700fc09e8143011e020c1368a391bf2380c6f7821b036a37c2041c2170b3a031a02fc0e300e2018c00383d70dba03b404882650196171c0478083072e017c05b80d50182067c1058101042d017e120805f0a360682041c09101da038c065824b0b8e159400383d700c61b7416f80ff00e202c4132838b25a2057ca5c80970106039c0f48e3d12c2170c06b859d1e0e1ba462f40e785124ffa065c5c501c5018e132806300e20752031c0e304ca01c40e58125021e03ba02ac38b284a0152003c063055e0c0413283990dba03b4048800705be090c07f878716921b8c54d9493011e031e0808e0280c71b74063825300c5001e36e825300ee01c413283990122001c0ea87a8818f1b7459286dd04a502461d880910116) (ReplayFast.packedGroup 6 0xac999959b0a6a0cdc37280b5023a0a440f1820920960584137802d2436107402f80ac8057007c038800901da004405292a1003a5434acd856510ee55342df86e1084602b454d82f5002a027c202840d08ca051405180510045008601080348053374448d8084804b00f412d82c30abe023a00fc07101de14da008c0a50002007400885c701aa4ada008c071003e03b400280090b8e007c3cd801d26221454a69801101aa096c9ff8961004308b41c5821507c9007e00094c70b8d007603880210b8e09a40ee914d0012029401085c72542553409b945d032649b4a6f9425003a03b40a48025003e04c412b823d002e01ac682859b00f9007e004825b026e4534004942501da00842e380a5003e0074aa681490476028c9508025066a0e2c0f6819324da537c10c81870586005c142809f07a604b47ab40258032078c19a4021814a064c010947102961712010c137229a029406a92e1032608ec051950300420b1423080bd106209fcabf85bf01da51cca38814d0aca22dca698009002e096c0c4804f0302007a010c0850be6065a00ec0b10475006e0f0800d82ce003200bcd0517221c5c0eb400f803600240b38000801302e408b801d0db61b7400d86d9001e171ca8180d5047e01ec00094d31986119400c8223127e0cd40c981e3256e0022007c01b000257ccaa686dd00f602e436c8cc329fa566c00c822300ba4d2c0c981e30232002604a8c38800b01340294003a17a42d40e08f64800301c4004800d29fa566c0768003000206d40dc80170042435c0ec800f0a760012010c13d028606646f78179006d005e00480ed000600040da81b9001a005c86b813d028601546f7802b02e223040368175006d005e006959b29fa003c0ec80ed000614fc002400f8db2080a004c00d29fa566c004801d0db20a94101400981da000c0318009014a0012004c00d0006000401080ed143e0a0c865400584b6054c07d4001800a00240068001027a435ca5780ed2b3653f404080a7006e4a0c16b801b03ea003c9da8088801f0204a7e813d21ae4f4499483e7005209ac0228038800b040c0068001295e0024acd813d29fa029c23a8005000603b40a890970dd62eea004c00d00020204004800d000204f4a57800301da003c0db91951d75003e0048001295e003409e91952505002608180010012003409e90d7214a00741cc826b04ca271c0f982e7002e1c644e24009803a0034000813d21ae52bc002800302aa040c01280ed036e00747018e5b1cd600cc09a86eb1d1a10d435281e51356094419d8caa80030024000801d04b50026076800300020154a128009001a05d489a83208013355c0d98dca8003000c00680010012509406e81dd00da05ec01b40098002000c00680ed006e05dc0bd80088003000401b4009821a4de4020400180120034a7e959b0002001400180630b4203b4018810d01c24de4053919d19920104155803302f21bac0cc878f001e3df470c8f8f091210d4066803f00b608dc1158042801f1e3c07085a1036239e4244800f1cb600fe16382972bc5003e375800e8063002400694fd000a000c03185a101da00c40ba80410286435c01f805b1d0e0c5402182ab065a0cac1a793e48087000409c86eb046e0db400787bb0ca63e3a020ce0303623a9a004c00d29fa0004002800300c61684076942501ba44d48ef82a503ba33240368031006e425c0ba8ee91d4e034411b8c750dd610d4004403780e6096a007c237027206c4746843501b20026a83811519550016004800f000a44da007c00d29fa566c0074009801a53f4acd8009001f1b6c36c807300ae003c0348037044d003e001800d01da003c7ca8049036244d47484009801a566c001806301da0014004400fa9fa566c07680a7284a04f4744400984b6054c0a880fb02e651640218007058644a49e992ee800b000c006806301da16fc12d807102a603bc29d80fa80070034031959b29fa001400480031ffa16fc0c28fff1fee35a42378071058603bc107400380060024047400380ca14040048005001a566c03180ed00820184001800f1d72136426d8fff1fda096c0388043172a043c0a491df02ae02ac11780c0801f0184020806500061414280800d000a003ca7e94af282a016479d80e9115e0cec9998b9480cb001409a812f1d7252bc79d4061800a0034acd8063018a07740a18eb909b2136c7ff8fed00863fdc08780d3090e35a2020c005086a3fda001c50100120014006959b00c61684076800300b23ae426c84db00823ffc7f687eb00e2010c4068ff701f6043c854815709ce015c980837c80b3001400680ed028652bc89a90d703ba016c02a823700b1000e0068005001e000cacd80630b4203b439f80612a0e1eec3f780411d72050ca5791352936077479d8055062a04541b480599faa0d3cade40418b42136426d8fff1fda01c40218ff7099211a4087400f806600c475c93791ad1000e02080031c59002600e801b000a1b6400694fd2b3601c436e80b9049e4ccc5ca8281010e3f7a002c00d0012003c002801d00361b6c9e8807107be03b410a808704660192008c0a104e20042013c07103ea0bda002c009001e018c076802700d6001417b825900e2001417b85c1020a043a021d4591f21003e0048063001e010c03880ed00b2001403a40598012010c0768d050b36)))) (q (q (ReplayFast.packedGroup 4 0x3d454e941d12c205ac17b401f8b8a006c00a838b0b82023403383350dc6036a00ac0710022510c00a85c529fa566c00f85c1029601a4033941f03ca1ef200fc02b0b81005600a85c70056004400a80ed000a008491f801b044a03ec2e394d30a02150403886e10dc6011c05b8e2720fa060c0b4801f03be1e446bd809f05be055c1614015803608940388011004200b465d959b29fa089400891dd0046568437080c9026207e48ac807f0dc60d640a1842104fe07b40b580a30b1a0b7c0ad809908fe00540474023aa1653f40089443044a03b4a2e86290f7a07d40f980272bce02241c88d1f1d06396c194802304f63902016c1cf029e03b4089813d0102077486b816f04d203ec0138089011e4dec99f81c48043001c004800700370084000400980ee01c4004801a805700bca63401f834e06046ab4019803e026c00c92d7262e18a2010c01102cd007e072919d22ce0cd400c80ed01ca52748ce8511053e001c00995a10c51007605580bd08ae546407e401180e20024008801d00025434076801f0032579c003825b05be04c412b81070076020c04483d7002642dc24f90bc803f004403880090002007caa6801d0aca096c01082df0586023c015934b002201c4004800129fa007c00e950d2a9a03b4052825b00420b7c2b282c3011e) (ReplayFast.packedGroup 3 0x2a009d54d0001002600d8008801b01c4007400580ee000403880150b8a171c00894d301da00341779443000e00740028017284a000c078802929d6086410480a3023a561c03a804a8007005409883710026095c001401d8b8a00440008071002a4cbc00e851103b20934087401d8022003403880f1002a001c00082ef01da095c213401581c6000400d80150716007400f954d1915007e038801b044a00541eb801d28ba008431481f529fa0e2c008944301da579c0848257040e032c0138929042d007600f801b002a0f5c1c58071002200842e380f129a6095c01192d1003a043a011c0710022006c11280ed084e)) (q (ReplayFast.packedGroup 2 0x6c19a838d00e200a419b800301ca180c86b814b002201c40648009000e00543d4820901460474ac3864505c22b2c102401b8006000409882570031005e0088204800753f4076807103c2003c042800b0026005400086c1001200443d480070006542c19b8209039a1774064941928ba043c012400b802a) (q (ReplayFast.packedGroup 1 0x553419a4007800607840038071002a05c40ae808d002d001e004800100060054038800f07ce0e2c04d8019012a095a001c1e100120004009800b000e) (ReplayFast.packedGroup 0 0x1b8001001a0012000c0090002000c1c5800b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30594 : (runProg 6 (evenMask 217) (s30594,get4 s30594 0) p30594).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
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
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6437 := (m.poolC false [18, 46] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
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
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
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
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h32 h64 h78 h79 h96 h104 h106 h111 h123 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s30594 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3719,Z7393,(R u1 Z8 1)⟩,⟨Z895,(R Z4847 u78 78),Z895,Z895⟩,⟨Z1735,(R (R Z5604 u32 32) u96 96),Z1735,Z1735⟩,⟨Z2671,Z6897,Z2671,Z2671⟩⟩,⟨⟨(R u1 Z176 1),(R Z3986 u78 78),Z7580,(R u1 Z176 1)⟩,⟨Z1097,(R (R (R Z4982 u32 32) u79 79) u96 96),Z1097,Z1097⟩,⟨Z1957,(R Z5708 u106 106),Z1957,Z1957⟩,⟨(R u53 Z2821 53),Z7005,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z459,(R Z4359 u124 124),(R Z7751 u111 111),Z459⟩,⟨Z1231,Z5189,Z1231,Z1231⟩,⟨Z2242,(R Z6589 u111 111),Z2242,Z2242⟩,⟨(R (R (R Z3205 u122 122) u125 125) u128 128),Z7132,(R (R (R Z3205 u122 122) u125 125) u128 128),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩,⟨⟨Z663,(R Z4612 u124 124),Z663,Z663⟩,⟨Z1469,(R (R Z5432 u32 32) u96 96),Z1469,Z1469⟩,⟨Z2407,Z6795,Z2407,Z2407⟩,⟨Z3491,(R Z7259 u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3757,(R Z7431 u111 111),(R u65 Z27 65)⟩,⟨Z966,(R Z4872 u78 78),Z966,Z966⟩,⟨Z1815,(R (R Z5620 u32 32) u96 96),Z1815,Z1815⟩,⟨(R u53 Z2722 53),Z6921,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z249,(R (R (R Z4070 u32 32) u79 79) u96 96),Z7647,Z249⟩,⟨Z1122,(R Z5010 u79 79),Z1122,Z1122⟩,⟨Z1995,(R Z5759 u106 106),Z1995,Z1995⟩,⟨(R u64 Z2877 64),Z7044,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨Z543,(R (R Z4442 u32 32) u96 96),(R Z7800 u111 111),Z543⟩,⟨Z1310,(R (R (R Z5244 u32 32) u96 96) u124 124),Z1310,Z1310⟩,⟨(R (R Z2291 u106 106) u124 124),Z6731,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u64 Z3272 64),Z7163,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z708,Z4720,Z708,Z708⟩,⟨Z1507,(R Z5485 u124 124),Z1507,Z1507⟩,⟨Z2454,(R Z6826 u111 111),Z2454,Z2454⟩,⟨Z3563,Z7297,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3809,(R Z7458 u111 111),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1004 68),(R Z4903 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1859 68),(R (R Z5636 u32 32) u96 96),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2745 117),(R Z6956 u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z332 u79 79),Z4154,Z7697,(R Z332 u79 79)⟩,⟨Z1160,(R Z5034 u79 79),Z1160,Z1160⟩,⟨Z2044,Z5794,Z2044,Z2044⟩,⟨(R u57 Z2928 57),Z7071,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4466 u32 32) u96 96),(R Z7846 u111 111),(R u68 Z581 68)⟩,⟨Z1349,(R (R Z5347 u32 32) u96 96),Z1349,Z1349⟩,⟨Z2348,Z6750,Z2348,Z2348⟩,⟨Z3353,Z7190,Z3353,Z3353⟩⟩,⟨⟨Z724,(R (R (R Z4755 u32 32) u78 78) u96 96),Z724,Z724⟩,⟨Z1553,Z5528,Z1553,Z1553⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),(R Z6845 u111 111),(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩,⟨Z3593,Z7338,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3873,Z7490,(R u4 Z158 4)⟩,⟨(R u117 Z1053 117),(R Z4957 u79 79),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1911 117),(R (R Z5652 u32 32) u96 96),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2783 117),Z6983,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4250,(R (R Z7720 u104 104) u111 111),(R u68 Z371 68)⟩,⟨Z1181,(R (R (R Z5117 u32 32) u96 96) u106 106),Z1181,Z1181⟩,⟨Z2159,(R Z5860 u124 124),Z2159,Z2159⟩,⟨(R u123 (R u121 Z3040 121) 123),Z7108,(R u123 (R u121 Z3040 121) 123),(R u123 (R u121 Z3040 121) 123)⟩⟩,⟨⟨Z645,Z4526,Z645,Z645⟩,⟨Z1404,Z5393,Z1404,Z1404⟩,⟨Z2367,Z6772,Z2367,Z2367⟩,⟨Z3430,(R Z7235 u111 111),Z3430,Z3430⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z4826 u32 32) u78 78) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R Z1601 u96 96),(R (R Z5587 u32 32) u96 96),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R (R Z2607 u113 113) u122 122),(R (R Z6871 u104 104) u111 111),(R (R Z2607 u113 113) u122 122),(R (R Z2607 u113 113) u122 122)⟩,⟨Z3683,Z7360,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3725,Z7400,(R u1 Z12 1)⟩,⟨Z913,(R Z4851 u78 78),Z913,Z913⟩,⟨(R Z1762 u106 106),(R (R (R Z5608 u32 32) u96 96) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2680,Z6905,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z202 65),(R (R (R Z3999 u32 32) u78 78) u96 96),(R Z7602 u111 111),(R u65 Z202 65)⟩,⟨Z1102,(R (R (R Z4986 u32 32) u79 79) u96 96),Z1102,Z1102⟩,⟨Z1970,(R Z5716 u106 106),Z1970,Z1970⟩,⟨(R u117 Z2835 117),(R Z7013 u111 111),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4422 u32 32) u96 96),(R Z7760 u111 111),(R Z487 u78 78)⟩,⟨(R u57 Z1239 57),(R (R Z5195 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2248,Z6714,Z2248,Z2248⟩,⟨(R (R Z3209 u122 122) u125 125),(R Z7139 u104 104),(R (R Z3209 u122 122) u125 125),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨Z667,Z4633,Z667,Z667⟩,⟨Z1473,(R (R Z5436 u32 32) u96 96),Z1473,Z1473⟩,⟨Z2411,(R Z6803 u111 111),Z2411,Z2411⟩,⟨Z3527,Z7265,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3778,Z7439,(R u65 Z31 65)⟩,⟨(R u4 Z973 4),(R Z4881 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1822 4),(R (R Z5624 u32 32) u96 96),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2726 53),Z6927,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z277,(R Z4086 u79 79),Z7665,Z277⟩,⟨Z1126,(R (R Z5017 u79 79) u106 106),Z1126,Z1126⟩,⟨Z2022,(R Z5770 u106 106),Z2022,Z2022⟩,⟨Z2898,Z7053,Z2898,Z2898⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4450 u32 32) u96 96),(R Z7809 u111 111),(R u4 Z548 4)⟩,⟨Z1325,Z5261,Z1325,Z1325⟩,⟨Z2295,Z6736,Z2295,Z2295⟩,⟨(R u64 Z3281 64),Z7168,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨Z712,Z4732,Z712,Z712⟩,⟨Z1517,(R (R Z5509 u32 32) u96 96),Z1517,Z1517⟩,⟨Z2461,Z6831,Z2461,Z2461⟩,⟨Z3570,(R Z7301 u104 104),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3835,(R Z7465 u111 111),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1012 68),(R Z4922 u79 79),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1874 53),(R (R (R Z5640 u32 32) u96 96) u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2754 53),Z6964,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4178 u124 124),(R Z7702 u111 111),(R u4 Z339 4)⟩,⟨Z1165,(R Z5043 u79 79),Z1165,Z1165⟩,⟨Z2056,Z5803,Z2056,Z2056⟩,⟨(R u57 Z2949 57),Z7077,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4478,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1367 u59 59),(R (R Z5351 u32 32) u96 96),(R Z1367 u59 59),(R Z1367 u59 59)⟩,⟨Z2353,Z6754,Z2353,Z2353⟩,⟨Z3373,(R Z7196 u104 104),Z3373,Z3373⟩⟩,⟨⟨Z729,(R (R (R Z4786 u32 32) u78 78) u96 96),Z729,Z729⟩,⟨Z1567,Z5534,Z1567,Z1567⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6852,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3613,Z7343,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3877,Z7508,(R u68 Z163 68)⟩,⟨(R u117 Z1062 117),(R (R (R Z4966 u32 32) u79 79) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1924,(R Z5664 u106 106),Z1924,Z1924⟩,⟨(R u117 Z2787 117),Z6988,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z387,Z4278,(R Z7727 u111 111),Z387⟩,⟨(R Z1203 u32 32),(R (R Z5121 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2194,(R Z6157 u111 111),Z2194,Z2194⟩,⟨(R u64 Z3070 64),(R Z7115 u111 111),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4562 u106 106),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1418,(R Z5405 u124 124),Z1418,Z1418⟩,⟨Z2382,(R Z6776 u111 111),Z2382,Z2382⟩,⟨Z3456,Z7241,Z3456,Z3456⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4830 u32 32) u78 78) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1659,(R (R Z5591 u32 32) u96 96),Z1659,Z1659⟩,⟨Z2613,Z6876,Z2613,Z2613⟩,⟨Z3690,Z7372,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3732,Z7412,(R u1 Z18 1)⟩,⟨Z917,(R Z4858 u78 78),Z917,Z917⟩,⟨Z1782,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1782,Z1782⟩,⟨Z2704,Z6910,Z2704,Z2704⟩⟩,⟨⟨(R u65 Z212 65),(R Z4014 u78 78),(R Z7624 u111 111),(R u65 Z212 65)⟩,⟨Z1107,(R (R (R Z4990 u32 32) u79 79) u96 96),Z1107,Z1107⟩,⟨(R Z1974 u104 104),Z5724,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u117 Z2846 117),(R Z7028 u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4428 u32 32) u96 96),(R Z7776 u104 104),(R (R Z492 u78 78) u106 106)⟩,⟨(R u57 Z1253 57),(R (R Z5236 u32 32) u96 96),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2264,Z6719,Z2264,Z2264⟩,⟨(R Z3237 u59 59),Z7148,(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩,⟨⟨Z671,Z4650,Z671,Z671⟩,⟨(R (R Z1495 u89 89) u125 125),(R (R (R Z5440 u32 32) u96 96) u124 124),(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨Z2415,Z6814,Z2415,Z2415⟩,⟨Z3536,(R Z7281 u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3786,(R Z7447 u104 104),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z982 4),(R (R Z4891 u78 78) u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1831 4),(R (R Z5628 u32 32) u96 96),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2731 53),Z6935,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z301,(R Z4108 u79 79),Z7683,Z301⟩,⟨Z1134,(R Z5021 u79 79),Z1134,Z1134⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z5781 u106 106),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R (R Z2909 u104 104) u128 128),Z7059,(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4458 u32 32) u96 96) u124 124),(R Z7821 u104 104),(R u4 Z557 4)⟩,⟨(R Z1335 u89 89),Z5336,(R Z1335 u89 89),(R Z1335 u89 89)⟩,⟨Z2320,Z6740,Z2320,Z2320⟩,⟨Z3323,Z7178,Z3323,Z3323⟩⟩,⟨⟨Z716,(R (R Z4740 u78 78) u79 79),Z716,Z716⟩,⟨Z1531,(R (R Z5513 u32 32) u96 96),Z1531,Z1531⟩,⟨(R u64 Z2466 64),Z6835,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3577,Z7305,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3854,(R Z7475 u104 104),(R u4 Z143 4)⟩,⟨Z1023,(R Z4933 u79 79),Z1023,Z1023⟩,⟨(R u53 Z1885 53),(R (R (R Z5644 u32 32) u96 96) u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2759 53),Z6971,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4206,(R Z7709 u111 111),(R u4 Z346 4)⟩,⟨Z1173,(R Z5056 u79 79),Z1173,Z1173⟩,⟨(R u57 Z2093 57),Z5816,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2953 57),Z7083,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z602,Z4498,Z602,Z602⟩,⟨(R u123 Z1376 123),(R Z5373 u106 106),(R u123 Z1376 123),(R u123 Z1376 123)⟩,⟨Z2357,(R Z6758 u104 104),Z2357,Z2357⟩,⟨Z3386,Z7200,Z3386,Z3386⟩⟩,⟨⟨Z760,(R Z4802 u78 78),Z760,Z760⟩,⟨Z1571,(R Z5542 u106 106),Z1571,Z1571⟩,⟨Z2576,Z6859,Z2576,Z2576⟩,⟨Z3637,Z7348,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3881,Z7522,(R u68 Z167 68)⟩,⟨(R u117 Z1069 117),(R Z4971 u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1940,Z5676,Z1940,Z1940⟩,⟨(R u53 Z2807 53),Z6994,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z415 65),Z4298,Z7736,(R u65 Z415 65)⟩,⟨Z1209,(R (R Z5125 u32 32) u96 96),Z1209,Z1209⟩,⟨(R Z2210 u59 59),(R Z6437 u111 111),(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7120,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z655,(R Z4586 u106 106),Z655,Z655⟩,⟨(R (R Z1442 u96 96) u124 124),Z5417,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R Z2398 u78 78),Z6783,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3464,Z7246,Z3464,Z3464⟩⟩,⟨⟨(R (R Z859 u89 89) u113 113),(R (R (R Z4834 u32 32) u78 78) u96 96),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨(R u65 Z1698 65),(R (R (R Z5595 u32 32) u96 96) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2646,Z6885,Z2646,Z2646⟩,⟨Z3707,(R Z7380 u111 111),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3738,Z7423,(R u65 Z23 65)⟩,⟨Z954,(R (R (R Z4865 u78 78) u106 106) u124 124),Z954,Z954⟩,⟨Z1803,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1803,Z1803⟩,⟨(R Z2716 u124 124),(R Z6914 u111 111),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4035 u78 78),Z7639,(R u65 Z219 65)⟩,⟨Z1117,(R Z5003 u79 79),Z1117,Z1117⟩,⟨Z1982,Z5737,Z1982,Z1982⟩,⟨Z2859,Z7038,Z2859,Z2859⟩⟩,⟨⟨Z515,(R (R Z4436 u32 32) u96 96),(R Z7788 u111 111),Z515⟩,⟨Z1299,(R (R Z5240 u32 32) u96 96),Z1299,Z1299⟩,⟨Z2273,(R Z6725 u104 104),Z2273,Z2273⟩,⟨(R u64 Z3266 64),(R Z7155 u111 111),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z677,(R Z4682 u124 124),Z677,Z677⟩,⟨(R (R Z1499 u89 89) u125 125),Z5455,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨Z2419,Z6821,Z2419,Z2419⟩,⟨Z3545,(R Z7290 u111 111),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3800,Z7453,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z989 4),(R Z4897 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1838 4),(R (R Z5632 u32 32) u96 96),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2737 117),Z6941,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z317,(R (R Z4138 u32 32) u96 96),Z7692,Z317⟩,⟨Z1155,(R Z5027 u79 79),Z1155,Z1155⟩,⟨Z2032,(R (R Z5787 u106 106) u124 124),Z2032,Z2032⟩,⟨(R u57 Z2917 57),(R Z7065 u111 111),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4462 u32 32) u96 96),(R (R Z7837 u104 104) u111 111),(R u4 Z566 4)⟩,⟨(R (R Z1339 u89 89) u122 122),(R (R Z5343 u32 32) u96 96),(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,⟨(R (R (R Z2344 u105 105) u111 111) u125 125),(R Z6745 u111 111),(R (R (R Z2344 u105 105) u111 111) u125 125),(R (R (R Z2344 u105 105) u111 111) u125 125)⟩,⟨Z3339,Z7184,Z3339,Z3339⟩⟩,⟨⟨Z720,(R (R Z4747 u78 78) u79 79),Z720,Z720⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5517 u32 32) u96 96),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2472,Z6840,Z2472,Z2472⟩,⟨Z3585,(R Z7329 u111 111),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3863,(R Z7480 u111 111),(R u4 Z147 4)⟩,⟨(R u53 Z1033 53),(R Z4950 u79 79),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u117 Z1903 117),(R (R Z5648 u32 32) u96 96),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2763 53),Z6977,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4226,(R Z7715 u111 111),(R u4 Z353 4)⟩,⟨Z1177,(R (R Z5089 u32 32) u96 96),Z1177,Z1177⟩,⟨Z2149,Z5837,Z2149,Z2149⟩,⟨(R u123 (R u121 Z3036 121) 123),Z7097,(R u123 (R u121 Z3036 121) 123),(R u123 (R u121 Z3036 121) 123)⟩⟩,⟨⟨Z609,Z4512,Z609,Z609⟩,⟨(R Z1388 u89 89),(R Z5381 u106 106),(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨Z2361,Z6764,Z2361,Z2361⟩,⟨Z3424,(R Z7224 u111 111),Z3424,Z3424⟩⟩,⟨⟨(R Z783 u32 32),(R Z4815 u78 78),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1592,Z5562,Z1592,Z1592⟩,⟨Z2598,Z6865,Z2598,Z2598⟩,⟨Z3674,(R Z7356 u104 104),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3885,Z7567,(R u68 Z171 68)⟩,⟨Z1087,(R Z4978 u79 79),Z1087,Z1087⟩,⟨Z1948,Z5703,Z1948,Z1948⟩,⟨(R u53 Z2817 53),(R Z6998 u111 111),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z440,(R (R Z4318 u32 32) u96 96),(R Z7745 u111 111),Z440⟩,⟨Z1221,Z5147,Z1221,Z1221⟩,⟨Z2224,Z6515,Z2224,Z2224⟩,⟨Z3158,(R Z7125 u111 111),Z3158,Z3158⟩⟩,⟨⟨Z659,Z4596,Z659,Z659⟩,⟨Z1447,Z5423,Z1447,Z1447⟩,⟨Z2403,Z6789,Z2403,Z2403⟩,⟨Z3470,Z7252,Z3470,Z3470⟩⟩,⟨⟨Z875,(R (R Z4839 u78 78) u106 106),Z875,Z875⟩,⟨Z1720,(R (R Z5599 u32 32) u96 96),Z1720,Z1720⟩,⟨(R Z2662 u113 113),Z6891,(R Z2662 u113 113),(R Z2662 u113 113)⟩,⟨Z3713,(R Z7386 u104 104),Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3721,(R Z7395 u111 111),(R u1 Z9 1)⟩,⟨Z899,(R Z4848 u78 78),Z899,Z899⟩,⟨Z1744,(R (R (R Z5605 u32 32) u96 96) u124 124),Z1744,Z1744⟩,⟨Z2672,(R Z6898 u111 111),Z2672,Z2672⟩⟩,⟨⟨(R u1 Z180 1),(R Z3988 u78 78),(R Z7585 u111 111),(R u1 Z180 1)⟩,⟨Z1098,(R (R (R Z4983 u32 32) u79 79) u96 96),Z1098,Z1098⟩,⟨Z1959,(R Z5709 u106 106),Z1959,Z1959⟩,⟨(R u53 Z2822 53),(R Z7006 u111 111),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z461,(R (R Z4370 u32 32) u96 96),(R (R Z7756 u104 104) u111 111),Z461⟩,⟨(R Z1232 u96 96),(R Z5190 u124 124),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2243,Z6623,Z2243,Z2243⟩,⟨(R (R (R Z3206 u122 122) u125 125) u128 128),Z7133,(R (R (R Z3206 u122 122) u125 125) u128 128),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩,⟨⟨Z664,Z4616,Z664,Z664⟩,⟨Z1470,(R (R (R Z5433 u32 32) u96 96) u106 106),Z1470,Z1470⟩,⟨Z2408,Z6796,Z2408,Z2408⟩,⟨Z3495,Z7260,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3763,Z7432,(R u65 Z28 65)⟩,⟨Z967,(R Z4874 u78 78),Z967,Z967⟩,⟨Z1816,(R (R Z5621 u32 32) u96 96),Z1816,Z1816⟩,⟨(R u53 Z2723 53),Z6922,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z251,(R (R (R Z4071 u32 32) u79 79) u96 96),Z7650,Z251⟩,⟨Z1123,(R Z5011 u79 79),Z1123,Z1123⟩,⟨Z1998,(R Z5760 u106 106),Z1998,Z1998⟩,⟨Z2878,(R Z7047 u104 104),Z2878,Z2878⟩⟩,⟨⟨(R Z544 u79 79),(R (R Z4443 u32 32) u96 96),Z7801,(R Z544 u79 79)⟩,⟨Z1311,(R (R Z5245 u32 32) u96 96),Z1311,Z1311⟩,⟨(R (R Z2292 u106 106) u124 124),Z6732,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u64 Z3275 64),(R Z7164 u111 111),(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨Z709,(R Z4724 u124 124),Z709,Z709⟩,⟨Z1508,Z5487,Z1508,Z1508⟩,⟨(R u64 Z2457 64),Z6827,(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3566,Z7298,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3823,Z7461,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1006 68),(R (R (R Z4908 u32 32) u79 79) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1860 68),(R (R Z5637 u32 32) u96 96),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2751 117),Z6960,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z333 u79 79),Z4162,(R Z7699 u104 104),(R Z333 u79 79)⟩,⟨Z1161,(R Z5035 u79 79),Z1161,Z1161⟩,⟨Z2052,Z5795,Z2052,Z2052⟩,⟨(R (R u57 Z2929 57) u59 59),Z7072,(R (R u57 Z2929 57) u59 59),(R (R u57 Z2929 57) u59 59)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4467 u32 32) u96 96),(R Z7849 u111 111),(R u68 Z583 68)⟩,⟨Z1358,(R (R Z5348 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2349,Z6751,Z2349,Z2349⟩,⟨Z3355,Z7191,Z3355,Z3355⟩⟩,⟨⟨Z725,(R Z4766 u78 78),Z725,Z725⟩,⟨Z1564,(R Z5529 u124 124),Z1564,Z1564⟩,⟨(R (R Z2503 u111 111) u128 128),Z6846,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3594,Z7339,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3874,Z7504,(R u68 Z160 68)⟩,⟨(R u117 Z1056 117),(R Z4958 u79 79),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1913 117),Z5659,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2784 117),Z6985,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4262 u32 32) u96 96),(R Z7721 u104 104),(R u68 Z372 68)⟩,⟨Z1182,(R (R Z5118 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2161,(R Z5861 u124 124),Z2161,Z2161⟩,⟨(R u123 (R u121 Z3041 121) 123),Z7110,(R u123 (R u121 Z3041 121) 123),(R u123 (R u121 Z3041 121) 123)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4528,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1410,Z5402,Z1410,Z1410⟩,⟨Z2368,(R Z6773 u104 104),Z2368,Z2368⟩,⟨Z3441,Z7236,Z3441,Z3441⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z4827 u32 32) u78 78) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R (R Z1602 u79 79) u96 96),(R (R (R Z5588 u32 32) u96 96) u106 106),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R (R Z2608 u113 113) u122 122),(R Z6872 u104 104),(R (R Z2608 u113 113) u122 122),(R (R Z2608 u113 113) u122 122)⟩,⟨Z3684,(R Z7364 u104 104),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3726,Z7401,(R u1 Z13 1)⟩,⟨Z914,(R Z4855 u78 78),Z914,Z914⟩,⟨(R Z1763 u106 106),(R (R (R Z5609 u32 32) u96 96) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2683,Z6906,Z2683,Z2683⟩⟩,⟨⟨(R u65 Z206 65),(R (R (R Z4000 u32 32) u78 78) u96 96),(R Z7609 u111 111),(R u65 Z206 65)⟩,⟨Z1103,(R (R (R Z4987 u32 32) u79 79) u96 96),Z1103,Z1103⟩,⟨(R Z1971 u104 104),Z5717,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u117 Z2836 117),(R Z7019 u111 111),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4423 u32 32) u96 96),Z7761,(R (R Z488 u78 78) u106 106)⟩,⟨(R u57 Z1242 57),(R (R Z5209 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2254,Z6715,Z2254,Z2254⟩,⟨Z3211,Z7141,Z3211,Z3211⟩⟩,⟨⟨Z668,Z4634,Z668,Z668⟩,⟨Z1476,(R (R Z5437 u32 32) u96 96),Z1476,Z1476⟩,⟨Z2412,Z6808,Z2412,Z2412⟩,⟨Z3530,(R Z7269 u111 111),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3780,Z7440,(R u65 Z32 65)⟩,⟨(R u4 Z976 4),(R Z4882 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1825 4),(R (R Z5625 u32 32) u96 96),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2727 53),Z6928,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4091 u79 79),(R Z7674 u104 104),(R Z279 u78 78)⟩,⟨Z1127,(R (R (R Z5018 u79 79) u106 106) u124 124),Z1127,Z1127⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z5773 u106 106),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R (R Z2906 u104 104) u128 128),Z7056,(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4451 u32 32) u96 96),Z7810,(R u4 Z551 4)⟩,⟨Z1326,Z5281,Z1326,Z1326⟩,⟨Z2316,Z6737,Z2316,Z2316⟩,⟨Z3317,Z7173,Z3317,Z3317⟩⟩,⟨⟨Z713,(R (R Z4736 u78 78) u79 79),Z713,Z713⟩,⟨Z1518,(R (R Z5510 u32 32) u96 96),Z1518,Z1518⟩,⟨(R u64 Z2462 64),Z6832,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3572,Z7302,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3837,(R Z7468 u104 104),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1013 68),(R Z4923 u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1877 53),(R (R Z5641 u32 32) u96 96),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2756 53),(R Z6965 u104 104),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4183,Z7703,(R u4 Z340 4)⟩,⟨Z1167,(R Z5047 u79 79),Z1167,Z1167⟩,⟨(R u57 Z2086 57),Z5807,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2950 57),Z7078,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4487,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1372,Z5359,Z1372,Z1372⟩,⟨Z2354,Z6755,Z2354,Z2354⟩,⟨Z3375,Z7197,Z3375,Z3375⟩⟩,⟨⟨Z730,(R Z4798 u78 78),Z730,Z730⟩,⟨Z1568,Z5538,Z1568,Z1568⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6853 u111 111),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3620,Z7344,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3878,Z7512,(R u68 Z164 68)⟩,⟨(R u117 Z1064 117),(R Z4968 u79 79),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1935,(R Z5668 u106 106),Z1935,Z1935⟩,⟨(R u117 Z2788 117),(R Z6989 u111 111),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4282,(R Z7730 u111 111),(R u1 Z389 1)⟩,⟨Z1205,(R (R Z5122 u32 32) u96 96),Z1205,Z1205⟩,⟨Z2196,Z6213,Z2196,Z2196⟩,⟨(R u64 Z3071 64),Z7116,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4566 u106 106),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1419 u32 32),Z5407,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2388,Z6777,Z2388,Z2388⟩,⟨Z3458,(R Z7242 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4831 u32 32) u78 78) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1663 1),(R (R Z5592 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2634 u59 59),(R Z6878 u111 111),(R Z2634 u59 59),(R Z2634 u59 59)⟩,⟨Z3691,Z7373,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,Z7413,(R u65 Z20 65)⟩,⟨Z935,(R (R Z4860 u78 78) u106 106),Z935,Z935⟩,⟨Z1787,(R (R (R Z5613 u32 32) u96 96) u106 106),Z1787,Z1787⟩,⟨(R Z2713 u124 124),(R Z6911 u104 104),(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4022 u78 78),Z7633,(R u65 Z213 65)⟩,⟨Z1110,(R Z4998 u79 79),Z1110,Z1110⟩,⟨Z1975,Z5725,Z1975,Z1975⟩,⟨(R u117 Z2847 117),(R Z7031 u111 111),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z493,(R (R (R Z4430 u32 32) u96 96) u106 106),(R Z7779 u111 111),Z493⟩,⟨(R u57 Z1254 57),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2265,Z6720,Z2265,Z2265⟩,⟨(R u123 Z3255 123),(R Z7149 u111 111),(R u123 Z3255 123),(R u123 Z3255 123)⟩⟩,⟨⟨Z672,Z4658,Z672,Z672⟩,⟨(R (R Z1496 u89 89) u125 125),(R (R Z5441 u32 32) u96 96),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨Z2416,(R Z6815 u111 111),Z2416,Z2416⟩,⟨Z3538,Z7283,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3787,Z7449,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z984 4),(R Z4893 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1834 4),(R (R (R Z5629 u32 32) u96 96) u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2732 53),Z6936,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z302,(R Z4115 u79 79),(R Z7685 u111 111),Z302⟩,⟨Z1135,(R Z5022 u79 79),Z1135,Z1135⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z5782 u106 106),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R (R Z2910 u104 104) u128 128),(R Z7062 u104 104),(R (R Z2910 u104 104) u128 128),(R (R Z2910 u104 104) u128 128)⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4459 u32 32) u96 96) u124 124),(R Z7824 u111 111),(R u4 Z560 4)⟩,⟨(R (R Z1336 u89 89) u122 122),(R (R Z5340 u32 32) u96 96),(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,⟨Z2321,(R Z6742 u104 104),Z2321,Z2321⟩,⟨Z3331,Z7179,Z3331,Z3331⟩⟩,⟨⟨Z717,(R (R Z4742 u78 78) u79 79),Z717,Z717⟩,⟨Z1533,(R (R Z5514 u32 32) u96 96),Z1533,Z1533⟩,⟨(R u64 Z2468 64),(R Z6836 u111 111),(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3581,Z7316,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3859,(R (R Z7476 u104 104) u111 111),(R u4 Z144 4)⟩,⟨(R u53 Z1027 53),(R (R Z4934 u79 79) u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1888 53),(R (R Z5645 u32 32) u96 96),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2760 53),Z6972,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4214 u106 106),Z7710,(R u4 Z347 4)⟩,⟨Z1174,(R (R Z5060 u32 32) u96 96),Z1174,Z1174⟩,⟨(R u57 Z2095 57),Z5822,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2954 57),Z7085,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z603,Z4499,Z603,Z603⟩,⟨Z1384,(R Z5376 u106 106),Z1384,Z1384⟩,⟨Z2358,Z6759,Z2358,Z2358⟩,⟨Z3413,(R Z7212 u111 111),Z3413,Z3413⟩⟩,⟨⟨Z762,(R (R Z4810 u78 78) u124 124),Z762,Z762⟩,⟨Z1572,(R Z5543 u106 106),Z1572,Z1572⟩,⟨Z2581,(R Z6860 u111 111),Z2581,Z2581⟩,⟨Z3645,Z7349,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3882,Z7526,(R u68 Z168 68)⟩,⟨Z1070,(R Z4975 u79 79),Z1070,Z1070⟩,⟨Z1942,Z5678,Z1942,Z1942⟩,⟨(R u53 Z2808 53),(R Z6995 u104 104),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4302 u124 124),Z7737,(R u65 Z418 65)⟩,⟨Z1212,(R (R Z5126 u32 32) u96 96),Z1212,Z1212⟩,⟨(R Z2212 u59 59),Z6493,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7122 u104 104),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z656,(R Z4587 u106 106),Z656,Z656⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R Z5418 u32 32) u96 96),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R (R Z2399 u78 78) u106 106),Z6784,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3465,Z7248,Z3465,Z3465⟩⟩,⟨⟨Z864,(R (R (R (R Z4835 u32 32) u78 78) u96 96) u124 124),Z864,Z864⟩,⟨Z1712,(R (R Z5596 u32 32) u96 96),Z1712,Z1712⟩,⟨(R u123 Z2647 123),Z6886,(R u123 Z2647 123),(R u123 Z2647 123)⟩,⟨Z3708,(R Z7383 u104 104),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3739,Z7424,(R u65 Z24 65)⟩,⟨Z958,(R (R Z4866 u78 78) u106 106),Z958,Z958⟩,⟨Z1808,(R (R Z5617 u32 32) u96 96),Z1808,Z1808⟩,⟨(R Z2717 u124 124),Z6915,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨Z228,(R (R Z4038 u78 78) u124 124),(R Z7640 u111 111),Z228⟩,⟨Z1118,(R Z5004 u79 79),Z1118,Z1118⟩,⟨Z1984,(R Z5751 u124 124),Z1984,Z1984⟩,⟨Z2865,Z7040,Z2865,Z2865⟩⟩,⟨⟨Z517,(R (R Z4438 u32 32) u96 96),Z7789,Z517⟩,⟨Z1300,(R (R Z5241 u32 32) u96 96),Z1300,Z1300⟩,⟨Z2275,Z6726,Z2275,Z2275⟩,⟨(R u64 Z3267 64),(R Z7159 u104 104),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z678,Z4694,Z678,Z678⟩,⟨Z1500,(R Z5461 u124 124),Z1500,Z1500⟩,⟨Z2420,(R Z6823 u104 104),Z2420,Z2420⟩,⟨Z3546,Z7293,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3801,(R Z7455 u104 104),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z990 4),(R (R Z4898 u78 78) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1848 68),(R (R Z5633 u32 32) u96 96),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2740 117),Z6942,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4139 u32 32) u96 96),Z7693,(R Z328 u79 79)⟩,⟨Z1156,(R Z5028 u79 79),Z1156,Z1156⟩,⟨Z2033,(R Z5788 u106 106),Z2033,Z2033⟩,⟨(R u57 Z2918 57),Z7066,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4463 u32 32) u96 96),(R Z7838 u104 104),(R u68 Z574 68)⟩,⟨Z1341,(R (R Z5344 u32 32) u96 96),Z1341,Z1341⟩,⟨(R (R Z2345 u111 111) u125 125),Z6746,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,⟨Z3341,(R Z7185 u111 111),Z3341,Z3341⟩⟩,⟨⟨Z721,(R (R (R Z4748 u78 78) u79 79) u124 124),Z721,Z721⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R (R Z5518 u32 32) u96 96) u124 124),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u64 Z2473 64),(R Z6842 u104 104),(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3586,Z7332,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3864,(R Z7483 u111 111),(R u4 Z154 4)⟩,⟨(R u53 Z1038 53),(R Z4951 u79 79),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1905 117),(R (R Z5649 u32 32) u96 96),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2780 117),(R Z6979 u111 111),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4234,Z7716,(R u68 Z361 68)⟩,⟨Z1178,(R (R Z5102 u32 32) u96 96),Z1178,Z1178⟩,⟨Z2151,Z5849,Z2151,Z2151⟩,⟨(R u123 (R u121 Z3037 121) 123),Z7098,(R u123 (R u121 Z3037 121) 123),(R u123 (R u121 Z3037 121) 123)⟩⟩,⟨⟨Z615,Z4520,Z615,Z615⟩,⟨Z1394,Z5386,Z1394,Z1394⟩,⟨Z2363,Z6767,Z2363,Z2363⟩,⟨Z3425,Z7227,Z3425,Z3425⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4823 u78 78) u124 124),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1594,(R Z5563 u124 124),Z1594,Z1594⟩,⟨Z2599,(R Z6866 u111 111),Z2599,Z2599⟩,⟨Z3675,Z7357,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3886,(R Z7575 u111 111),(R u68 Z172 68)⟩,⟨Z1088,(R (R (R Z4979 u32 32) u79 79) u96 96),Z1088,Z1088⟩,⟨Z1949,Z5704,Z1949,Z1949⟩,⟨(R u53 Z2818 53),Z7002,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z446,Z4354,Z7746,Z446⟩,⟨Z1224,(R Z5153 u106 106),Z1224,Z1224⟩,⟨(R u123 Z2225 123),Z6517,(R u123 Z2225 123),(R u123 Z2225 123)⟩,⟨(R u64 Z3174 64),Z7126,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z660,Z4606,Z660,Z660⟩,⟨Z1450,(R Z5428 u124 124),Z1450,Z1450⟩,⟨Z2404,(R Z6790 u111 111),Z2404,Z2404⟩,⟨Z3471,Z7253,Z3471,Z3471⟩⟩,⟨⟨Z879,(R Z4840 u78 78),Z879,Z879⟩,⟨Z1723,(R (R Z5600 u32 32) u96 96),Z1723,Z1723⟩,⟨Z2666,Z6892,Z2666,Z2666⟩,⟨Z3715,Z7388,Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3722,Z7398,(R u1 Z10 1)⟩,⟨Z908,(R (R Z4849 u78 78) u106 106),Z908,Z908⟩,⟨(R Z1760 u106 106),(R (R Z5606 u32 32) u96 96),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2677,Z6901,Z2677,Z2677⟩⟩,⟨⟨(R u1 Z181 1),(R Z3991 u78 78),Z7586,(R u1 Z181 1)⟩,⟨Z1100,(R (R (R Z4984 u32 32) u79 79) u96 96),Z1100,Z1100⟩,⟨Z1967,(R Z5713 u106 106),Z1967,Z1967⟩,⟨(R u117 Z2833 117),Z7009,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z462,(R (R Z4371 u32 32) u96 96),(R Z7757 u104 104),Z462⟩,⟨(R Z1233 u96 96),(R Z5191 u124 124),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2245,Z6673,Z2245,Z2245⟩,⟨(R (R (R Z3207 u122 122) u125 125) u128 128),(R Z7134 u111 111),(R (R (R Z3207 u122 122) u125 125) u128 128),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩,⟨⟨Z665,Z4622,Z665,Z665⟩,⟨Z1471,(R (R Z5434 u32 32) u96 96),Z1471,Z1471⟩,⟨Z2409,Z6801,Z2409,Z2409⟩,⟨Z3501,Z7261,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3775,Z7434,(R u65 Z29 65)⟩,⟨Z968,(R Z4875 u78 78),Z968,Z968⟩,⟨Z1817,(R (R (R Z5622 u32 32) u96 96) u124 124),Z1817,Z1817⟩,⟨(R u53 Z2724 53),Z6923,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z275 u78 78),(R (R (R Z4072 u32 32) u79 79) u96 96),(R Z7657 u111 111),(R Z275 u78 78)⟩,⟨Z1124,(R (R Z5012 u79 79) u106 106),Z1124,Z1124⟩,⟨Z2003,(R Z5764 u106 106),Z2003,Z2003⟩,⟨(R u64 Z2879 64),Z7049,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4446 u32 32) u96 96),(R (R Z7805 u104 104) u111 111),(R Z545 u79 79)⟩,⟨Z1313,(R (R Z5246 u32 32) u96 96),Z1313,Z1313⟩,⟨(R Z2293 u124 124),Z6733,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u64 Z3276 64),Z7165,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨Z710,(R Z4726 u124 124),Z710,Z710⟩,⟨Z1509,(R Z5500 u124 124),Z1509,Z1509⟩,⟨Z2459,Z6829,Z2459,Z2459⟩,⟨Z3568,Z7299,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3830,(R Z7462 u104 104),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1008 68),(R Z4917 u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1864 68),(R (R Z5638 u32 32) u96 96),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R (R u117 (R Z2752 u113 113) 117) u125 125),Z6961,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩⟩,⟨⟨Z334,Z4167,Z7700,Z334⟩,⟨Z1163,(R Z5038 u79 79),Z1163,Z1163⟩,⟨Z2053,Z5798,Z2053,Z2053⟩,⟨(R u57 Z2947 57),Z7073,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4468 u32 32) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1363 u59 59),(R (R (R Z5349 u32 32) u96 96) u124 124),(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨Z2350,Z6752,Z2350,Z2350⟩,⟨Z3357,Z7192,Z3357,Z3357⟩⟩,⟨⟨Z727,(R Z4767 u78 78),Z727,Z727⟩,⟨Z1565,(R Z5532 u106 106),Z1565,Z1565⟩,⟨(R (R (R Z2504 u104 104) u111 111) u128 128),(R Z6850 u104 104),(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R (R Z2504 u104 104) u111 111) u128 128)⟩,⟨Z3595,(R Z7340 u111 111),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3875,(R Z7506 u104 104),(R u68 Z161 68)⟩,⟨(R u117 Z1058 117),(R (R Z4963 u79 79) u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1914 117),Z5661,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2785 117),(R Z6986 u104 104),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4266,Z7723,(R u68 Z377 68)⟩,⟨Z1185,(R (R Z5119 u32 32) u96 96),Z1185,Z1185⟩,⟨Z2162,Z5862,Z2162,Z2162⟩,⟨(R (R u123 Z3050 123) u124 124),(R Z7112 u104 104),(R (R u123 Z3050 123) u124 124),(R (R u123 Z3050 123) u124 124)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4540,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R Z1415 u32 32),Z5403,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2376,Z6774,Z2376,Z2376⟩,⟨Z3451,Z7238,Z3451,Z3451⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R Z5589 u32 32) u96 96),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R Z2609 u113 113),Z6874,(R Z2609 u113 113),(R Z2609 u113 113)⟩,⟨Z3686,Z7366,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3727,Z7407,(R u1 Z14 1)⟩,⟨Z915,(R (R Z4856 u78 78) u124 124),Z915,Z915⟩,⟨(R Z1764 u106 106),(R (R (R Z5610 u32 32) u96 96) u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2691,Z6907,Z2691,Z2691⟩⟩,⟨⟨(R u65 Z207 65),(R Z4002 u78 78),(R Z7615 u111 111),(R u65 Z207 65)⟩,⟨Z1104,(R (R (R (R Z4988 u32 32) u79 79) u96 96) u124 124),Z1104,Z1104⟩,⟨(R Z1972 u104 104),(R Z5722 u124 124),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u117 Z2844 117),(R (R Z7024 u104 104) u111 111),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4426 u32 32) u96 96),(R Z7763 u111 111),(R Z490 u106 106)⟩,⟨(R u57 Z1244 57),(R (R Z5222 u32 32) u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2258,Z6716,Z2258,Z2258⟩,⟨(R u64 Z3219 64),(R Z7142 u111 111),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z669,Z4635,Z669,Z669⟩,⟨Z1481,(R (R Z5438 u32 32) u96 96),Z1481,Z1481⟩,⟨Z2413,Z6809,Z2413,Z2413⟩,⟨Z3531,(R Z7275 u111 111),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3782,(R Z7441 u111 111),(R u65 Z33 65)⟩,⟨(R u4 Z978 4),(R Z4889 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1827 4),(R (R Z5626 u32 32) u96 96),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2728 53),(R Z6929 u111 111),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4106 u79 79),(R (R Z7675 u104 104) u111 111),(R Z280 u78 78)⟩,⟨Z1128,(R (R Z5019 u79 79) u106 106),Z1128,Z1128⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z5775 u106 106),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R Z2907 u128 128),Z7057,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4454 u32 32) u96 96),(R Z7812 u111 111),(R u4 Z554 4)⟩,⟨Z1328,(R (R Z5314 u32 32) u96 96),Z1328,Z1328⟩,⟨Z2318,Z6738,Z2318,Z2318⟩,⟨Z3319,Z7176,Z3319,Z3319⟩⟩,⟨⟨Z714,(R (R (R (R Z4738 u32 32) u78 78) u79 79) u96 96),Z714,Z714⟩,⟨Z1519,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1519,Z1519⟩,⟨Z2463,(R Z6833 u104 104),Z2463,Z2463⟩,⟨Z3574,Z7303,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3839,(R Z7471 u111 111),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1015 68),(R (R (R Z4924 u32 32) u79 79) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1879 53),(R (R Z5642 u32 32) u96 96),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2757 53),Z6966,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4202 u32 32) u96 96),Z7707,(R u4 Z341 4)⟩,⟨Z1169,(R Z5052 u79 79),Z1169,Z1169⟩,⟨(R u57 Z2089 57),Z5812,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2951 57),(R Z7079 u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4490,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1373,Z5362,Z1373,Z1373⟩,⟨Z2355,Z6756,Z2355,Z2355⟩,⟨Z3382,Z7198,Z3382,Z3382⟩⟩,⟨⟨Z731,(R Z4799 u78 78),Z731,Z731⟩,⟨Z1569,(R Z5539 u124 124),Z1569,Z1569⟩,⟨Z2560,(R Z6857 u104 104),Z2560,Z2560⟩,⟨Z3633,Z7345,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3879,Z7513,(R u68 Z165 68)⟩,⟨(R u117 Z1065 117),(R (R Z4969 u79 79) u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1937,(R Z5670 u106 106),Z1937,Z1937⟩,⟨(R u117 Z2789 117),Z6990,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4286,Z7733,(R u1 Z392 1)⟩,⟨(R Z1207 u32 32),(R (R Z5123 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2198,Z6273,Z2198,Z2198⟩,⟨Z3072,Z7118,Z3072,Z3072⟩⟩,⟨⟨Z653,(R Z4574 u106 106),Z653,Z653⟩,⟨(R Z1420 u32 32),Z5414,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R Z2396 u78 78) u106 106),Z6781,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3460,Z7243,Z3460,Z3460⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4832 u32 32) u78 78) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1689 65),(R (R Z5593 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2635 u59 59),Z6879,(R Z2635 u59 59),(R Z2635 u59 59)⟩,⟨Z3692,(R Z7374 u111 111),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,Z7414,(R u65 Z21 65)⟩,⟨Z938,(R (R Z4863 u78 78) u106 106),Z938,Z938⟩,⟨Z1796,(R (R (R (R Z5614 u32 32) u96 96) u106 106) u124 124),Z1796,Z1796⟩,⟨(R Z2714 u124 124),Z6912,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4026 u78 78),Z7634,(R u65 Z214 65)⟩,⟨Z1113,(R Z5000 u79 79),Z1113,Z1113⟩,⟨(R Z1976 u104 104),Z5730,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u117 Z2848 117),(R Z7034 u111 111),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z512,(R (R (R Z4432 u32 32) u96 96) u106 106),(R Z7782 u104 104),Z512⟩,⟨Z1288,(R (R Z5238 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2267,Z6721,Z2267,Z2267⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),Z7150,(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z675,Z4672,Z675,Z675⟩,⟨(R Z1497 u125 125),(R (R Z5442 u32 32) u96 96),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2417,Z6818,Z2417,Z2417⟩,⟨Z3540,(R Z7284 u111 111),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3789,(R Z7450 u111 111),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z986 4),(R Z4894 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1836 4),(R (R Z5630 u32 32) u96 96),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2735 53),Z6937,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z303,(R Z4118 u79 79),Z7688,Z303⟩,⟨Z1137,(R Z5025 u79 79),Z1137,Z1137⟩,⟨(R Z2029 u111 111),(R Z5785 u106 106),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R (R Z2911 u104 104) u128 128),Z7063,(R (R Z2911 u104 104) u128 128),(R (R Z2911 u104 104) u128 128)⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4460 u32 32) u96 96) u124 124),(R Z7833 u104 104),(R u4 Z561 4)⟩,⟨(R (R Z1337 u89 89) u122 122),(R (R Z5341 u32 32) u96 96),(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,⟨Z2330,Z6743,Z2330,Z2330⟩,⟨Z3333,(R Z7182 u104 104),Z3333,Z3333⟩⟩,⟨⟨Z718,(R (R Z4743 u78 78) u79 79),Z718,Z718⟩,⟨Z1535,(R (R Z5515 u32 32) u96 96),Z1535,Z1535⟩,⟨(R u64 Z2470 64),Z6837,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3582,Z7323,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3861,(R Z7477 u104 104),(R u4 Z145 4)⟩,⟨(R u53 Z1030 53),(R (R (R Z4939 u32 32) u79 79) u96 96),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u53 Z1891 53),(R (R Z5646 u32 32) u96 96),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2761 53),Z6973,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4218,(R Z7712 u104 104),(R u4 Z351 4)⟩,⟨Z1175,(R (R Z5075 u32 32) u96 96),Z1175,Z1175⟩,⟨Z2140,Z5824,Z2140,Z2140⟩,⟨(R u57 Z2955 57),Z7086,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z606,(R Z4502 u124 124),Z606,Z606⟩,⟨(R u123 Z1386 123),(R Z5378 u106 106),(R u123 Z1386 123),(R u123 Z1386 123)⟩,⟨Z2359,Z6760,Z2359,Z2359⟩,⟨Z3418,Z7217,Z3418,Z3418⟩⟩,⟨⟨(R Z779 u32 32),(R Z4812 u78 78),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1573,Z5555,Z1573,Z1573⟩,⟨Z2582,Z6861,Z2582,Z2582⟩,⟨Z3647,(R Z7350 u111 111),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3883,(R Z7528 u111 111),(R u68 Z169 68)⟩,⟨Z1076,(R (R Z4976 u79 79) u124 124),Z1076,Z1076⟩,⟨Z1945,Z5683,Z1945,Z1945⟩,⟨(R u53 Z2809 53),Z6996,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z424 65),Z4309,(R Z7738 u111 111),(R u65 Z424 65)⟩,⟨Z1215,Z5134,Z1215,Z1215⟩,⟨(R Z2215 u59 59),Z6497,(R Z2215 u59 59),(R Z2215 u59 59)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7123,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z657,Z4590,Z657,Z657⟩,⟨(R (R Z1445 u96 96) u124 124),Z5420,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z6787 u104 104),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3467,Z7250,Z3467,Z3467⟩⟩,⟨⟨Z869,(R (R (R Z4836 u32 32) u78 78) u96 96),Z869,Z869⟩,⟨Z1717,(R (R Z5597 u32 32) u96 96),Z1717,Z1717⟩,⟨Z2649,Z6888,Z2649,Z2649⟩,⟨Z3710,(R Z7384 u104 104),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3741,(R Z7428 u104 104),(R u65 Z25 65)⟩,⟨Z961,(R (R Z4867 u78 78) u106 106),Z961,Z961⟩,⟨Z1813,(R (R Z5618 u32 32) u96 96),Z1813,Z1813⟩,⟨(R Z2718 u124 124),Z6917,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨Z243,(R Z4047 u78 78),Z7641,Z243⟩,⟨Z1120,(R Z5005 u79 79),Z1120,Z1120⟩,⟨Z1985,Z5752,Z1985,Z1985⟩,⟨Z2869,Z7042,Z2869,Z2869⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4439 u32 32) u96 96),(R Z7791 u111 111),(R Z540 u79 79)⟩,⟨Z1302,(R (R Z5242 u32 32) u96 96),Z1302,Z1302⟩,⟨(R (R Z2289 u106 106) u124 124),Z6727,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u64 Z3269 64),(R (R Z7160 u104 104) u111 111),(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨Z706,(R Z4698 u124 124),Z706,Z706⟩,⟨Z1505,Z5463,Z1505,Z1505⟩,⟨Z2421,Z6824,Z2421,Z2421⟩,⟨Z3547,Z7295,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3803,Z7456,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z999 68),(R Z4900 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1853 68),(R (R Z5634 u32 32) u96 96),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2741 117),(R Z6943 u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z329 u79 79),(R (R Z4140 u32 32) u96 96),(R Z7694 u111 111),(R Z329 u79 79)⟩,⟨Z1157,(R Z5029 u79 79),Z1157,Z1157⟩,⟨Z2034,Z5789,Z2034,Z2034⟩,⟨(R u57 Z2926 57),Z7068,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4464 u32 32) u96 96),(R (R Z7840 u104 104) u111 111),(R u68 Z577 68)⟩,⟨Z1346,(R (R Z5345 u32 32) u96 96),Z1346,Z1346⟩,⟨(R (R Z2346 u105 105) u125 125),Z6748,(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,⟨Z3351,Z7186,Z3351,Z3351⟩⟩,⟨⟨Z722,(R (R Z4749 u78 78) u79 79),Z722,Z722⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5519 u32 32) u96 96),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u64 Z2474 64),Z6843,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3589,Z7333,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3866,Z7484,(R u4 Z156 4)⟩,⟨(R u53 Z1041 53),(R (R (R Z4953 u32 32) u79 79) u96 96),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1907 117),(R (R (R Z5650 u32 32) u96 96) u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2781 117),Z6980,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4238,(R Z7718 u104 104),(R u68 Z365 68)⟩,⟨Z1179,(R (R Z5115 u32 32) u96 96),Z1179,Z1179⟩,⟨Z2154,(R Z5854 u124 124),Z2154,Z2154⟩,⟨(R u123 (R u121 Z3038 121) 123),(R Z7104 u111 111),(R u123 (R u121 Z3038 121) 123),(R u123 (R u121 Z3038 121) 123)⟩⟩,⟨⟨Z620,Z4522,Z620,Z620⟩,⟨Z1398,(R Z5387 u124 124),Z1398,Z1398⟩,⟨Z2365,Z6768,Z2365,Z2365⟩,⟨Z3427,Z7228,Z3427,Z3427⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z4824 u78 78),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1597,Z5565,Z1597,Z1597⟩,⟨Z2602,(R Z6869 u104 104),Z2602,Z2602⟩,⟨Z3677,Z7358,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z3982 u78 78),Z7576,(R u68 Z173 68)⟩,⟨Z1090,(R (R (R Z4980 u32 32) u79 79) u96 96),Z1090,Z1090⟩,⟨Z1950,(R Z5705 u124 124),Z1950,Z1950⟩,⟨(R u53 Z2819 53),(R Z7003 u104 104),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z452,Z4356,Z7749,Z452⟩,⟨(R Z1229 u96 96),Z5163,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u123 Z2235 123),Z6519,(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨Z3183,Z7128,Z3183,Z3183⟩⟩,⟨⟨Z661,Z4608,Z661,Z661⟩,⟨Z1458,Z5429,Z1458,Z1458⟩,⟨Z2405,Z6791,Z2405,Z2405⟩,⟨Z3472,(R Z7254 u111 111),Z3472,Z3472⟩⟩,⟨⟨Z882,(R Z4841 u78 78),Z882,Z882⟩,⟨Z1724,(R (R Z5601 u32 32) u96 96),Z1724,Z1724⟩,⟨Z2667,(R Z6895 u104 104),Z2667,Z2667⟩,⟨Z3716,(R Z7389 u111 111),Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3724,Z7399,(R u1 Z11 1)⟩,⟨Z911,(R Z4850 u78 78),Z911,Z911⟩,⟨Z1761,(R (R Z5607 u32 32) u96 96),Z1761,Z1761⟩,⟨Z2678,Z6902,Z2678,Z2678⟩⟩,⟨⟨(R u1 Z186 1),(R (R (R Z3998 u32 32) u78 78) u96 96),Z7592,(R u1 Z186 1)⟩,⟨Z1101,(R (R (R Z4985 u32 32) u79 79) u96 96),Z1101,Z1101⟩,⟨Z1968,(R Z5715 u106 106),Z1968,Z1968⟩,⟨(R u117 Z2834 117),(R Z7010 u104 104),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z464,Z4406,Z7759,Z464⟩,⟨(R Z1234 u96 96),Z5192,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2246,Z6713,Z2246,Z2246⟩,⟨(R (R Z3208 u125 125) u128 128),Z7135,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨Z666,Z4626,Z666,Z666⟩,⟨Z1472,(R (R Z5435 u32 32) u96 96),Z1472,Z1472⟩,⟨Z2410,Z6802,Z2410,Z2410⟩,⟨Z3503,(R Z7262 u111 111),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3776,Z7435,(R u65 Z30 65)⟩,⟨Z969,(R Z4879 u78 78),Z969,Z969⟩,⟨Z1818,(R (R Z5623 u32 32) u96 96),Z1818,Z1818⟩,⟨(R u53 Z2725 53),(R Z6926 u104 104),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4078 u79 79),Z7663,(R Z276 u78 78)⟩,⟨Z1125,(R (R Z5014 u79 79) u106 106),Z1125,Z1125⟩,⟨Z2016,(R Z5766 u106 106),Z2016,Z2016⟩,⟨Z2892,(R Z7050 u111 111),Z2892,Z2892⟩⟩,⟨⟨Z546,(R (R Z4447 u32 32) u96 96),(R Z7806 u104 104),Z546⟩,⟨Z1314,Z5256,Z1314,Z1314⟩,⟨(R (R Z2294 u106 106) u124 124),Z6734,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u64 Z3278 64),(R Z7167 u111 111),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨Z711,(R Z4728 u124 124),Z711,Z711⟩,⟨Z1510,(R Z5507 u124 124),Z1510,Z1510⟩,⟨(R u64 Z2460 64),Z6830,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3569,Z7300,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3833,Z7464,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1010 68),(R (R Z4918 u79 79) u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1871,(R (R Z5639 u32 32) u96 96),Z1871,Z1871⟩,⟨Z2753,Z6962,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z335 4),Z4175,Z7701,(R u4 Z335 4)⟩,⟨Z1164,(R Z5041 u79 79),Z1164,Z1164⟩,⟨Z2055,Z5801,Z2055,Z2055⟩,⟨(R u57 Z2948 57),(R Z7076 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4474 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1364 u59 59),(R (R Z5350 u32 32) u96 96),(R Z1364 u59 59),(R Z1364 u59 59)⟩,⟨Z2352,Z6753,Z2352,Z2352⟩,⟨Z3359,Z7193,Z3359,Z3359⟩⟩,⟨⟨Z728,(R (R (R Z4771 u32 32) u78 78) u96 96),Z728,Z728⟩,⟨Z1566,Z5533,Z1566,Z1566⟩,⟨(R (R (R Z2505 u104 104) u111 111) u128 128),Z6851,(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128)⟩,⟨Z3596,Z7341,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3876,Z7507,(R u68 Z162 68)⟩,⟨(R u117 Z1059 117),(R Z4965 u79 79),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1919,Z5662,Z1919,Z1919⟩,⟨(R u117 Z2786 117),Z6987,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z384 u104 104),(R Z4274 u106 106),(R Z7724 u111 111),(R Z384 u104 104)⟩,⟨Z1186,(R (R Z5120 u32 32) u96 96),Z1186,Z1186⟩,⟨Z2189,Z5871,Z2189,Z2189⟩,⟨(R u64 Z3069 64),Z7114,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z4542 u124 124),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R Z1417 u32 32),Z5404,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2377,Z6775,Z2377,Z2377⟩,⟨Z3454,Z7239,Z3454,Z3454⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1604 u79 79) u96 96),(R (R Z5590 u32 32) u96 96),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R (R Z2611 u113 113) u122 122),(R Z6875 u111 111),(R (R Z2611 u113 113) u122 122),(R (R Z2611 u113 113) u122 122)⟩,⟨Z3689,(R Z7367 u111 111),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3729,Z7411,(R u1 Z15 1)⟩,⟨Z916,(R Z4857 u78 78),Z916,Z916⟩,⟨Z1765,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1765,Z1765⟩,⟨Z2693,Z6908,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4010 u78 78) u106 106),(R (R Z7620 u104 104) u111 111),(R u65 Z208 65)⟩,⟨Z1105,(R (R (R Z4989 u32 32) u79 79) u96 96),Z1105,Z1105⟩,⟨(R Z1973 u104 104),Z5723,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u117 Z2845 117),(R Z7025 u104 104),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4427 u32 32) u96 96),(R Z7773 u111 111),(R (R Z491 u78 78) u106 106)⟩,⟨(R u57 Z1248 57),(R (R Z5235 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2263,Z6718,Z2263,Z2263⟩,⟨(R u64 Z3221 64),Z7147,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z670,(R Z4638 u124 124),Z670,Z670⟩,⟨Z1487,(R (R Z5439 u32 32) u96 96),Z1487,Z1487⟩,⟨Z2414,Z6813,Z2414,Z2414⟩,⟨Z3533,(R (R Z7280 u104 104) u111 111),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3784,Z7444,(R u65 Z34 65)⟩,⟨(R u4 Z980 4),(R Z4890 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1828 4),(R (R Z5627 u32 32) u96 96),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2729 53),Z6934,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z281,(R Z4107 u79 79),(R Z7682 u111 111),Z281⟩,⟨Z1129,(R (R Z5020 u79 79) u106 106),Z1129,Z1129⟩,⟨(R Z2026 u104 104),(R (R Z5776 u106 106) u124 124),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R Z2908 u104 104),Z7058,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4455 u32 32) u96 96),Z7813,(R u4 Z555 4)⟩,⟨Z1331,(R (R Z5327 u32 32) u96 96),Z1331,Z1331⟩,⟨Z2319,Z6739,Z2319,Z2319⟩,⟨Z3321,Z7177,Z3321,Z3321⟩⟩,⟨⟨Z715,(R (R Z4739 u78 78) u79 79),Z715,Z715⟩,⟨Z1520,(R (R Z5512 u32 32) u96 96),Z1520,Z1520⟩,⟨(R u64 Z2464 64),Z6834,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3575,(R Z7304 u111 111),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3840,(R Z7474 u104 104),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1016 68),(R (R Z4927 u79 79) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1881 53),(R (R Z5643 u32 32) u96 96),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2758 53),(R Z6968 u111 111),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4203 u32 32) u96 96),Z7708,(R u4 Z345 4)⟩,⟨Z1172,(R (R Z5055 u79 79) u124 124),Z1172,Z1172⟩,⟨(R u57 Z2091 57),(R Z5815 u124 124),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2952 57),Z7080,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z599,Z4491,Z599,Z599⟩,⟨(R u123 Z1374 123),Z5372,(R u123 Z1374 123),(R u123 Z1374 123)⟩,⟨Z2356,Z6757,Z2356,Z2356⟩,⟨Z3385,(R Z7199 u111 111),Z3385,Z3385⟩⟩,⟨⟨Z758,(R (R (R Z4800 u32 32) u78 78) u96 96),Z758,Z758⟩,⟨Z1570,Z5541,Z1570,Z1570⟩,⟨Z2573,Z6858,Z2573,Z2573⟩,⟨Z3635,(R Z7347 u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3880,Z7514,(R u68 Z166 68)⟩,⟨(R u117 Z1067 117),(R Z4970 u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1939,(R Z5671 u106 106),Z1939,Z1939⟩,⟨Z2806,Z6992,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z398 1),Z4290,(R Z7735 u104 104),(R u1 Z398 1)⟩,⟨(R Z1208 u32 32),(R (R (R Z5124 u32 32) u96 96) u124 124),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2207,Z6329,Z2207,Z2207⟩,⟨(R Z3076 u59 59),Z7119,(R Z3076 u59 59),(R Z3076 u59 59)⟩⟩,⟨⟨Z654,(R (R Z4578 u106 106) u124 124),Z654,Z654⟩,⟨(R Z1441 u96 96),(R Z5416 u124 124),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R (R Z2397 u78 78) u106 106),Z6782,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3462,(R Z7245 u111 111),Z3462,Z3462⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4833 u32 32) u78 78) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1692 65),(R (R Z5594 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2639 u59 59),Z6884,(R Z2639 u59 59),(R Z2639 u59 59)⟩,⟨Z3696,Z7379,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3737,(R Z7420 u111 111),(R u65 Z22 65)⟩,⟨Z948,(R (R Z4864 u78 78) u106 106),Z948,Z948⟩,⟨Z1802,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1802,Z1802⟩,⟨Z2715,Z6913,Z2715,Z2715⟩⟩,⟨⟨(R u65 Z218 65),(R Z4034 u78 78),Z7638,(R u65 Z218 65)⟩,⟨Z1116,(R (R Z5002 u79 79) u106 106),Z1116,Z1116⟩,⟨Z1977,Z5731,Z1977,Z1977⟩,⟨Z2857,Z7037,Z2857,Z2857⟩⟩,⟨⟨Z514,(R (R Z4434 u32 32) u96 96),(R (R Z7784 u104 104) u111 111),Z514⟩,⟨Z1296,(R (R Z5239 u32 32) u96 96),Z1296,Z1296⟩,⟨Z2268,Z6722,Z2268,Z2268⟩,⟨(R u64 Z3265 64),Z7154,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨Z676,Z4679,Z676,Z676⟩,⟨(R (R Z1498 u89 89) u125 125),(R Z5451 u124 124),(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨Z2418,Z6819,Z2418,Z2418⟩,⟨Z3543,(R Z7287 u111 111),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3791,Z7451,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z987 4),(R (R Z4895 u78 78) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1837 4),(R (R Z5631 u32 32) u96 96),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2736 53),(R Z6940 u104 104),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z304,(R Z4120 u79 79),(R Z7691 u104 104),Z304⟩,⟨Z1151,(R (R Z5026 u79 79) u124 124),Z1151,Z1151⟩,⟨Z2031,(R (R Z5786 u106 106) u124 124),Z2031,Z2031⟩,⟨(R u57 Z2916 57),Z7064,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4461 u32 32) u96 96),(R (R Z7834 u104 104) u111 111),(R u4 Z563 4)⟩,⟨(R (R Z1338 u89 89) u122 122),(R (R (R Z5342 u32 32) u96 96) u106 106),(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,⟨(R (R (R Z2342 u105 105) u111 111) u125 125),Z6744,(R (R (R Z2342 u105 105) u111 111) u125 125),(R (R (R Z2342 u105 105) u111 111) u125 125)⟩,⟨Z3337,Z7183,Z3337,Z3337⟩⟩,⟨⟨Z719,(R (R Z4746 u78 78) u79 79),Z719,Z719⟩,⟨Z1544,(R (R Z5516 u32 32) u96 96),Z1544,Z1544⟩,⟨(R u64 Z2471 64),Z6839,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3583,Z7328,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3862,Z7479,(R u4 Z146 4)⟩,⟨(R u53 Z1032 53),(R Z4948 u79 79),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1900 117),(R (R (R Z5647 u32 32) u96 96) u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2762 53),(R Z6976 u104 104),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4222,Z7713,(R u4 Z352 4)⟩,⟨Z1176,Z5084,Z1176,Z1176⟩,⟨Z2147,(R Z5836 u124 124),Z2147,Z2147⟩,⟨(R u57 Z2956 57),Z7096,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z608,Z4510,Z608,Z608⟩,⟨(R u123 Z1387 123),(R (R Z5379 u106 106) u124 124),(R u123 Z1387 123),(R u123 Z1387 123)⟩,⟨Z2360,(R Z6761 u111 111),Z2360,Z2360⟩,⟨Z3422,Z7220,Z3422,Z3422⟩⟩,⟨⟨Z780,(R (R (R Z4813 u32 32) u78 78) u96 96),Z780,Z780⟩,⟨Z1590,Z5558,Z1590,Z1590⟩,⟨Z2585,Z6864,Z2585,Z2585⟩,⟨Z3671,Z7353,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3884,Z7544,(R u68 Z170 68)⟩,⟨Z1082,(R Z4977 u79 79),Z1082,Z1082⟩,⟨Z1946,Z5685,Z1946,Z1946⟩,⟨(R u53 Z2810 53),Z6997,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4311,Z7744,(R (R Z436 u89 89) u105 105)⟩,⟨Z1218,Z5144,Z1218,Z1218⟩,⟨(R u123 Z2223 123),Z6513,(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7124,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z658,Z4592,Z658,Z658⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5421 u106 106),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2402,Z6788,Z2402,Z2402⟩,⟨Z3469,(R Z7251 u104 104),Z3469,Z3469⟩⟩,⟨⟨Z871,(R (R (R Z4837 u32 32) u78 78) u96 96),Z871,Z871⟩,⟨Z1718,(R (R (R Z5598 u32 32) u96 96) u106 106),Z1718,Z1718⟩,⟨Z2658,Z6890,Z2658,Z2658⟩,⟨Z3712,(R (R Z7385 u104 104) u111 111),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,Z7430,(R u65 Z26 65)⟩,⟨Z964,(R Z4868 u78 78),Z964,Z964⟩,⟨Z1814,(R (R Z5619 u32 32) u96 96),Z1814,Z1814⟩,⟨(R u53 Z2721 53),Z6919,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z248,(R (R (R Z4069 u32 32) u79 79) u96 96),(R Z7646 u104 104),Z248⟩,⟨Z1121,(R (R Z5009 u79 79) u124 124),Z1121,Z1121⟩,⟨Z1986,(R Z5757 u106 106),Z1986,Z1986⟩,⟨(R u64 Z2876 64),Z7043,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4441 u32 32) u96 96),(R Z7797 u104 104),(R Z541 u79 79)⟩,⟨Z1305,(R (R Z5243 u32 32) u96 96),Z1305,Z1305⟩,⟨(R Z2290 u106 106),(R Z6728 u111 111),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u64 Z3270 64),(R Z7161 u104 104),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z707,Z4719,Z707,Z707⟩,⟨Z1506,Z5480,Z1506,Z1506⟩,⟨Z2426,Z6825,Z2426,Z2426⟩,⟨Z3550,Z7296,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3806,Z7457,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1002 68),(R (R Z4902 u78 78) u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1854 68),(R (R (R Z5635 u32 32) u96 96) u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2744 117),Z6944,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z330,Z4143,Z7695,Z330⟩,⟨Z1158,(R (R Z5033 u79 79) u124 124),Z1158,Z1158⟩,⟨Z2038,Z5792,Z2038,Z2038⟩,⟨(R u57 Z2927 57),Z7070,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4465 u32 32) u96 96),Z7844,(R u68 Z580 68)⟩,⟨Z1347,(R (R Z5346 u32 32) u96 96),Z1347,Z1347⟩,⟨(R (R (R Z2347 u105 105) u111 111) u125 125),Z6749,(R (R (R Z2347 u105 105) u111 111) u125 125),(R (R (R Z2347 u105 105) u111 111) u125 125)⟩,⟨Z3352,Z7189,Z3352,Z3352⟩⟩,⟨⟨Z723,(R (R Z4750 u78 78) u79 79),Z723,Z723⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5520 u32 32) u96 96),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2493,Z6844,Z2493,Z2493⟩,⟨Z3591,(R Z7337 u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3868,(R Z7486 u111 111),(R u4 Z157 4)⟩,⟨(R u53 Z1043 53),(R Z4955 u79 79),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1909 117),(R (R (R Z5651 u32 32) u96 96) u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2782 117),Z6982,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4242 u124 124),(R Z7719 u104 104),(R u68 Z366 68)⟩,⟨Z1180,(R (R Z5116 u32 32) u96 96),Z1180,Z1180⟩,⟨Z2157,Z5859,Z2157,Z2157⟩,⟨(R u123 (R u121 Z3039 121) 123),Z7107,(R u123 (R u121 Z3039 121) 123),(R u123 (R u121 Z3039 121) 123)⟩⟩,⟨⟨Z644,Z4524,Z644,Z644⟩,⟨Z1403,Z5388,Z1403,Z1403⟩,⟨Z2366,Z6769,Z2366,Z2366⟩,⟨Z3428,(R Z7232 u104 104),Z3428,Z3428⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4825 u78 78),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R (R Z1600 u79 79) u96 96),Z5570,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2605,(R Z6870 u104 104),Z2605,Z2605⟩,⟨Z3682,(R Z7359 u111 111),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z3984 u78 78),Z7578,(R u68 Z174 68)⟩,⟨Z1093,(R (R (R (R Z4981 u32 32) u79 79) u96 96) u106 106),Z1093,Z1093⟩,⟨Z1955,Z5707,Z1955,Z1955⟩,⟨(R u53 Z2820 53),Z7004,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z453,(R Z4358 u124 124),Z7750,Z453⟩,⟨(R Z1230 u96 96),Z5168,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R (R Z2237 u105 105) u111 111),Z6581,(R (R Z2237 u105 105) u111 111),(R (R Z2237 u105 105) u111 111)⟩,⟨Z3204,(R Z7131 u104 104),Z3204,Z3204⟩⟩,⟨⟨Z662,(R Z4610 u124 124),Z662,Z662⟩,⟨Z1459,(R (R Z5431 u32 32) u96 96),Z1459,Z1459⟩,⟨Z2406,Z6794,Z2406,Z2406⟩,⟨Z3489,Z7258,Z3489,Z3489⟩⟩,⟨⟨Z885,(R Z4845 u78 78),Z885,Z885⟩,⟨Z1729,(R (R Z5602 u32 32) u96 96),Z1729,Z1729⟩,⟨Z2668,Z6896,Z2668,Z2668⟩,⟨Z3718,(R Z7392 u111 111),Z3718,Z3718⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30594 ok30594)
