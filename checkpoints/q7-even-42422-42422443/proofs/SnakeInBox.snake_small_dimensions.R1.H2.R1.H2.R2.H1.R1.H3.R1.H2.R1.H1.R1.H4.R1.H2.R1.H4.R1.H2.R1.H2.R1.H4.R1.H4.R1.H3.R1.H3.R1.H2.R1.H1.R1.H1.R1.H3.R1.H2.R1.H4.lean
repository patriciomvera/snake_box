import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s34379 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293463) (lf 90117) (lf 90117)) (node (lf 88859811120685952352403462) (lf 981879282807193644) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926090784102505085681668) (lf 1022399588314824718) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407277777063) (lf 7674638252865355120666) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 13624254603) (lf 3260743) (lf 13624254603) (lf 13624254603)) (node (lf 103915728511141) (lf 119858981978166) (lf 103915728511141) (lf 103915728511141)) (node (lf 1679437) (lf 1044959919126413348) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 7674692301558441803812) (lf 1941613) (lf 1941613))) (node (node (lf 14295670937) (lf 3187075) (lf 14295670937) (lf 14295670937)) (node (lf 12550824099) (lf 15435874382) (lf 12550824099) (lf 12550824099)) (node (lf 14564368595) (lf 1022439174357893188) (lf 14564368595) (lf 14564368595)) (node (lf 811091) (lf 1153029269363392572) (lf 811091) (lf 811091))) (node (node (lf 10805797007) (lf 983047) (lf 10805797007) (lf 10805797007)) (node (lf 101717040857240) (lf 9298194953222417596492) (lf 101717040857240) (lf 101717040857240)) (node (lf 745557) (lf 6124994650483552600078) (lf 745557) (lf 745557)) (lf 2056379))) (node (node (node (lf 1335435) (lf 3162407) (lf 1335435) (lf 1335435)) (node (lf 3825541159) (lf 125356003328046) (lf 3825541159) (lf 3825541159)) (node (lf 1026937276964864197) (lf 1022405086409916438) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 66527500755017) (lf 6789149504627947126816) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 13758734477) (lf 3277145) (lf 13758734477) (lf 13758734477)) (node (lf 34637904994319) (lf 8486484158687564480566) (lf 34637904994319) (lf 34637904994319)) (node (lf 1062962225558880396) (lf 1022420481317765168) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15906676941) (lf 1153024869840420902) (lf 15906676941) (lf 15906676941))) (node (node (lf 3825410071) (lf 126452897726469) (lf 3825410071) (lf 3825410071)) (node (lf 12685090997) (lf 131955757547606) (lf 12685090997) (lf 12685090997)) (node (lf 122610110882003) (lf 140754334384208) (lf 122610110882003) (lf 122610110882003)) (node (lf 1728691) (lf 1153040264614051902) (lf 1728691) (lf 1728691))) (node (node (lf 14966513807) (lf 126452897726542) (lf 14966513807) (lf 14966513807)) (node (lf 9224227824150619963546) (lf 9298122900026426048596) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8523604047) (lf 1153024868229808142) (lf 8523604047) (lf 8523604047)) (lf 115457101795695841518534718))) (node (node (node (lf 1368199) (lf 3309873) (lf 1368199) (lf 1368199)) (node (lf 15637815465) (lf 8855464071760653877294) (lf 15637815465) (lf 15637815465)) (node (lf 1035945575395639430) (lf 1022408385213284378) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132506789388457) (lf 7674692299359418548256) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 3288473613) (lf 3178857) (lf 3288473613) (lf 3288473613)) (node (lf 8781442908838841073806) (lf 12483231802) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 7583965261) (lf 1022425979412856888) (lf 7583965261) (lf 7583965261)) (node (lf 17114734831) (lf 1153025970023153712) (lf 17114734831) (lf 17114734831))) (node (node (lf 50031738707987) (lf 837768495797583924) (lf 50031738707987) (lf 50031738707987)) (node (lf 101717107957927) (lf 15436021862) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061571222) (lf 8559964867118130970636) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443547829) (lf 8191327260602071187536) (lf 16443547829) (lf 16443547829))) (node (node (lf 11476967587) (lf 1135033558995271782) (lf 11476967587) (lf 11476967587)) (node (lf 16980091061) (lf 9298185953719744233562) (lf 16980091061) (lf 16980091061)) (node (lf 729169) (lf 7674566193072293806102) (lf 729169) (lf 729169)) (lf 17249059056))) (node (node (node (lf 1384583) (lf 3391803) (lf 1384583) (lf 1384583)) (node (lf 6862972516324592599178) (lf 139650057355316) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027399365) (lf 1022439171941974048) (lf 14027399365) (lf 14027399365)) (node (lf 109412288176133264657432618) (lf 8191327234213792120864) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1204243) (lf 3482023) (lf 1204243) (lf 1204243)) (node (lf 1080961229026328744) (lf 9298185936127558189114) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 6107586627) (lf 1022435875286089788) (lf 6107586627) (lf 6107586627)) (node (lf 141303419314385) (lf 7674701319752812838968) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14698111123) (lf 1144014369970962486) (lf 14698111123) (lf 14698111123)) (node (lf 9076626847213796245654) (lf 8412670172889455689804) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 977398781112287384) (lf 7674674273965792755724) (lf 977398781112287384) (lf 977398781112287384)) (lf 16577781975)) (node (node (lf 125906229436579) (lf 11543363628) (lf 125906229436579) (lf 125906229436579)) (node (lf 12819292335) (lf 1022405085738827788) (lf 12819292335) (lf 12819292335)) (node (lf 107598678076773038304280612) (lf 8560136009401529499670) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3178765)))) (node (node (node (node (lf 155659) (lf 3244315) (lf 155659) (lf 155659)) (node (lf 100617059360931) (lf 9298140892434703007788) (lf 100617059360931) (lf 100617059360931)) (node (lf 97926681115943860034904068) (lf 1022413881966198798) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 135805189808295) (lf 1153024869035114522) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7453250302387237781643) (lf 3359055) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304812916909) (lf 12214796342) (lf 130304812916909) (lf 130304812916909)) (node (lf 5436448781) (lf 1022418281623388198) (lf 5436448781) (lf 5436448781)) (node (lf 7584194605) (lf 1153030367264423972) (lf 7584194605) (lf 7584194605))) (node (node (lf 10256632912558071889926) (lf 3416479) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 33538930286629) (lf 17046683726) (lf 33538930286629) (lf 33538930286629)) (node (lf 16443449557) (lf 1022435875957178438) (lf 16443449557) (lf 16443449557)) (node (lf 2023669) (lf 7969930291925018607676) (lf 2023669) (lf 2023669))) (node (node (lf 12819112087) (lf 16912539772) (lf 12819112087) (lf 12819112087)) (node (lf 1531963) (lf 1135023662652096590) (lf 1531963) (lf 1531963)) (node (lf 8389353557) (lf 1153006176531857422) (lf 8389353557) (lf 8389353557)) (lf 141304224719037))) (node (node (node (lf 1597603) (lf 3309863) (lf 1597603) (lf 1597603)) (node (lf 7046766629) (lf 138550143057966) (lf 7046766629) (lf 7046766629)) (node (lf 56630151012419) (lf 1022418280549646358) (lf 56630151012419) (lf 56630151012419)) (node (lf 62129454227497) (lf 6789194540624220913696) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 9961448974183116652550) (lf 3318163) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 97318524510375) (lf 1026920778652483638) (lf 97318524510375) (lf 97318524510375)) (node (lf 44535523106831) (lf 1022431476434206768) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906480301) (lf 8191291208715307974694) (lf 15906480301) (lf 15906480301))) (node (node (lf 5973155865) (lf 11543085063) (lf 5973155865) (lf 5973155865)) (node (lf 16443154597) (lf 125358956118106) (lf 16443154597) (lf 16443154597)) (node (lf 135804653084887) (lf 140751984681048) (lf 135804653084887) (lf 135804653084887)) (node (lf 8121131109) (lf 8560226106682844512324) (lf 8121131109) (lf 8121131109))) (node (node (lf 999887088542466190) (lf 963886877550231636) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 33539064504365) (lf 9298140914424935563348) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825364418639) (lf 8560226076996030562318) (lf 69825364418639) (lf 69825364418639)) (lf 141304358887615))) (node (node (node (lf 335879) (lf 3473717) (lf 335879) (lf 335879)) (node (lf 3154485291) (lf 102266661453876) (lf 3154485291) (lf 3154485291)) (node (lf 5973286983) (lf 1022435873004388378) (lf 5973286983) (lf 5973286983)) (node (lf 1049465172316979368) (lf 8560145022098342395936) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5436219409) (lf 3309929) (lf 5436219409) (lf 5436219409)) (node (lf 1450033) (lf 8855355991966666555450) (lf 1450033) (lf 1450033)) (node (lf 132505178579145) (lf 972878682836893752) (lf 132505178579145) (lf 132505178579145)) (node (lf 17114718383) (lf 8191291214212866113584) (lf 17114718383) (lf 17114718383))) (node (node (lf 1270064576834265106) (lf 963869285364187188) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 135802505339063) (lf 138554572243056) (lf 135802505339063) (lf 135802505339063)) (node (lf 1777753) (lf 7674566187574735667212) (lf 1777753) (lf 1777753)) (node (lf 8121147495) (lf 1153043564356943952) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013887651) (lf 9371729710346070769708) (lf 12013887651) (lf 12013887651)) (node (lf 34638576148527) (lf 1144034160576233562) (lf 34638576148527) (lf 34638576148527)) (node (lf 1585318751787155488) (lf 8560027923010472411158) (lf 1585318751787155488) (lf 1585318751787155488)) (lf 3260675))) (node (node (node (lf 1646737) (lf 3162431) (lf 1646737) (lf 1646737)) (node (lf 33538124898341) (lf 8412634130898297126964) (lf 33538124898341) (lf 33538124898341)) (node (lf 15638077641) (lf 1022408385884373028) (lf 15638077641) (lf 15638077641)) (node (lf 1941707) (lf 1153043561135718432) (lf 1941707) (lf 1941707))) (node (node (lf 1466515) (lf 3424627) (lf 1466515) (lf 1466515)) (node (lf 1080961228892078224) (lf 117661435084876) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14295916739) (lf 1044959920737026108) (lf 14295916739) (lf 14295916739)) (node (lf 9445818464107210014928) (lf 1153029269094957112) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1319067) (lf 13691314252) (lf 1319067) (lf 1319067)) (node (lf 66524279136309) (lf 963882478497087564) (lf 66524279136309) (lf 66524279136309)) (node (lf 119311240331416) (lf 8560136003903971360780) (lf 119311240331416) (lf 119311240331416)) (lf 66527500640313)) (node (node (lf 1026915284316102818) (lf 125355869110316) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1144019321196298414) (lf 1022418279878557708) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 134705812644005) (lf 1153029266813255702) (lf 134705812644005) (lf 134705812644005)) (lf 3293453)))) (node (node (node (node (lf 548883) (lf 3244321) (lf 548883) (lf 548883)) (node (lf 6715398561535624495238) (lf 98967723868206) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 117111747322053) (lf 1022424877082640398) (lf 117111747322053) (lf 117111747322053)) (node (lf 9076843046387410583718) (lf 8191291202118238208026) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 81000834017446539126980612) (lf 3490127) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707655931444491223180) (lf 918834387595395126) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724082829) (lf 1022424878693253158) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389501005) (lf 1153049058962374692) (lf 8389501005) (lf 8389501005))) (node (node (lf 10256777044238822162438) (lf 3383707) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 11363716797751741530148) (lf 126458065109076) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 52232775721031) (lf 140752723689542) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007219) (lf 1153040264479834172) (lf 2007219) (lf 2007219))) (node (node (lf 14966841505) (lf 112159246368844) (lf 14966841505) (lf 14966841505)) (node (lf 94905178124558541550665754) (lf 1026940568519524430) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1024077) (lf 1153009475066789902) (lf 1024077) (lf 1024077)) (lf 1153060609606975676))) (node (node (node (lf 565253) (lf 3440941) (lf 565253) (lf 565253)) (node (lf 11342766245) (lf 8855355985369596788782) (lf 11342766245) (lf 11342766245)) (node (lf 98531217821732469624815622) (lf 1022431474689376278) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642281) (lf 8191147090228696973344) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11745222795) (lf 3375461) (lf 11745222795) (lf 11745222795)) (node (lf 97318524477583) (lf 112162668904506) (lf 97318524477583) (lf 97318524477583)) (node (lf 100949364644900102929465414) (lf 140749300326448) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584210991) (lf 1153049059096592422) (lf 7584210991) (lf 7584210991))) (node (node (lf 14563877015) (lf 94566053412871) (lf 14563877015) (lf 14563877015)) (node (lf 34638441930791) (lf 138553095848026) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804250415255) (lf 140752723886174) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389566549) (lf 1153049061109858372) (lf 8389566549) (lf 8389566549))) (node (node (lf 999903581216882830) (lf 1026938371845161046) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 103916399665325) (lf 1144030862041350228) (lf 103916399665325) (lf 103916399665325)) (node (lf 17114587351) (lf 8560289127390813863950) (lf 17114587351) (lf 17114587351)) (lf 9445881521099734106302))) (node (node (node (lf 335889) (lf 3473719) (lf 335889) (lf 335889)) (node (lf 11611234467) (lf 116560312827956) (lf 11611234467) (lf 11611234467)) (node (lf 7047028805) (lf 1022418281220735008) (lf 7047028805) (lf 7047028805)) (node (lf 893027) (lf 8560172043696106668064) (lf 893027) (lf 893027))) (node (node (lf 14026940559) (lf 3441003) (lf 14026940559) (lf 14026940559)) (node (lf 11216124826914660876304) (lf 1135009369000886330) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1080978823225868432) (lf 140754334187576) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 13577312605488510992464) (lf 1153040263674527792) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1532059) (lf 1144013270459334708) (lf 1532059) (lf 1532059)) (node (lf 105015642841239) (lf 139654889193596) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526426882073) (lf 7674584201973245181964) (lf 66526426882073) (lf 66526426882073)) (node (lf 8523800663) (lf 1153049062452035672) (lf 8523800663) (lf 8523800663))) (node (node (lf 55528894341157) (lf 7822230229749414133804) (lf 55528894341157) (lf 55528894341157)) (node (lf 1432179320012849198) (lf 1135032458745413732) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 811043) (lf 6789194535126662774806) (lf 811043) (lf 811043)) (lf 3514795))) (node (node (node (lf 900812294652559494) (lf 3178821) (lf 900812294652559494) (lf 900812294652559494)) (node (lf 33538124849165) (lf 981883680853704756) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107537483) (lf 1022420480512458788) (lf 6107537483) (lf 6107537483)) (node (lf 1958091) (lf 7674638258362913259556) (lf 1958091) (lf 1958091))) (node (node (lf 14161207443) (lf 3252619) (lf 14161207443) (lf 14161207443)) (node (lf 3959873587) (lf 131955086458956) (lf 3959873587) (lf 3959873587)) (node (lf 14430134419) (lf 1022425979815510078) (lf 14430134419) (lf 14430134419)) (node (lf 9445818464106941382832) (lf 8560226100085774745656) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1548443) (lf 14362001415) (lf 1548443) (lf 1548443)) (node (lf 11511308765289750364184) (lf 9298140910026889052236) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 6107521051) (lf 8560172032700990390284) (lf 6107521051) (lf 6107521051)) (lf 113643491687329514818043960)) (node (node (lf 1368103) (lf 138550008840236) (lf 1368103) (lf 1368103)) (node (lf 13624713411) (lf 1022424876948422668) (lf 13624713411) (lf 13624713411)) (node (lf 9003056068993060733092) (lf 8191291199919214952470) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3244303)))) (node (node (node (node (lf 1204359) (lf 3195173) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 11677581358) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 954875284611965122) (lf 1044959917650018318) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 66527500755045) (lf 1153043560733065242) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 13758472331) (lf 3424599) (lf 13758472331) (lf 13758472331)) (node (lf 1433647) (lf 1144014369366589494) (lf 1433647) (lf 1433647)) (node (lf 1062963875027697860) (lf 1044959919260631078) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16980517101) (lf 7674674288259443916838) (lf 16980517101) (lf 16980517101))) (node (node (lf 14429905047) (lf 3506559) (lf 14429905047) (lf 14429905047)) (node (lf 101716973740197) (lf 139652204838996) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038939215151174) (lf 1044959922079203408) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056419) (lf 1153030369009254462) (lf 2056419) (lf 2056419))) (node (node (lf 12819062927) (lf 1135019265344110668) (lf 12819062927) (lf 12819062927)) (node (lf 105016045559987) (lf 125352379449422) (lf 105016045559987) (lf 105016045559987)) (node (lf 6376087631) (lf 7674638246268285353998) (lf 6376087631) (lf 6376087631)) (lf 14093884496544902529118))) (node (node (node (lf 319495) (lf 3440943) (lf 319495) (lf 319495)) (node (lf 11879653541) (lf 8043735274921919152174) (lf 11879653541) (lf 11879653541)) (node (lf 963880284776317062) (lf 140752723296278) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 128108608659625) (lf 7674674284960909033504) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 2214731791) (lf 3359079) (lf 2214731791) (lf 2214731791)) (node (lf 131403519221903) (lf 119859250413626) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535523156041) (lf 846777891659677752) (lf 44535523156041) (lf 44535523156041)) (node (lf 8523735119) (lf 8191201142220318539824) (lf 8523735119) (lf 8523735119))) (node (node (lf 12416458905) (lf 95666571952174) (lf 12416458905) (lf 12416458905)) (node (lf 93696104730989123407855654) (lf 15301804132) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804653068439) (lf 5903597691702104670220) (lf 135804653068439) (lf 135804653068439)) (node (lf 16980549861) (lf 8191327255104513048646) (lf 16980549861) (lf 16980549861))) (node (node (lf 1319057) (lf 1135026961925505114) (lf 1319057) (lf 1319057)) (node (lf 139100906021037) (lf 1026938370838528086) (lf 139100906021037) (lf 139100906021037)) (node (lf 778273) (lf 6125039690877872898070) (lf 778273) (lf 778273)) (lf 141304359002353))) (node (node (node (lf 598057) (lf 3277113) (lf 598057) (lf 598057)) (node (lf 12550791339) (lf 126455917625396) (lf 12550791339) (lf 12550791339)) (node (lf 13490512069) (lf 1022424878290599968) (lf 13490512069) (lf 13490512069)) (node (lf 909355) (lf 7969930276531855818784) (lf 909355) (lf 909355))) (node (node (lf 11879587985) (lf 3375473) (lf 11879587985) (lf 11879587985)) (node (lf 132503030849681) (lf 954865383637680186) (lf 132503030849681) (lf 132503030849681)) (node (lf 1728595) (lf 891816086956720188) (lf 1728595) (lf 1728595)) (node (lf 141303419363537) (lf 7674692312553558081592) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12550627467) (lf 981884783385329718) (lf 12550627467) (lf 12550627467)) (node (lf 135801968320663) (lf 112158239735884) (lf 135801968320663) (lf 135801968320663)) (node (lf 103972048106303450790821912) (lf 7674638245168773726220) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 7986667575)) (node (node (lf 95119098552483) (lf 9371765739143089799212) (lf 95119098552483) (lf 95119098552483)) (node (lf 140200551866551) (lf 138001326563388) (lf 140200551866551) (lf 140200551866551)) (node (lf 1859747) (lf 7674674279463350894614) (lf 1859747) (lf 1859747)) (lf 3227913))) (node (node (node (lf 1812062219) (lf 3342661) (lf 1812062219) (lf 1812062219)) (node (lf 90673421238057828838834188) (lf 112162400469046) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13758980235) (lf 1022431475628900388) (lf 13758980235) (lf 13758980235)) (node (lf 2056395) (lf 7674674287159932289060) (lf 2056395) (lf 2056395))) (node (node (lf 1745043) (lf 3449251) (lf 1745043) (lf 1745043)) (node (lf 12148170899) (lf 14227767374) (lf 12148170899) (lf 12148170899)) (node (lf 1744981) (lf 1044959920871243838) (lf 1744981) (lf 1744981)) (node (lf 958515) (lf 1153049060304551992) (lf 958515) (lf 958515))) (node (node (lf 12684894349) (lf 15301927012) (lf 12684894349) (lf 12684894349)) (node (lf 101717107974313) (lf 1026932873280389196) (lf 101717107974313) (lf 101717107974313)) (node (lf 1126021967331868826) (lf 1153040261258608652) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 1007675)) (node (node (lf 88858040197222780681601030) (lf 8486421102795223040044) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14161633475) (lf 1022439170599796748) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798918) (lf 1153043560464629782) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3162391))))) (node (node (node (node (node (lf 155653) (lf 3326231) (lf 155653) (lf 155653)) (node (lf 100616656707747) (lf 8043735273822407524396) (lf 100616656707747) (lf 100616656707747)) (node (lf 97926681079912863791333380) (lf 1022405085873045518) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805324288167) (lf 1153018271965249562) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 10403045515) (lf 3293511) (lf 10403045515) (lf 10403045515)) (node (lf 97318390243469) (lf 125356540198966) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388921869) (lf 140752723410980) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584194661) (lf 7969840206738331500580) (lf 7584194661) (lf 7584194661))) (node (node (lf 1745077) (lf 3219847) (lf 1745077) (lf 1745077)) (node (lf 12550824083) (lf 16107044942) (lf 12550824083) (lf 12550824083)) (node (lf 14295916741) (lf 1044959921273897028) (lf 14295916741) (lf 14295916741)) (node (lf 811059) (lf 8191246184813662093372) (lf 811059) (lf 811059))) (node (node (lf 12819112091) (lf 1106040) (lf 12819112091) (lf 12819112091)) (node (lf 833265998702641304) (lf 9298239989218691383372) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 745549) (lf 7305586271203111387150) (lf 745549) (lf 745549)) (lf 2072701))) (node (node (node (lf 1597579) (lf 3211559) (lf 1597579) (lf 1597579)) (node (lf 7046766631) (lf 126455514972206) (lf 7046766631) (lf 7046766631)) (node (lf 1630279) (lf 1022407285433204758) (lf 1630279) (lf 1630279)) (node (lf 66527500754985) (lf 7010510433512864399392) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 918828891648401546) (lf 3391835) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 25841409253391) (lf 9298140897932261146678) (lf 25841409253391) (lf 25841409253391)) (node (lf 1062963875027648652) (lf 1022421580829409328) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 15906676909) (lf 7674701309857208188966) (lf 15906676909) (lf 15906676909))) (node (node (lf 5972893719) (lf 783720902222528556) (lf 5972893719) (lf 5972893719)) (node (lf 12416622757) (lf 14362280022) (lf 12416622757) (lf 12416622757)) (node (lf 119311441748167) (lf 999917871176597592) (lf 119311441748167) (lf 119311441748167)) (node (lf 9224480056518695862450) (lf 1153043563148984382) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14966841495) (lf 9060679758) (lf 14966841495) (lf 14966841495)) (node (lf 9224218816401005428890) (lf 8412697198885266473044) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 52232909938767) (lf 1153025967741452302) (lf 52232909938767) (lf 52232909938767)) (lf 141304358953183))) (node (node (node (lf 1630343) (lf 3375413) (lf 1630343) (lf 1630343)) (node (lf 15637881001) (lf 8855473078959908634670) (lf 15637881001) (lf 15637881001)) (node (lf 1646665) (lf 1022413882771505178) (lf 1646665) (lf 1646665)) (node (lf 1080992019110461640) (lf 7969840204539308245024) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 5435957261) (lf 3211625) (lf 5435957261) (lf 5435957261)) (node (lf 8781505959783715651726) (lf 138550948364346) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 7583965257) (lf 1022431476971077688) (lf 7583965257) (lf 7583965257)) (node (lf 16175194287) (lf 7674728336952530599984) (lf 16175194287) (lf 16175194287))) (node (node (lf 50031738707979) (lf 12080021511) (lf 50031738707979) (lf 50031738707979)) (node (lf 101717107957911) (lf 138553901154406) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076770979996205891734) (lf 1153003977374351372) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16443416757) (lf 8560262142076933308496) (lf 16443416757) (lf 16443416757))) (node (node (lf 12013838499) (lf 1144052852877934716) (lf 12013838499) (lf 12013838499)) (node (lf 16980091053) (lf 9298194960918998990938) (lf 16980091053) (lf 16980091053)) (node (lf 729121) (lf 7969714098252183502870) (lf 729121) (lf 729121)) (lf 17249042672))) (node (node (node (lf 1646727) (lf 3440955) (lf 1646727) (lf 1646727)) (node (lf 1417261) (lf 918833285265195060) (lf 1417261) (lf 1417261)) (node (lf 14564270277) (lf 1044959918857977888) (lf 14564270277) (lf 14564270277)) (node (lf 1958125) (lf 8560262115688654241824) (lf 1958125) (lf 1958125))) (node (node (lf 1812127763) (lf 3539313) (lf 1812127763) (lf 1812127763)) (node (lf 8855234388183685070992) (lf 9372080998813587701818) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 6107586579) (lf 999902478013808700) (lf 6107586579) (lf 6107586579)) (node (lf 141303419314353) (lf 8191210153817619808312) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12550627467) (lf 12482723845) (lf 12550627467) (lf 12550627467)) (node (lf 9076653869361651826838) (lf 8486457149184428113996) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311374647448) (lf 1153022669072302092) (lf 119311374647448) (lf 119311374647448)) (lf 16577781943)) (node (node (lf 125905692598437) (lf 116559775957036) (lf 125905692598437) (lf 125905692598437)) (node (lf 140200551833775) (lf 1022407284762116108) (lf 140200551833775) (lf 140200551833775)) (node (lf 107598678076771388835266596) (lf 1153024868766679062) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3195149)))) (node (node (node (node (lf 286731) (lf 3277083) (lf 286731) (lf 286731)) (node (lf 127005338427555) (lf 9298194935630231552044) (lf 127005338427555) (lf 127005338427555)) (node (lf 117111747289283) (lf 1022418280012775438) (lf 117111747289283) (lf 117111747289283)) (node (lf 9076870068535266394310) (lf 1153025968546758682) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1155085) (lf 3408207) (lf 1155085) (lf 1155085)) (node (lf 103915460010125) (lf 138550679928886) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928820162573) (lf 846767996055027750) (lf 59928820162573) (lf 59928820162573)) (node (lf 8389501029) (lf 8560226089090658467876) (lf 8389501029) (lf 8389501029))) (node (node (lf 10256777027746147745798) (lf 3441021) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 11363464596172608782372) (lf 117661971955796) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 16443416773) (lf 1022439174492110918) (lf 16443416773) (lf 16443416773)) (node (lf 2056437) (lf 8560226102284798001212) (lf 2056437) (lf 2056437))) (node (node (lf 14966595735) (lf 17046683653) (lf 14966595735) (lf 14966595735)) (node (lf 34638710399003) (lf 981902372551442510) (lf 34638710399003) (lf 34638710399003)) (node (lf 8389353549) (lf 6493974567954688507918) (lf 8389353549) (lf 8389353549)) (lf 141304224653501))) (node (node (node (lf 873787397950750854) (lf 3326247) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 3825606697) (lf 139649654702126) (lf 3825606697) (lf 3825606697)) (node (lf 56630687948871) (lf 846759199962005526) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500738633) (lf 7231916398394055458848) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 9961593089371192508422) (lf 3440993) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 105015240155307) (lf 1035927977907241014) (lf 105015240155307) (lf 105015240155307)) (node (lf 52232238784527) (lf 1022435874480783408) (lf 52232238784527) (lf 52232238784527)) (node (lf 7584211047) (lf 8560226090190170095654) (lf 7584211047) (lf 7584211047))) (node (node (lf 1253527) (lf 11543830572) (lf 1253527) (lf 1253527)) (node (lf 9002857885867424759972) (lf 126458467762266) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610110881943) (lf 140752723837016) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121131093) (lf 1153035866970128452) (lf 8121131093) (lf 8121131093))) (node (node (lf 999903581619568790) (lf 116557293224020) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 68723570860085) (lf 9298185950421209350228) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202699612375) (lf 1153035863346249742) (lf 140202699612375) (lf 140202699612375)) (lf 141304358756543))) (node (node (node (lf 598023) (lf 3522869) (lf 598023) (lf 598023)) (node (lf 3959791659) (lf 7822257255745224917044) (lf 3959791659) (lf 3959791659)) (node (lf 7047028807) (lf 1022407286104293408) (lf 7047028807) (lf 7047028807)) (node (lf 1080992019110232232) (lf 1153025968949411872) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 9731956877) (lf 3342697) (lf 9731956877) (lf 9731956877)) (node (lf 62125695688749) (lf 9298077849736501100602) (lf 62125695688749) (lf 62125695688749)) (node (lf 132505178579089) (lf 1044959920468590648) (lf 132505178579089) (lf 132505178579089)) (node (lf 1144046262788341934) (lf 8560226095687728234544) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1270064576834265098) (lf 981883683873701940) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 101717107859607) (lf 139654083887216) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973401685) (lf 8560009903114404757516) (lf 5973401685) (lf 5973401685)) (node (lf 8121147479) (lf 1153049061915164752) (lf 8121147479) (lf 8121147479))) (node (node (lf 8338730055520019054755) (lf 6715425585324827770924) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 69823216705591) (lf 9372081016405773746266) (lf 69823216705591) (lf 69823216705591)) (node (lf 827491) (lf 7305658333195195957270) (lf 827491) (lf 827491)) (lf 3293443))) (node (node (node (lf 1384601) (lf 3309887) (lf 1384601) (lf 1384601)) (node (lf 33538393350181) (lf 8486421107193269551156) (lf 33538393350181) (lf 33538393350181)) (node (lf 15638143177) (lf 1022413883442593828) (lf 15638143177) (lf 15638143177)) (node (lf 1941675) (lf 1153049058693939232) (lf 1941675) (lf 1941675))) (node (node (lf 1728659) (lf 3473779) (lf 1728659) (lf 1728659)) (node (lf 1466419) (lf 119860458373196) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 140750105632828) (lf 14295916691) (lf 14295916691)) (node (lf 9445818464107210014896) (lf 8191246182614638837816) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10805797005) (lf 1105998) (lf 10805797005) (lf 10805797005)) (node (lf 66524279119913) (lf 8412697194487219961932) (lf 66524279119913) (lf 66524279119913)) (node (lf 1794139) (lf 1153024868095590412) (lf 1794139) (lf 1794139)) (lf 13872496543863466164312)) (node (node (lf 1026919682362613922) (lf 126455380754476) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1597507) (lf 846753702403866636) (lf 1597507) (lf 1597507)) (node (lf 128108474179749) (lf 7674737329858134196246) (lf 128108474179749) (lf 128108474179749)) (lf 3326221)))) (node (node (node (node (lf 548899) (lf 3277089) (lf 548899) (lf 548899)) (node (lf 8486285992611741450374) (lf 100067235512366) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125907840344261) (lf 1022425976594284558) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870067985174806694) (lf 1153035864151556122) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9887797121270128132100) (lf 3178833) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8707709976289488486540) (lf 9298077847537477845046) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306155323589) (lf 1022425978204897318) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389500973) (lf 6789194543922755797030) (lf 8389500973) (lf 8389500973))) (node (node (lf 12282175639) (lf 3408255) (lf 12282175639) (lf 12282175639)) (node (lf 11363716799950764785700) (lf 131955623329876) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 52232775720983) (lf 140754334302278) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023651) (lf 1153043563014766652) (lf 2023651) (lf 2023651))) (node (node (lf 10403111055) (lf 954875280248963148) (lf 10403111055) (lf 10403111055)) (node (lf 94905178124558541550600218) (lf 119854821228622) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8389304397) (lf 8191093037137563779086) (lf 8389304397) (lf 8389304397)) (lf 1153060609606910140))) (node (node (node (lf 1105927) (lf 3457325) (lf 1105927) (lf 1105927)) (node (lf 11879653543) (lf 9298077843139431333934) (lf 11879653543) (lf 11879653543)) (node (lf 98531217821735768226848774) (lf 1022435872735952918) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108807456308923179341512744) (lf 8560081971703559094304) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 783705509597364358) (lf 3391845) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 131403519221927) (lf 12482887738) (lf 131403519221927) (lf 131403519221927)) (node (lf 100949364644900102929465358) (lf 140752723509296) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8523735143) (lf 8560118009296671146032) (lf 8523735143) (lf 8523735143))) (node (node (lf 1319065) (lf 810743599498428462) (lf 1319065) (lf 1319065)) (node (lf 34638441930775) (lf 139652607492186) (lf 34638441930775) (lf 34638441930775)) (node (lf 122609976631447) (lf 140754334498910) (lf 122609976631447) (lf 122609976631447)) (node (lf 8389566517) (lf 8191291226307494019142) (lf 8389566517) (lf 8389566517))) (node (node (lf 1318945) (lf 117656804851798) (lf 1318945) (lf 1318945)) (node (lf 12685107381) (lf 9372081013107238862932) (lf 12685107381) (lf 12685107381)) (node (lf 139652943790294) (lf 1153043559927758862) (lf 139652943790294) (lf 139652943790294)) (lf 9445881521099733975230))) (node (node (node (lf 598033) (lf 3178809) (lf 598033) (lf 598033)) (node (lf 12550774955) (lf 117659824472116) (lf 12550774955) (lf 12550774955)) (node (lf 5973352521) (lf 846764697520144416) (lf 5973352521) (lf 5973352521)) (node (lf 1007725) (lf 7674737335355692335136) (lf 1007725) (lf 1007725))) (node (node (lf 10805715085) (lf 3457387) (lf 10805715085) (lf 10805715085)) (node (lf 97318524526737) (lf 1144016568389845050) (lf 97318524526737) (lf 97318524526737)) (node (lf 131955422757008) (lf 855787289937690684) (lf 131955422757008) (lf 131955422757008)) (node (lf 13577312605488510992432) (lf 8560289146082511536176) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1794203) (lf 12214255621) (lf 1794203) (lf 1794203)) (node (lf 100617327796375) (lf 981896874993238092) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120901717) (lf 8191093036038052151308) (lf 8120901717) (lf 8120901717)) (node (lf 8523800631) (lf 1153049062854688862) (lf 8523800631) (lf 8523800631))) (node (node (lf 88253503491431971867082756) (lf 100067101294636) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1432213954964701238) (lf 1135033558257041510) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 1876195) (lf 7674638250666331865110) (lf 1876195) (lf 1876195)) (lf 3383707))) (node (node (node (lf 1138699) (lf 3195205) (lf 1138699) (lf 1138699)) (node (lf 59927477723173) (lf 954862085102796852) (lf 59927477723173) (lf 59927477723173)) (node (lf 6107553867) (lf 1022421580024102948) (lf 6107553867) (lf 6107553867)) (node (lf 1958059) (lf 8191147092427720228900) (lf 1958059) (lf 1958059))) (node (node (lf 1253523) (lf 3375481) (lf 1253523) (lf 1253523)) (node (lf 12282405043) (lf 13691191372) (lf 12282405043) (lf 12282405043)) (node (lf 14698569923) (lf 1022431477373730878) (lf 14698569923) (lf 14698569923)) (node (lf 9445818463007429755056) (lf 1153035866164822072) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 12684845197) (lf 14362402902) (lf 12684845197) (lf 12684845197)) (node (lf 94300641405253634983526424) (lf 9371927886321861476428) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 104576584825607806998102042) (lf 1153029266142167052) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 1024123)) (node (node (lf 30239724216359) (lf 139649520484396) (lf 30239724216359) (lf 30239724216359)) (node (lf 14161584323) (lf 1022425976460066828) (lf 14161584323) (lf 14161584323)) (node (lf 9003074083391570215076) (lf 8560226081394077073430) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3260687)))) (node (node (node (node (lf 1335431) (lf 3227941) (lf 1335431) (lf 1335431)) (node (lf 1384489) (lf 116559910174766) (lf 1384489) (lf 1384489)) (node (lf 1026932878649893058) (lf 140752723230734) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 66528037642343) (lf 1153049058291286042) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 112711552835723) (lf 3473751) (lf 112711552835723) (lf 112711552835723)) (node (lf 26941189349391) (lf 8486457137089800208438) (lf 26941189349391) (lf 26941189349391)) (node (lf 936861435992506508) (lf 140752723427366) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16175177933) (lf 8560118003799113007142) (lf 16175177933) (lf 16175177933))) (node (node (lf 7896026202252887867526) (lf 3539327) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416622771) (lf 119861129461846) (lf 12416622771) (lf 12416622771)) (node (lf 103367511432038939215151126) (lf 140751447810128) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056403) (lf 8560226103384309628990) (lf 2056403) (lf 2056403))) (node (node (lf 14966546575) (lf 116557292929102) (lf 14966546575) (lf 14966546575)) (node (lf 105015911276699) (lf 138546787582030) (lf 105015911276699) (lf 105015911276699)) (node (lf 8523604059) (lf 8560081961807954444302) (lf 8523604059) (lf 8523604059)) (lf 14093884496544902529086))) (node (node (node (lf 581639) (lf 3457327) (lf 581639) (lf 581639)) (node (lf 12416524453) (lf 9298113871936450363438) (lf 12416524453) (lf 12416524453)) (node (lf 1035937878814244998) (lf 140754333909014) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 132506789404873) (lf 7969822190140798730272) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 3288473615) (lf 3408231) (lf 3288473615) (lf 3288473615)) (node (lf 131403384938639) (lf 125356808634426) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436465229) (lf 855785090914435128) (lf 5436465229) (lf 5436465229)) (node (lf 8523735087) (lf 8560136023695180660784) (lf 8523735087) (lf 8523735087))) (node (node (lf 14563942553) (lf 963865986829303854) (lf 14563942553) (lf 14563942553)) (node (lf 93696104730989123407855638) (lf 138553766936676) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116066455) (lf 6493893502061884063756) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980549845) (lf 1153040265150922822) (lf 16980549845) (lf 16980549845))) (node (node (lf 1335331) (lf 1035953267681312868) (lf 1335331) (lf 1335331)) (node (lf 16980091067) (lf 9298194958719975735382) (lf 16980091067) (lf 16980091067)) (node (lf 6376071249) (lf 6493974572352735019030) (lf 6376071249) (lf 6376071249)) (lf 141304291885296))) (node (node (node (lf 79791760605869320014184452) (lf 3309881) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11745452171) (lf 131953475846196) (lf 11745452171) (lf 11745452171)) (node (lf 14027399367) (lf 1022425977802244128) (lf 14027399367) (lf 14027399367)) (node (lf 811083) (lf 8191291205416773091360) (lf 811083) (lf 811083))) (node (node (lf 14027071633) (lf 3408241) (lf 14027071633) (lf 14027071633)) (node (lf 132503030833321) (lf 963872582892437562) (lf 132503030833321) (lf 132503030833321)) (node (lf 5839167571) (lf 936852083230507068) (lf 5839167571) (lf 5839167571)) (node (lf 132507191877809) (lf 8191201146618365050936) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14698111115) (lf 1026920779659116598) (lf 14698111115) (lf 14698111115)) (node (lf 7010591510958326464662) (lf 1135019264605536332) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441764553) (lf 8191147079233580695564) (lf 119311441764553) (lf 119311441764553)) (lf 17114783975)) (node (node (lf 99517145063587) (lf 102266124582956) (lf 99517145063587) (lf 99517145063587)) (node (lf 12819325103) (lf 1022395190134030348) (lf 12819325103) (lf 12819325103)) (node (lf 1876069) (lf 7969822184643240591382) (lf 1876069) (lf 1876069)) (lf 3260681))) (node (node (node (lf 9597722763) (lf 3162439) (lf 9597722763) (lf 9597722763)) (node (lf 90673421238059478307602444) (lf 12214452278) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14698504387) (lf 972867686110003236) (lf 14698504387) (lf 14698504387)) (node (lf 2056363) (lf 7969822192339821985828) (lf 2056363) (lf 2056363))) (node (node (lf 14295670931) (lf 3473785) (lf 14295670931) (lf 14295670931)) (node (lf 12550856883) (lf 14362001486) (lf 12550856883) (lf 12550856883)) (node (lf 5704933445) (lf 1022425980218163268) (lf 5704933445) (lf 5704933445)) (node (lf 974947) (lf 1153025970828460092) (lf 974947) (lf 974947))) (node (node (lf 1548429) (lf 15435874309) (lf 1548429) (lf 1548429)) (node (lf 101717107974297) (lf 9298185946023162839116) (lf 101717107974297) (lf 101717107974297)) (node (lf 1126021967331803290) (lf 8560289126291302236172) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 2072827)) (node (node (lf 88859811084653856798556166) (lf 918828890037256236) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8338874188302428700867) (lf 1044959917515800588) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798886) (lf 1153049058022850582) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3211543))))) (node (node (node (node (node (lf 90119) (lf 3162395) (lf 90119) (lf 90119)) (node (lf 100617059377319) (lf 9298113870836938735660) (lf 100617059377319) (lf 100617059377319)) (node (lf 97926681115941660810297348) (lf 1022407284896333838) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108608413863) (lf 6936804518712649908250) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11476787339) (lf 3342663) (lf 11476787339) (lf 11476787339)) (node (lf 130304007577765) (lf 126456051843126) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436448837) (lf 140754334023716) (lf 5436448837) (lf 5436448837)) (node (lf 8389533805) (lf 8191201135623248773156) (lf 8389533805) (lf 8389533805))) (node (node (lf 116560313385106) (lf 3375485) (lf 116560313385106) (lf 116560313385106)) (node (lf 6863008549520194945170) (lf 983118) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 134704738771141) (lf 140752723673156) (lf 134704738771141) (lf 134704738771141)) (node (lf 679987) (lf 8560181066288524214332) (lf 679987) (lf 679987))) (node (node (lf 14966595739) (lf 16912449541) (lf 14966595739) (lf 14966595739)) (node (lf 101717040758936) (lf 1135019264605880396) (lf 101717040758936) (lf 101717040758936)) (node (lf 1024091) (lf 8191029986742780477454) (lf 1024091) (lf 1024091)) (lf 8389500989))) (node (node (node (lf 1335443) (lf 3227943) (lf 1335443) (lf 1335443)) (node (lf 3288670245) (lf 131953073193006) (lf 3288670245) (lf 3288670245)) (node (lf 47834058006599) (lf 1022408384944848918) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642341) (lf 7674593220167616217120) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1171471) (lf 3440987) (lf 1171471) (lf 1171471)) (node (lf 34637770711055) (lf 9371927874227233570870) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535523139599) (lf 1022424879364341808) (lf 44535523139599) (lf 44535523139599)) (node (lf 16980484301) (lf 1153025969352065062) (lf 16980484301) (lf 16980484301))) (node (node (lf 3825475609) (lf 810742499986800684) (lf 3825475609) (lf 3825475609)) (node (lf 16443187381) (lf 138552827412566) (lf 16443187381) (lf 16443187381)) (node (lf 119311441748119) (lf 1022439175700070488) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007157) (lf 1153049060707205182) (lf 2007157) (lf 2007157))) (node (node (lf 14966841487) (lf 138547525812302) (lf 14966841487) (lf 14966841487)) (node (lf 9224227823600260169882) (lf 8486484175180238897236) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825364451415) (lf 1153029266276384782) (lf 69825364451415) (lf 69825364451415)) (lf 141304358953151))) (node (node (node (lf 139271) (lf 3391797) (lf 139271) (lf 139271)) (node (lf 8560118009301034123428) (lf 100067638165556) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 4899528773) (lf 846761398985261082) (lf 4899528773) (lf 4899528773)) (node (lf 1080992019110461608) (lf 8191201133424225517600) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 3288604689) (lf 3228009) (lf 3288604689) (lf 3288604689)) (node (lf 8781505959783715618958) (lf 139650460008506) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7583965201) (lf 972878681226281016) (lf 7583965201) (lf 7583965201)) (node (lf 17114718439) (lf 1153029268558086192) (lf 17114718439) (lf 17114718439))) (node (node (lf 1270046982567772170) (lf 12080701492) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 105015777091751) (lf 139653412798566) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798002144061472918) (lf 1153006176397639692) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023543) (lf 1153040265822011472) (lf 2023543) (lf 2023543))) (node (node (lf 11476983971) (lf 95669054717996) (lf 11476983971) (lf 11476983971)) (node (lf 1135011022429913260) (lf 9298239996915272777818) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 663585) (lf 8560009908611962896406) (lf 663585) (lf 663585)) (lf 3162371))) (node (node (node (lf 1253521) (lf 3473723) (lf 1253521) (lf 1253521)) (node (lf 33538393350187) (lf 7822338320538517733428) (lf 33538393350187) (lf 33538393350187)) (node (lf 15638012101) (lf 140752723378208) (lf 15638012101) (lf 15638012101)) (node (lf 1941731) (lf 1153040262600785952) (lf 1941731) (lf 1941731))) (node (node (lf 1237139) (lf 3359091) (lf 1237139) (lf 1237139)) (node (lf 1080961229026328720) (lf 13690847308) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14430150867) (lf 1022439173821022268) (lf 14430150867) (lf 14430150867)) (node (lf 132506789224625) (lf 1153025970560024632) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14698111115) (lf 12482723847) (lf 14698111115) (lf 14698111115)) (node (lf 9076653868811560468630) (lf 954875279242330188) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 977398781112287384) (lf 7674692288364302270476) (lf 977398781112287384) (lf 977398781112287384)) (lf 16577650871)) (node (node (lf 125906229502117) (lf 117659287601196) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325175) (lf 1022408384273760268) (lf 17114325175) (lf 17114325175)) (node (lf 130307766132933) (lf 7674701301061115166742) (lf 130307766132933) (lf 130307766132933)) (lf 3244301)))) (node (node (node (node (lf 548875) (lf 3178785) (lf 548875) (lf 548875)) (node (lf 127005875298467) (lf 9371981911925203976236) (lf 127005875298467) (lf 127005875298467)) (node (lf 125907840311491) (lf 846754801915494414) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870068535266394278) (lf 1153029267081691162) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 9887652990688889487364) (lf 3440975) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 6936768500368374268044) (lf 139650191573046) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5167947789) (lf 1022420480646676518) (lf 5167947789) (lf 5167947789)) (node (lf 7315693645) (lf 1153035864822644772) (lf 7315693645) (lf 7315693645))) (node (node (lf 84023517546404981246148614) (lf 3473789) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93091568025198314593337380) (lf 119860995244116) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098997070630109380) (lf 1044959921408114758) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2007267) (lf 1153035866433257532) (lf 2007267) (lf 2007267))) (node (node (lf 12819112079) (lf 17046683655) (lf 12819112079) (lf 12819112079)) (node (lf 33539064422427) (lf 1135024762163740750) (lf 33539064422427) (lf 33539064422427)) (node (lf 696397) (lf 7674566188674247294990) (lf 696397) (lf 696397)) (lf 1153060609606975724))) (node (node (node (lf 106501) (lf 3375405) (lf 106501) (lf 106501)) (node (lf 7046832169) (lf 918829986730311726) (lf 7046832169) (lf 7046832169)) (node (lf 98530627489893313900199942) (lf 1022424877619511318) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500738601) (lf 7674638256163890004000) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 9961593105863866925062) (lf 3490145) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 97318524510351) (lf 9298194941127789690934) (lf 97318524510351) (lf 97318524510351)) (node (lf 43435743043599) (lf 1022439173015715888) (lf 43435743043599) (lf 43435743043599)) (node (lf 8523751535) (lf 1153035864956862502) (lf 8523751535) (lf 8523751535))) (node (node (lf 10805780631) (lf 963864887317676076) (lf 10805780631) (lf 10805780631)) (node (lf 1499191) (lf 131956025983066) (lf 1499191) (lf 1499191)) (node (lf 135804250415303) (lf 140754334449752) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121131061) (lf 1153040265016705092) (lf 8121131061) (lf 8121131061))) (node (node (lf 999903581619568782) (lf 1135023663390621780) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 68723570860077) (lf 9298194957620464107604) (lf 68723570860077) (lf 68723570860077)) (node (lf 14967070935) (lf 8191327224318187470862) (lf 14967070935) (lf 14967070935)) (lf 140204310257855))) (node (node (node (lf 204805) (lf 3359031) (lf 204805) (lf 204805)) (node (lf 3959808043) (lf 112162266251316) (lf 3959808043) (lf 3959808043)) (node (lf 5436416069) (lf 1022408385615937568) (lf 5436416069) (lf 5436416069)) (node (lf 1080992018976014504) (lf 7305793446681575456800) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 10805715087) (lf 3359083) (lf 10805715087) (lf 10805715087)) (node (lf 11215841098488869093392) (lf 981886979388588090) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 131955422757064) (lf 140749837197368) (lf 131955422757064) (lf 131955422757064)) (node (lf 1974385) (lf 1153035865627951152) (lf 1974385) (lf 1974385))) (node (node (lf 1269907) (lf 1035926879402246196) (lf 1269907) (lf 1269907)) (node (lf 135802102669463) (lf 16912449656) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426882133) (lf 1153009474932572172) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147447) (lf 8560289168072744091736) (lf 8121147447) (lf 8121147447))) (node (node (lf 1351717) (lf 98967589650476) (lf 1351717) (lf 1351717)) (node (lf 69823216705583) (lf 1035953266674679908) (lf 69823216705583) (lf 69823216705583)) (node (lf 843875) (lf 7674593214670058078230) (lf 843875) (lf 843875)) (lf 3326211))) (node (node (node (lf 1646745) (lf 3350935) (lf 1646745) (lf 1646745)) (node (lf 26941055082509) (lf 918833288083767348) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 1022418281489170468) (lf 1663051) (lf 1663051)) (node (lf 1958115) (lf 1153012775078117412) (lf 1958115) (lf 1958115))) (node (node (lf 10403111059) (lf 3506547) (lf 10403111059) (lf 10403111059)) (node (lf 3691421747) (lf 125358016593996) (lf 3691421747) (lf 3691421747)) (node (lf 14698602707) (lf 140754334220348) (lf 14698602707) (lf 14698602707)) (node (lf 8892402629997261095088) (lf 1153030368606601272) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12684894363) (lf 14228185172) (lf 12684894363) (lf 12684894363)) (node (lf 66524279119897) (lf 8486484170782192386124) (lf 66524279119897) (lf 66524279119897)) (node (lf 6376087579) (lf 1153025967607234572) (lf 6376087579) (lf 6376087579)) (lf 13872496543863466164280)) (node (node (lf 1026919682631049378) (lf 131952938975276) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 4765294659) (lf 1022420478901846028) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041039229124) (lf 8191246163922941165590) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3162383)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293473) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322021408760414342) (lf 102266258800686) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 125908377215173) (lf 1022431474152505358) (lf 125908377215173) (lf 125908377215173)) (node (lf 1908841) (lf 8191327230915257237530) (lf 1908841) (lf 1908841))) (node (node (lf 9887797121270329483268) (lf 3359063) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8707709974640019669132) (lf 981884780365332534) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724033677) (lf 1022431475763118118) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315497005) (lf 8560081975002093977638) (lf 7315497005) (lf 7315497005))) (node (node (lf 118209782161559) (lf 3441023) (lf 118209782161559) (lf 118209782161559)) (node (lf 11363716799950966136868) (lf 14228062292) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 48934106488855) (lf 1022435876628267088) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023635) (lf 1153049060572987452) (lf 2023635) (lf 2023635))) (node (node (lf 12819062935) (lf 981896878013235276) (lf 12819062935) (lf 12819062935)) (node (lf 94905178115550791936065562) (lf 1135026961187029070) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1826911) (lf 1153011674090078222) (lf 1826911) (lf 1826911)) (lf 1139548161054703804))) (node (node (node (lf 122887) (lf 3522861) (lf 122887) (lf 122887)) (node (lf 12416524455) (lf 1035923578652573742) (lf 12416524455) (lf 12416524455)) (node (lf 127008023060679) (lf 1022439171270885398) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807751456828358694338600) (lf 1153018272367902752) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1187857) (lf 3424613) (lf 1187857) (lf 1187857)) (node (lf 105015240155279) (lf 116560715481146) (lf 105015240155279) (lf 105015240155279)) (node (lf 100949364644899552838074382) (lf 140749300523056) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449927759) (lf 1153022671488221232) (lf 7449927759) (lf 7449927759))) (node (node (lf 1515673) (lf 819750798753185838) (lf 1515673) (lf 1515673)) (node (lf 31339772698647) (lf 126459138850916) (lf 31339772698647) (lf 31339772698647)) (node (lf 118211661586583) (lf 140753059471464) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852564533) (lf 8560226107782356140102) (lf 7852564533) (lf 7852564533))) (node (node (lf 158331889188880) (lf 1135024762902249558) (lf 158331889188880) (lf 158331889188880)) (node (lf 139100906021045) (lf 9371927891819419615318) (lf 139100906021045) (lf 139100906021045)) (node (lf 778329) (lf 1153049057485979662) (lf 778329) (lf 778329)) (lf 9445881521099197104318))) (node (node (node (lf 335897) (lf 3211577) (lf 335897) (lf 335897)) (node (lf 11611234443) (lf 119858847760436) (lf 11611234443) (lf 11611234443)) (node (lf 7047094345) (lf 1022420480244023328) (lf 7047094345) (lf 7047094345)) (node (lf 892971) (lf 8560181050895361425440) (lf 892971) (lf 892971))) (node (node (lf 11879456909) (lf 3506539) (lf 11879456909) (lf 11879456909)) (node (lf 132503030849709) (lf 7896161328929044070458) (lf 132503030849709) (lf 132503030849709)) (node (lf 131955422724240) (lf 882808887701962812) (lf 131955422724240) (lf 131955422724240)) (node (lf 13577312605488510795824) (lf 1153043562209460272) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12550627475) (lf 12214919222) (lf 12550627475) (lf 12550627475)) (node (lf 105015642742935) (lf 1026932871938031692) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120901705) (lf 1153011673955860492) (lf 8120901705) (lf 8120901705)) (lf 7986798679)) (node (node (lf 88255274378863047984037892) (lf 7527091331768779194412) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 105015911309487) (lf 9372081023002843512934) (lf 105015911309487) (lf 105015911309487)) (node (lf 1892579) (lf 1153018271696814102) (lf 1892579) (lf 1892579)) (lf 3178761))) (node (node (node (lf 1006739467) (lf 3227973) (lf 1006739467) (lf 1006739467)) (node (lf 90671650296583557193433100) (lf 8486529193584326639668) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13758980291) (lf 1022424878559035428) (lf 13758980291) (lf 13758980291)) (node (lf 1859787) (lf 8560081973902582349860) (lf 1859787) (lf 1859787))) (node (node (lf 14295441555) (lf 3408249) (lf 14295441555) (lf 14295441555)) (node (lf 12550840499) (lf 138552156323916) (lf 12550840499) (lf 12550840499)) (node (lf 14698569875) (lf 1022435875420307518) (lf 14698569875) (lf 14698569875)) (node (lf 974965) (lf 1153040264211398712) (lf 974965) (lf 974965))) (node (node (lf 1319053) (lf 14630838362) (lf 1319053) (lf 1319053)) (node (lf 11511308765289750265880) (lf 8486529206778466173004) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 122610245066907) (lf 1153030365653811212) (lf 122610245066907) (lf 122610245066907)) (lf 1040507)) (node (node (lf 30239724199971) (lf 918828887218683948) (lf 30239724199971) (lf 30239724199971)) (node (lf 13624729795) (lf 1022431474018287628) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 1153035863883120662) (lf 1892455) (lf 1892455)) (lf 3293455)))) (node (node (node (node (lf 1597575) (lf 3309861) (lf 1597575) (lf 1597575)) (node (lf 2751782949) (lf 117659421818926) (lf 2751782949) (lf 2751782949)) (node (lf 1026937276696404162) (lf 140754333843470) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 62129454243913) (lf 7674584212968361459744) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 11611021453) (lf 3490135) (lf 11611021453) (lf 11611021453)) (node (lf 34637904994343) (lf 8486466144289054965814) (lf 34637904994343) (lf 34637904994343)) (node (lf 8707800064226900869260) (lf 140754334040102) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175177901) (lf 1153022670817132582) (lf 16175177901) (lf 16175177901))) (node (node (lf 1253401) (lf 100064618266629) (lf 1253401) (lf 1253401)) (node (lf 12685058227) (lf 125358687682646) (lf 12685058227) (lf 12685058227)) (node (lf 103367511405016791359471638) (lf 140752723771472) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1859795) (lf 1153035866567475262) (lf 1859795) (lf 1859795))) (node (node (lf 14966841499) (lf 117656804573262) (lf 14966841499) (lf 14966841499)) (node (lf 9224227824150620029098) (lf 139646433427534) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6376054863) (lf 1153018271159943182) (lf 6376054863) (lf 6376054863)) (lf 14093884496544902398014))) (node (node (node (lf 1171591) (lf 3178801) (lf 1171591) (lf 1171591)) (node (lf 15637749925) (lf 8855419035764380090414) (lf 15637749925) (lf 15637749925)) (node (lf 8486466154191170060422) (lf 1022405086678351898) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789404841) (lf 8560118000500578123808) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5435957263) (lf 3424615) (lf 5435957263) (lf 5435957263)) (node (lf 7010555477762724118670) (lf 126456320278586) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62127843434573) (lf 1022421581366280248) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449731119) (lf 1153024870511509552) (lf 7449731119) (lf 7449731119))) (node (node (lf 14564139161) (lf 1035923580867362862) (lf 14564139161) (lf 14564139161)) (node (lf 93696104730988573316399126) (lf 139653278580836) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798002144061571270) (lf 7674485122781442850828) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980549813) (lf 1153043563685855302) (lf 16980549813) (lf 16980549813))) (node (node (lf 2617548835) (lf 125352379449351) (lf 2617548835) (lf 2617548835)) (node (lf 12685058221) (lf 1135024762164019286) (lf 12685058221) (lf 12685058221)) (node (lf 6376071201) (lf 6789122477532624715798) (lf 6376071201) (lf 6376071201)) (lf 17249059068))) (node (node (node (lf 1187975) (lf 3326265) (lf 1187975) (lf 1187975)) (node (lf 12550758563) (lf 12080578612) (lf 12550758563) (lf 12550758563)) (node (lf 14564270279) (lf 1022431475360464928) (lf 14564270279) (lf 14564270279)) (node (lf 811051) (lf 8560226086891635212320) (lf 811051) (lf 811051))) (node (node (lf 14027202705) (lf 3441009) (lf 14027202705) (lf 14027202705)) (node (lf 132503030833297) (lf 9298140900131284402234) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107603027) (lf 1022431477239513148) (lf 6107603027) (lf 6107603027)) (node (lf 141303419347153) (lf 8560136028093227171896) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14698373275) (lf 1035927978913873974) (lf 14698373275) (lf 14698373275)) (node (lf 9076653869361651925158) (lf 7896161338824648720460) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441764505) (lf 1153018271025725452) (lf 119311441764505) (lf 119311441764505)) (lf 17114783959)) (node (node (lf 99517413499043) (lf 7822257251347178405932) (lf 99517413499043) (lf 99517413499043)) (node (lf 140200551866543) (lf 1022399588180606988) (lf 140200551866543) (lf 140200551866543)) (node (lf 57731139018789) (lf 8560117995003019984918) (lf 57731139018789) (lf 57731139018789)) (lf 3293449))) (node (node (node (lf 10403029131) (lf 3211591) (lf 10403029131) (lf 10403029131)) (node (lf 97318390292645) (lf 116560447045686) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698504331) (lf 1022435873675477028) (lf 14698504331) (lf 14698504331)) (node (lf 1663147) (lf 8560118002699601379364) (lf 1663147) (lf 1663147))) (node (node (lf 1482905) (lf 3506553) (lf 1482905) (lf 1482905)) (node (lf 12282388643) (lf 14630469710) (lf 12282388643) (lf 12282388643)) (node (lf 5973385285) (lf 1022431477776384068) (lf 5973385285) (lf 5973385285)) (node (lf 974931) (lf 7674728343549600366652) (lf 974931) (lf 974931))) (node (node (lf 103364831690892) (lf 15436144742) (lf 103364831690892) (lf 103364831690892)) (node (lf 833265998702641304) (lf 8855473095452583051340) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1126020317460381850) (lf 1153043559793541132) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 2089211)) (node (node (lf 88859811120682653817520134) (lf 9298077842039919706156) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1613893) (lf 140752723214348) (lf 1613893) (lf 1613893)) (node (lf 108203214782563297027211302) (lf 7674566195271317061658) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3227927))))) (node (node (node (node (node (lf 548871) (lf 3195163) (lf 548871) (lf 548871)) (node (lf 127005875314855) (lf 8486484153190006341676) (lf 127005875314855) (lf 127005875314855)) (node (lf 97926681115943859833552900) (lf 1022408384407977998) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 131407143297191) (lf 1153022670011826202) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 13624270987) (lf 3457357) (lf 13624270987) (lf 13624270987)) (node (lf 103915728511117) (lf 131953610063926) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535388872717) (lf 1022413883576811558) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194637) (lf 1153024869706203172) (lf 7584194637) (lf 7584194637))) (node (node (lf 1237015) (lf 3391869) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 16912449614) (lf 1482805) (lf 1482805)) (node (lf 14564368581) (lf 1022431477910601798) (lf 14564368581) (lf 14564368581)) (node (lf 111830139851395718072385586) (lf 1153030368875036732) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805764239) (lf 16912449543) (lf 10805764239) (lf 10805764239)) (node (lf 101716906541208) (lf 9372081008709192351820) (lf 101716906541208) (lf 101716906541208)) (node (lf 6107603021) (lf 1153003977508569102) (lf 6107603021) (lf 6107603021)) (lf 14020088513050675347516))) (node (node (node (lf 1597587) (lf 3260711) (lf 1597587) (lf 1597587)) (node (lf 3825541157) (lf 11677925422) (lf 3825541157) (lf 3825541157)) (node (lf 56630151028807) (lf 1022413882503069718) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129454227529) (lf 8560036935707285307424) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 43433863553039) (lf 3539291) (lf 43433863553039) (lf 43433863553039)) (node (lf 91277957943850287122169894) (lf 8486529194683838267446) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 52232238784583) (lf 1022425978875985968) (lf 52232238784583) (lf 52232238784583)) (node (lf 16980484269) (lf 1153030367398641702) (lf 16980484269) (lf 16980484269))) (node (node (lf 5972959257) (lf 11543085061) (lf 5972959257) (lf 5972959257)) (node (lf 12685058213) (lf 139652339056726) (lf 12685058213) (lf 12685058213)) (node (lf 122610110881991) (lf 1044959922616074328) (lf 122610110881991) (lf 122610110881991)) (node (lf 8389599349) (lf 8560181070686570725444) (lf 8389599349) (lf 8389599349))) (node (node (lf 855771900466610318) (lf 139647037456462) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1548349) (lf 981901275053113428) (lf 1548349) (lf 1548349)) (node (lf 69825364451407) (lf 1153030365788028942) (lf 69825364451407) (lf 69825364451407)) (lf 141304358887647))) (node (node (node (lf 204807) (lf 3424565) (lf 204807) (lf 204807)) (node (lf 1400875) (lf 8043600170231632674868) (lf 1400875) (lf 1400875)) (node (lf 5436416071) (lf 1022424877887946778) (lf 5436416071) (lf 5436416071)) (node (lf 8855486620552901755048) (lf 1153024869437767712) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5436088337) (lf 3260777) (lf 5436088337) (lf 5436088337)) (node (lf 8781505959233624260750) (lf 918836583800078394) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 101553901283135817486237712) (lf 1022435875017654328) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16040911023) (lf 1153030368069730352) (lf 16040911023) (lf 16040911023))) (node (node (lf 1270064574753816586) (lf 918833289090400308) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 105015777091735) (lf 16107110512) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798001593970114710) (lf 6493974566855176880140) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523817079) (lf 8560289163674697580624) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013854883) (lf 7527055302971760164908) (lf 12013854883) (lf 12013854883)) (node (lf 1564735) (lf 1135026961187274842) (lf 1564735) (lf 1564735)) (node (lf 5973352481) (lf 1153009475603660822) (lf 5973352481) (lf 5973352481)) (lf 3195139))) (node (node (node (lf 1384593) (lf 3522875) (lf 1384593) (lf 1384593)) (node (lf 26941055131661) (lf 8043699249423435006004) (lf 26941055131661) (lf 26941055131661)) (node (lf 14564335817) (lf 140754333990944) (lf 14564335817) (lf 14564335817)) (node (lf 2056429) (lf 8560289137286418513952) (lf 2056429) (lf 2056429))) (node (node (lf 1269907) (lf 3391859) (lf 1269907) (lf 1269907)) (node (lf 1080961229026295952) (lf 116561923440716) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14698586323) (lf 1044938474623098940) (lf 14698586323) (lf 14698586323)) (node (lf 141303419117745) (lf 7674728341350577111096) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14698373275) (lf 12483354682) (lf 14698373275) (lf 14698373275)) (node (lf 1515577) (lf 9298113888429124780108) (lf 1515577) (lf 1515577)) (node (lf 119311374549144) (lf 8191201122429109239820) (lf 119311374549144) (lf 119311374549144)) (lf 1144050110474928310)) (node (node (lf 810742502202319010) (lf 119858310889516) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 17114325167) (lf 1022413881831981068) (lf 17114325167) (lf 17114325167)) (node (lf 130307766132901) (lf 1153025968278323222) (lf 130307766132901) (lf 130307766132901)) (lf 3260685)))) (node (node (node (node (lf 286739) (lf 3211553) (lf 286739) (lf 286739)) (node (lf 127005875364007) (lf 1135001672419835948) (lf 127005875364007) (lf 127005875364007)) (node (lf 125908377182403) (lf 1022420479036063758) (lf 125908377182403) (lf 125908377182403)) (node (lf 8781695141208057757862) (lf 1153030366593335322) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 9887797105876965343236) (lf 3457359) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8707709976289488486564) (lf 8486421108292781178934) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827885064449117683724) (lf 1022421580158320678) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7315693613) (lf 1153040262869221412) (lf 7315693613) (lf 7315693613))) (node (node (lf 10256777044238889312262) (lf 3359103) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 11363716799950966136882) (lf 125358553464916) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1761367) (lf 140750776721478) (lf 1761367) (lf 1761367)) (node (lf 2007251) (lf 8191327249606954909756) (lf 2007251) (lf 2007251))) (node (node (lf 14966595727) (lf 17046757502) (lf 14966595727) (lf 14966595727)) (node (lf 94905178124558541550665770) (lf 1144031961552699470) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1024085) (lf 8560009904213916385294) (lf 1024085) (lf 1024085)) (lf 9445872513900345131196))) (node (node (node (lf 303109) (lf 3391789) (lf 303109) (lf 303109)) (node (lf 7046897705) (lf 8043699246124900122670) (lf 7046897705) (lf 7046897705)) (node (lf 98531217785703672605851654) (lf 1022425977131155478) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642313) (lf 7969786161343779700768) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11745239183) (lf 3514795) (lf 11745239183) (lf 11745239183)) (node (lf 105015240155303) (lf 9372080996614564446262) (lf 105015240155303) (lf 105015240155303)) (node (lf 52232104501263) (lf 1044959919931719728) (lf 52232104501263) (lf 52232104501263)) (node (lf 7584211023) (lf 1153043561538371622) (lf 7584211023) (lf 7584211023))) (node (node (lf 12416393367) (lf 1035922481355735084) (lf 12416393367) (lf 12416393367)) (node (lf 31339772796951) (lf 14630715482) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311441649815) (lf 1044959923018727518) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389566565) (lf 1153043563551637572) (lf 8389566565) (lf 8389566565))) (node (node (lf 999903581619536014) (lf 981902375571374166) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 68723570810925) (lf 1135023662652391508) (lf 68723570810925) (lf 68723570810925)) (node (lf 17114587355) (lf 1153040261392826382) (lf 17114587355) (lf 17114587355)) (lf 9445881521099734106334))) (node (node (node (lf 204817) (lf 3424567) (lf 204817) (lf 204817)) (node (lf 11745468587) (lf 12080234548) (lf 11745468587) (lf 11745468587)) (node (lf 5973286981) (lf 1022413883174158368) (lf 5973286981) (lf 5973286981)) (node (lf 909421) (lf 7674728328156437577760) (lf 909421) (lf 909421))) (node (node (lf 11879456911) (lf 3391851) (lf 11879456911) (lf 11879456911)) (node (lf 11216124826914795094032) (lf 1080966172667134010) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 114912656949392) (lf 140752723574840) (lf 114912656949392) (lf 114912656949392)) (node (lf 62129454063665) (lf 8191327243009885143088) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1269899) (lf 98964099989511) (lf 1269899) (lf 1269899)) (node (lf 105015642841255) (lf 17046683768) (lf 105015642841255) (lf 105015642841255)) (node (lf 8120901719) (lf 7231862344203410636812) (lf 8120901719) (lf 8120901719)) (node (lf 8523800679) (lf 1153043564893814872) (lf 8523800679) (lf 8523800679))) (node (node (lf 29140078338083) (lf 7527082324569524437036) (lf 29140078338083) (lf 29140078338083)) (node (lf 69823216672815) (lf 9298194966416557129828) (lf 69823216672815) (lf 69823216672815)) (node (lf 811075) (lf 1153012774138593302) (lf 811075) (lf 811075)) (lf 3416479))) (node (node (node (lf 1646761) (lf 3547567) (lf 1646761) (lf 1646761)) (node (lf 33538393350157) (lf 9298077846437966217268) (lf 33538393350157) (lf 33538393350157)) (node (lf 5302231115) (lf 846766896543399972) (lf 5302231115) (lf 5302231115)) (node (lf 2056431) (lf 6789194542823244169252) (lf 2056431) (lf 2056431))) (node (node (lf 12013723795) (lf 3539315) (lf 12013723795) (lf 12013723795)) (node (lf 3959857203) (lf 126457528238156) (lf 3959857203) (lf 3959857203)) (node (lf 14430134467) (lf 1022424880303865918) (lf 14430134467) (lf 14430134467)) (node (lf 9445818464107209818288) (lf 8191291218610912624696) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1269901) (lf 14362001413) (lf 1269901) (lf 1269901)) (node (lf 11511025036863824265240) (lf 981896877006602316) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6107586587) (lf 7674728317161321299980) (lf 6107586587) (lf 6107586587)) (lf 13872496543863466033208)) (node (node (lf 1026919682631073957) (lf 11543707692) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 13356277955) (lf 1022421578413490188) (lf 13356277955) (lf 13356277955)) (node (lf 9003074085041039229092) (lf 1153030366324899862) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3211535)))) (node (node (node (node (lf 1138823) (lf 3178789) (lf 1138823) (lf 1138823)) (node (lf 8486322024707362447494) (lf 112161863598126) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 125908377247941) (lf 1022435872199081998) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129454243941) (lf 1153040262198132762) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 11610988683) (lf 3408215) (lf 11610988683) (lf 11610988683)) (node (lf 8707709976289488437388) (lf 1135007169977630774) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306155323533) (lf 1022435873809694758) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175177957) (lf 1153018272770555942) (lf 16175177957) (lf 16175177957))) (node (node (lf 12282159251) (lf 3473791) (lf 12282159251) (lf 12282159251)) (node (lf 103916265447603) (lf 138552693194836) (lf 103916265447603) (lf 103916265447603)) (node (lf 52232641372183) (lf 1022439175163199568) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023603) (lf 1153029269497610302) (lf 2023603) (lf 2023603))) (node (node (lf 14966546583) (lf 1035940073541779532) (lf 14966546583) (lf 14966546583)) (node (lf 94905178124557991190806554) (lf 1144034160575987790) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6376087639) (lf 1153012773601722382) (lf 6376087639) (lf 6376087639)) (lf 2089087))) (node (node (node (lf 188423) (lf 3408175) (lf 188423) (lf 188423)) (node (lf 15637749927) (lf 1135002771931119662) (lf 15637749927) (lf 15637749927)) (node (lf 127008023044291) (lf 1044959918186889238) (lf 127008023044291) (lf 127008023044291)) (node (lf 132506789404901) (lf 7010591498306157215776) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1140973581) (lf 3457381) (lf 1140973581) (lf 1140973581)) (node (lf 131404458762415) (lf 117660227125306) (lf 131404458762415) (lf 131404458762415)) (node (lf 1712209) (lf 140754334122032) (lf 1712209) (lf 1712209)) (node (lf 7449927727) (lf 7674692308155511570480) (lf 7449927727) (lf 7449927727))) (node (node (lf 1777817) (lf 11678048302) (lf 1777817) (lf 1777817)) (node (lf 34638307581975) (lf 131956697071716) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976533143) (lf 140754334580840) (lf 122609976533143) (lf 122609976533143)) (node (lf 7852433461) (lf 1153035867104346182) (lf 7852433461) (lf 7852433461))) (node (node (lf 1319065) (lf 1035947770123173978) (lf 1319065) (lf 1319065)) (node (lf 12685107373) (lf 8486529212276024311894) (lf 12685107373) (lf 12685107373)) (node (lf 778321) (lf 1153006177068728342) (lf 778321) (lf 778321)) (lf 9408965512754617893054))) (node (node (node (lf 598041) (lf 3227961) (lf 598041) (lf 598041)) (node (lf 11745452195) (lf 125356405981236) (lf 11745452195) (lf 11745452195)) (node (lf 7047159881) (lf 1022421579755667488) (lf 7047159881) (lf 7047159881)) (node (lf 909411) (lf 1153030366995988512) (lf 909411) (lf 909411))) (node (node (lf 14026940557) (lf 3285391) (lf 14026940557) (lf 14026940557)) (node (lf 132503030849705) (lf 8412670162993851039802) (lf 132503030849705) (lf 132503030849705)) (node (lf 1080978823225868432) (lf 1022424880169648188) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 141303419363561) (lf 1153049059767681072) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14698111123) (lf 963870384875814966) (lf 14698111123) (lf 14698111123)) (node (lf 135802505322647) (lf 1035940071326990412) (lf 135802505322647) (lf 135802505322647)) (node (lf 8120901657) (lf 7231916387398939181068) (lf 8120901657) (lf 8120901657)) (lf 7986798647)) (node (node (lf 88255274414891845003001860) (lf 8043600165833586163756) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819325111) (lf 1144052852273938552) (lf 12819325111) (lf 12819325111)) (node (lf 1859779) (lf 6936804516513626652694) (lf 1859779) (lf 1859779)) (lf 3211529))) (node (node (node (lf 1812045835) (lf 3293509) (lf 1812045835) (lf 1812045835)) (node (lf 90673421238059478307651620) (lf 102266795671606) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698520779) (lf 1022425978070679588) (lf 14698520779) (lf 14698520779)) (node (lf 1859755) (lf 1153018272636338212) (lf 1859755) (lf 1859755))) (node (node (lf 1482899) (lf 3424633) (lf 1482899) (lf 1482899)) (node (lf 12148170915) (lf 139651667968076) (lf 12148170915) (lf 12148170915)) (node (lf 8043744303020015894674) (lf 1022439173955239998) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 958563) (lf 1153043562746331192) (lf 958563) (lf 958563))) (node (node (lf 1548449) (lf 15301640199) (lf 1548449) (lf 1548449)) (node (lf 11511308765289616048152) (lf 8855464088253328293964) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1126021967331868874) (lf 1153035863212032012) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 1007707)) (node (node (lf 56628540203047) (lf 8043699245025388494892) (lf 56628540203047) (lf 56628540203047)) (node (lf 14161600707) (lf 1022435872064864268) (lf 14161600707) (lf 14161600707)) (node (lf 57731273252903) (lf 1153040261929697302) (lf 57731273252903) (lf 57731273252903)) (lf 3326223)))) (node (node (node (node (lf 1204363) (lf 3326245) (lf 1204363) (lf 1204363)) (node (lf 3288670247) (lf 119858445107246) (lf 3288670247) (lf 3288670247)) (node (lf 1026937276964839618) (lf 1022401787874983958) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 62129454243881) (lf 8560027928508030550048) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 13758505101) (lf 3227993) (lf 13758505101) (lf 13758505101)) (node (lf 26941189316623) (lf 963870383869182006) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062963875027697804) (lf 846773493613166640) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16980484325) (lf 8560136018197622521894) (lf 16980484325) (lf 16980484325))) (node (node (lf 2214797335) (lf 125353386082309) (lf 2214797335) (lf 2214797335)) (node (lf 12148170917) (lf 126458199326806) (lf 12148170917) (lf 12148170917)) (node (lf 103367511432038939215052822) (lf 140751448006736) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1859763) (lf 8191327250706466537534) (lf 1859763) (lf 1859763))) (node (node (lf 12819030159) (lf 119855827861582) (lf 12819030159) (lf 12819030159)) (node (lf 9224227824150620029082) (lf 8043744303011894837332) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8523604055) (lf 1153022669206519822) (lf 8523604055) (lf 8523604055)) (lf 14093884496544365527102))) (node (node (node (lf 1237127) (lf 3260721) (lf 1237127) (lf 1237127)) (node (lf 12416589993) (lf 9298140893534214635566) (lf 12416589993) (lf 12416589993)) (node (lf 1035945575462789254) (lf 1022407285701640218) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 132506789388489) (lf 1153022670414479392) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 2214731789) (lf 3457383) (lf 2214731789) (lf 2214731789)) (node (lf 8781505959783715651750) (lf 131953878499386) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7583965263) (lf 1022424879901212728) (lf 7583965263) (lf 7583965263)) (node (lf 16175194343) (lf 8560145030894435418160) (lf 16175194343) (lf 16175194343))) (node (node (lf 1269787) (lf 1080959577141149742) (lf 1269787) (lf 1269787)) (node (lf 105015777091763) (lf 131956831289446) (lf 105015777091763) (lf 105015777091763)) (node (lf 8191327264458147414166) (lf 1152999579327774732) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443547861) (lf 1153049061244076102) (lf 16443547861) (lf 16443547861))) (node (node (lf 11208532131) (lf 1135032459483644004) (lf 11208532131) (lf 11208532131)) (node (lf 139100905971885) (lf 8486529214475047567450) (lf 139100905971885) (lf 139100905971885)) (node (lf 6376005665) (lf 7010483406417541988374) (lf 6376005665) (lf 6376005665)) (lf 141304291885296))) (node (node (node (lf 1253511) (lf 3359035) (lf 1253511) (lf 1253511)) (node (lf 12550758539) (lf 138550545711156) (lf 12550758539) (lf 12550758539)) (node (lf 15638012103) (lf 1022435873407041568) (lf 15638012103) (lf 15638012103)) (node (lf 614443) (lf 1153035864554209312) (lf 614443) (lf 614443))) (node (node (lf 7674638256168252850316) (lf 3457393) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 797232803100295312) (lf 9371927876426256826426) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 6107619411) (lf 972880880249536572) (lf 6107619411) (lf 6107619411)) (node (lf 132507057660081) (lf 1153024871048380472) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12550627475) (lf 1135007170716205110) (lf 12550627475) (lf 12550627475)) (node (lf 9076653869361651925142) (lf 8043735291414593568844) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311374647496) (lf 6936804511016068513804) (lf 119311374647496) (lf 119311374647496)) (lf 17114783927)) (node (node (lf 125905692565667) (lf 112161729380396) (lf 125905692565667) (lf 125905692565667)) (node (lf 17114325179) (lf 1022401787203895308) (lf 17114325179) (lf 17114325179)) (node (lf 107598678076773038304280644) (lf 1153022669743390742) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3326217))) (node (node (node (lf 11476770955) (lf 3227975) (lf 11476770955) (lf 11476770955)) (node (lf 103915728511147) (lf 117659958689846) (lf 103915728511147) (lf 103915728511147)) (node (lf 981896882577490058) (lf 1022439172210409508) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 9224444023323630321834) (lf 1153022670682914852) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1745049) (lf 3539321) (lf 1745049) (lf 1745049)) (node (lf 12282388627) (lf 15301640270) (lf 12282388627) (lf 12282388627)) (node (lf 119311307530437) (lf 1022435875822960708) (lf 119311307530437) (lf 119311307530437)) (node (lf 974899) (lf 8560172059089269456956) (lf 974899) (lf 974899))) (node (node (lf 10805797015) (lf 16107233392) (lf 10805797015) (lf 10805797015)) (node (lf 101717040857256) (lf 1035940072535146572) (lf 101717040857256) (lf 101717040857256)) (node (lf 9224371956382669815962) (lf 1153049057351761932) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2056411)) (node (node (lf 88859811120685952419553286) (lf 9371864818334892130348) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 55531042086981) (lf 140754333827084) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407277777095) (lf 1153009475872096282) (lf 131407277777095) (lf 131407277777095)) (lf 3277079))))))
set_option maxRecDepth 524288 in
private def p34379 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x429685289db07562732852c3ad075e29227e7d0a50ff92ed614f851512752ea684f87d6971f165c2cc859b171d2e5e5da859d172d2e2e2cf85a117152d9e5d485810b062d9a5d4cb710b1a2ea23f1cfcf0fc542c65a883cd145142be8518b50a15b1d3c3ab8aae909f23e442750ab8e6a42a647c88e991d21c1a853c30d108b2424422489f91e2227a3f6c9010fd942964788810a1472b0c1e58a8aa14322fc4324ff18eaa14647f885f8a13f240c3f1509d82320d8269bc13b1a2703640384c9d9a6e32742fb8d12a137036c0385099813a0a4a84bc7e312061fea84ac5851745424e40c87d6a12300f4163481b91e2206a847c0d100e1423609e8070a1171a4c4f4508985aa421e36182c29ec71dec7b1508589da0fdc21c50698efe15ec2bc867120d1420e830857d0cfe13d4279908184aa41fe128802aa0fb0fdc1f7850ca0f705447b7c3b71edd41e61818301202940863be86c9204141de3be875b0d8a1ec283ac779079622b27efc77f1fbd41ce3bd8fdea08b41143d8489991f22262804c4e70aed233633086d120122332448c8af112141c606e8070a0df21bc4334fe990a222fe47088be921f1de41e58fe890bf243c42f879b8eea1e6c37f838ea0db3e3c482506b8da60b2415f50698e2a1eda833c6670cc60f947ac506580de0ba2444c91111113fce2e68ff2a0c71d3c3598798a0c319d438e857ca0bf10ac2fc505d8c8a416e11f8386a0b31194038505788ee139c2be50558f023d7c1d18f6106020c0c80b505387761e0439d8f630f22414634c87c0900b2404402504f90261f6e3ed805a9ebf1e0433e825d04be3d7a826c81110af23c442b504b847a192a467c8cf1212222a42dc8a910b541263028648a08f044c03850458e2e0e72821c6ad0f31234e4698660a0831b043d7503f8eba1eba539c7810af21c841d249078e6229ca3e7c7cf120d40f625e86d4a0770bec7ff503984b219fa81bd0150cfd40d620b8498a06705442b150278a321e648138898a05f1aa4817503184a60edc817c0a105251e7e3ba879ea05b1cec3c8502b8d721e7a7c4c7811f1122b63a9879c8fa31f444564fed8f020bec7f645638f020bec1eb839e8abf157c036856289d713a4275802a85cb1e041ef87b685c30b9403382e08a8b1d9408c83648a7f151438a853ea0531aec3ba8753079e1e6a813c8f9122940963ba874f0d661e6a2fec5cd0bf9408e3dc87b0a0430f743d8501f87c61ec280ec237046217ba80dc5d50bb2084a3e9c7d3119a198280cc661120a2444466501788fa11ec015501588f211d40154ff99ff22452809c5d70bb200aa808c4ed0b5a15fa807c7510b521e62443c8e1110d40363528792a0173d9446c500992222362803c7750f3540162e987390d3e17ba801c1c705f60862800c5d30d463ec27ffc76502320d7a7fecfdb121d3fee39085469ff323e445e4ff7849a0a9a7fac24905960a9a1c0c3810cc13fce21585fc9fe322fc470889a9fdf03541734fed87ae0e727f5c0a105293fa6178838e9fcf195432f86d5053612ca7f2c24d05e20e5a7f1c4db0a313f8627687650b5a04642a347998eea1e627efc73b0f193f7609e83869fb72444482483b91c220ea7ecc2110d8e08527ebc0e502091f6e46b87da9fab0bfc39180f106bd18061f7843a8567010430082b304253f4e11881bf03d53f460208233055e08427e7c903101d052e27685788293052c00481489f9b02fc0da4fcb81d603a43914fc985ea0e727e3c2f306bd3d763b18f5c9f8b148429487229f873f0c714822f1c653f0e115822d1c793f0609a80709f7f181422f8fa69f7b1754303867e9f7706fc0f44fb580863ed27dcc041049e09441094fb39f6639442268e5c9c9b393422384451c9d3936729844d1c993ede7db8e55088a39427dbc44b08a239327dac3f508713ece22a84511c9d3d6e7ad843f08b2116c24c4fb18f02094c33f4fa780823e9a7d7c041046a01c27d6c22b06dd3eae12786a908ee19fa7d4c06900ce01747d3c215005210f27d2c45b09a93e8e021845f00e13e8673586cf1cbd399e73387ab1cd53e7e2ea877d0eb61c8a7cec4690dc2192a40cc90310313e6e1188041037e085243dc90110f53e663bd869f0e721e3a7cbc46900e13e5632886550e0e0e3c47488f910c53e4e032856082cb136c2a5851882c305840b2802a9f2313b43bf857f08f610ea7c7c91110bd134e3ba82f10ea60e5c7be879a899b133403484d287271dd41e686bb049a1e7c7be83929eeb172c39a868f1ee93e3608c85409f1706ac15a81a88bdb174c2f64f89873e0e84388866b0f293e1e3fe88f10fe13e163b287229f071dfc23b857c9f031dec35284770f2a1c3c2be4f7f881a00aa7bcc5d3082e17ca7b9c7330d260ebc3c348618eea3dca1c8c7751ef21f4c482839110c21f3c4898f738f3a1e7c37a864f0f0d0e461c886f91ee53df64898f7b921221827bcc77510be243c1c886ff0f393dde177838e9eeb07442f14f73872619543c34f7188ca192a7b7c25307413db61b4876e9ed7198448983819212233a1bfc38100d60dfa7b4c7270d221e1a7b3c2f107293d96488890e9ec71cec3ca4f618afa1c841d14f5f8afa13cc27a802a9ebb1754363820f0c253d6e1fa84409eb31d7c3db4f578b3a11bc7aac42b09611916032806b05d1190e321806f0c89) (ReplayFast.packedGroup 6 0x397c72b84a91b21450611b8210a27f04d41be513d880221b402d513b8a9a146289cc69f0e721e3289bc7290bbd44d67b391338ed622e645c88f2a263399472b85151b8d104e35084130bd944be4738912a25b0d9c19551078d3e441a895c13d0ad144a61218646a24f1ca430c876ca24b094c1d1512387660e8a890c23f06f9447e16182c504ae085288ec8410fad446e12c839ca1eb1a8487a51199cd639943b48e3ea22f1f5c42082cea22b079419551139bce14547905111845e0884484510f89ce105c286510d8f8e1fba885c7f90f99442639f85eca20f1ce42f650358d4240d2882c2ef072d440e350873f21eb105c2f6491189762442879c54f1e9d43062938566a1771a943c650b7847207ba859c2410c8d420e39585530ed5417e2768576a08b153c3b55023849a0e5a80fc2410c953fd64468ff1913214627f5c24911a53f9e1f7843c9fcb18643b54fdb8a9a1daa5d4c02d17513e563bf90829f231af47f342d385a643ca7bbc5cd1fe1194e3298f949ecf1d5482f4f618efa41127adc0431eb53d5e0218f909a271e047b044d38796134a488c6b51ead24262e690f492071df47ed49018efa407a47cc781218123de3bc8f7691e3173485b48ef8efa42ea476c041216523ae11f8d1291cb1ac47fa48e18d523faa46fc77d2045235e1e48fe4915b1dd445648c788ce133a2efc5cb0bbd17e62e685f883ab00bc0ea41d7805e075a0e9c02f03a5101e0188406880700c4201440180621002202c031080902460168090812700b4049408d805a0232047c02d011d02560168094821b00dc086410b806e042a088c0370221043e01b810e821300dc08440a9806a02a2055c035015502b601a80ac83f700e40fd41fd807207f20fcc03903f1080601c8200881300c420441ff807207fa462c7791ecd10be01d842e886300ec218442d807610b2219c03b08651e763ba879c8bf717342fd482f921220ba459c90911651f7e48887de9173244445c489592222252426c91110991f2646b87c8904f235c41347e791ae1f9a457c8d7118d20fe46b883e8fe7235c3f9488191ae220243fc8f1118921d64788874904b23c441247fd91e21ff2437c8f110fd212e437884a906b21bc41a489d915e2272469c8e111a5232e47088de916b23e447b484791f2211a43cc8f9116921b64368878919321b4465488590da2212454c8a9119121ae454886a908322a44204829915220a240ec8a910391f1e48187c690e7240c43948079206201a3e2c9010f8921a6480886890432404410470791de1c1a46ac8ed0e0d234647587068fbf2394383466191aa19823eec8d10cc1016e3ef805a8faf1f7402d47d58fae016a3e6c7d500b500563e680148f931f2400a47cb8f9600523e3c7c70029219e433886f12361e82451c9131212228c2b9502b8eea40aa1c7c779071d0e5e3bc8396872b1de41ca4f698ee63da23d0c7750f4115ce3bb85728bc3172c2f045e38b96178a1fac04307e942fe3be90bea17b175485e50318d5240c2842c04321093dbe3c08f6ea0f71e0483d5089849e4222820c77d208140fe3be903ea007010480142b384660aca7ecc0411fb140b63bd902ca03b174c80e460180861802806c77b2019403e35c900ea0231dfc808414b8efe052a7e4c7811f913eee1188fba9f7f08dc7df4f9d84863e72108c0410421084e0208212842b010410a42198082086221ec0430879110602184408877010c21d4439808610e221fc043087d1ece3be87b28f631df43d847b58efa1ed23d7c77d0f5d1ede3be87b69eb31df47ac42178082085a2bdc77f0af515e63bf8578874b1e041d2457f8efe15fa2bbc77f0aed15f63bf857ca0131dfc80447918ef61e420e5c5d903950fee2eb83fa816700f405946138baa184a08dc03f023517be2e985ee8be3174c2f846118baa1842307c5d50c1d18362ea860c8c171754305439d8f020e721cfc781073d0e863c083a087471e041d14f738ee63dca2f9c5d30be51e563bd87948f271dec3c9478f8ef61e3a3c6c77b0f19415e3bf9056a0c31dfc830501b8082406a467c8cf0cc13556137826b1aa91f163e28014a203021c33f50ff969228a416589f0a1fb10f42eb83f70e4513c633b825f04ba1c8c277c4ef09e200aa87dc6770cea022480950f986ba068c1b050f787f211fc00f84f6a1eb1acc2fd50f3849e034406b82c11f360a421fac3f5087543c615582a906b943be01e8041058143b634781d104ed43ae17d83d70a8943a623784bb09652eee3a7875117752e362d0859f1719439e2d0859b1729439609e837ca1c72d0c2158b24a1c3018400d81eaa1bf00fc0208364a1bb3d9445850db8b9a1adc3ab81f70bf5217e3b9885ea1b31cbc34587878ee61e1a86bc30d04ee4356424883391c220ca7bbc24d1eed434e0f882c9054d434635f86ea9fb70f6485f485f8f0e3f6c42f488f91c2223a867c5a50f3143361828722a1971de412683c9071d432618688b7916e238442450c7916a23e441850c58ce61bba474c8f909b223a2861c21d1931430615682b507492ea602d8ba9012942fe36087b0a17b1afc30650bb8b62410245ec8bd11f2223285cc8e1116d321665b8c8504da2ffa85bc6b30bf11f6647887d900b5424e02d909303a542d60978070a1670abc10947f992021fe2689c1391a25239e48488e70e0d)) (q (ReplayFast.packedGroup 6 0x489429b8fb5087e009c01483f70c0a181c304872306a6046c035806504223e94267869b0dd60aa497649778076369c08d85370a5e36cc2de8dae928704ac7eb4929928624a40e88976a5f306fc0f352f78e7642ea8fac4df23e94bd6180825d0739450630991410c154bce2f9823d0bd94bc626084bf14594bbe350840d0be53a1635482948bbf1ca42ef4d679ace3a141368eb8a5db1b7c36d867ea5d711dc2bd52e98ea6401a94ad29511e54b9e3dc92baa5cb17543b091b6a5c71fcc40551b789ca46da379d1550f311bc637986630de14b8643680149ecf17347b352df86d23bd22bac7210aea3d7c1d252dda5861b4296dc45b087d44d635785cd0c3644d296cc90d11961b42867c751219d4b5e3518292a5ab11bc25852d38c4a1daa8dcc78123714b46837891b200d3de639f8f78a59f4a642f052cda5321daa965c76b117217e2964d0070cb20e3a963c847061d4b163b692c3916a2372960c7610c154afe17d839ca57b18dc35f86e8a5771b0481f48d191a6234295cd1db200d4ade2108ec4a56b08f40f752b38856403c2d489172563223c25852af88563dda956c77d0ebe4aae1798722a5531ab434384c10da14a9e125838ea54b185488152a3837e0842945c6ad0e8e18949459006a2d31c8493e9169074544b648b8915217222d42f0876d039a44b2950c1e50d460a3a94fc8b311b547de8fb8914a53b18942f0929ba5321db22efc6250bbd4a6645988f4a52f20d447152959eca1e62949c73307561e1a948c15d20ad4a3e0ae928d89da3e0a8ccc6a323314a2e80586d0a5130f9408d4a03a512280c2c28a04a51316042c78a08a50f0a940fc5285817206d2941c11b01df03c40778722a50310b43fbc8850fed49fe93787cc8947198c338849c8937128c334849aa4fb0c0412e83a2a4f717dc0fd527983be49de35185eea4eb12542675273800a023a938c12f046a0d2c1c1526f8ff204222f2c02d01861f32249c5e50926106a2ffc5ff087549b6335867d093d49ae1918104a4d311ac32485f30c96499e34b8648a4cb1d042f9526388be181421d4803910a200a930c6c50f6d497e200925d90da1faa92dc64b24b301ac2b351dd80de477292bc0dd09ad49560328566a4a7035c26a51c780d6471a928c109249f003c0fc524d89ce492e0a98578a49311dc80452478d920f9c3da52458cc619c424f520d8ada4832921c13b0acd3d4e3678f52a48301bc03384d4a47f112c3ec523d81ba135491dc06f05cd3fee3b281191ff6151291cc7630d8e083c30652378cd219f414745058d4e0d8e39e879486b70d8c38b835a89ff13fc2828722a3f7032c8fd523584c6079a919c5eb083948c60e181eaa45f17a40f5522d8a5e4532915c34d06861c8a914c3530e45489e40e87e8a3ff47fc3f252258a6e10e2911c56d24214886004808ea43f075c90ec1fd2437208440b521380ea484a90cd09f0fdd485e57b859116a1485657985911699484e055920f0fdd4846071814702161ff4404520fa13e023a906c077011a051c905c8050fc1482638f871306c11e6e3bc920711a6219448b879aa40f1bec3819205a00e480e7be838ea40308e40f551ff8ffa042a8fed0a514be27c41d48ac2a3f701ec05151f99686163c2c28ba4a3ef22d43b648fd913a23f28fac74b0a9e165c28c51f38fbe23ca8f8c6ff071d47be1a48345217947b60718108a3d702ec05c8e2ca3d304d41908386a3cf01e405551e5818e02f46c551e39a12325c2fb8d26a3c31d3c8128ff911e1477e3908540a3bb01b41c24fe788b23f9a8edc8b51229074e0de81d2a3b30a0c0f451d7856a033c16f51d58f020bec7c251d38e220e8a8e2c2fb2389474635d87a0a39f1cf41da82f50f1e19ac1d151cd85f60d7a8e5c2290fb546f61ee825920421c5c1d251bb85f60f648dd91bca3930e7c1d087170ce61ec28e3c06505cd47161ea91c384b20e928e0c7470f3946fe1078364959f094c1db839c95932b3c25d8ac8a37b1d7c1ec87b0a37719cc1d251b985f61c8a8dbc7430e4546d6235864ca367074439a85e0a363172c8545187875623da7b0d1871ec21e3a480c75f0d9224028d7c749215146b617e8212a357093c14951a9849e0b0a8d3c24f0cfd469605f8094a347074418651978766465a8d0c4730d7a12d288ac741222946163d987b50e2e46128cfc7410bd9467603d802aa337153428d519983ca17ba7f4cfe90671465e17a839e9fd71af47f5519584be0e828c9c6150c19464645a876ea09f413c0da518f8fb21fc28c6c06f00d615a28c5c67d0525462611a82169ec3198c3358f60a30f1c2438887b1230b19cc1ce51838cae1e628c0c139070945fe205850ca2fb1d743db5125876e449289dc4db227545ee0f286a30be545e60328568a2ef0ed43ca517582ba41528b9c47722c145c60ae8f82a2df1a9c8b6c3c30f2945ae17a87229f130eec7c44fc984a63f228b4c25f09d5459e0ee828ea2cb0fcc20c51638eb61b143d751618d52028424f515f884614628aec6150846182a8a7c60b0c22198c363901d229e08428adc61522b315243b5515789ce14328aacffd0f0d454e363860aa2a3070c0f3514f837e17ba8a6c3ef087143d688790f508d604dc2b3514b913a23528a4c6c50eb61174235860aa28f1b143ad86130c1608dc326514587fa450e272850c9caf) (q (ReplayFast.packedGroup 6 0x20140a353a58186121c04753a380ee023a9d0c44708594e7e1218070a73b139c2be539b90b620029ccc075016e02aa9cbc80f03694e5628b842ca7270d2419f8722a72308f47d1538f8ebe1eca9c6c4e70af14e2e1218386a713119c2b3522ba456046a91fc03b247d4e1e00b807080230044004848d24be023a9c2c48d011d4e0e03280690ace13942b45381806e413a45dc46701b6133a1f8c3f1083517f647388bb0bf94dfe233852708714df601d83ed22790c6618c81ea864b090c3244081820a0c6c192872280ff01fc040867ea6f7119c098852b0ac14de62f5841aa6ef12ac055523388ca48ca9bac2a501514be611892f8a6e720440da5371895202aa9b7c06700de028c0118418a6db13942a3536b88ce135a9b4d211028e013c9b3c80b0fce023a5b3c44507da10b42008b5f90e621f2282c7270f0d0efe1df850485730ae45b3858f0b222d7a15cc58516cd0ab615682b90cfd489e28a810a84f7024c91381d284eb09d432a827a8bd317a47e953658fae216c1b75363905207f28e5c02f024600dc22b91ca9f2701a47c95361843a06f40eb535f848608ec2f7535d89aa133c9adc69b0941021604282ad0165453622c914c9f2f03747cb53598062113c3ed535780f202a29aac73d0e7207aa9a9c515186d22ce45988baa6a3020c80953478cee4d1a9a7c03f008248229a6c03f01da4d2e0a79012a69302e460a5347852a4ce414953458d9e31728b6c6a70e1a45b29a1c7130e3e06340c38364a683186c59a53338c2e2dfa998d3311a06113468c50c3a666430c64046e38dc6190a99fc67700fa0a4a99ec0bf267701dc04653398ba617649005337831e0b1a99ac13507094cce114822318d14cc622a845119f9424e0de9092a65f02fc0638bf4a65b0c8c4de532b80f602ca994d2c30da5321e6438caf043e3262643c22d0446321a985c45d261544a63729128a64f019c0328386a51701b4037838696c71a0c9454b6196ca2d8c30c8b60a64b185c5a05323816e1f6a990c7ed01514c7e937880ca63b174c2ea82430c9201b41c349bd8ba617644de531b9f1e210a98cc5dd18b14c5e08f810aa62b00ec01b8c2ea6271c4c38e85d50bae10ec2a14ccf9a6a34ac3b48ccea6234c3c981d30318bd4c3e2e285c31a294c362e985d9047a07aa985c5d50bae149c21e5309a13e0232983c2db04861baa982c33518414c0e2e08c5ca5ff16c4233925509a948a6230841ca333016c4368408a083174c2ea806300c2191a7d4c18706bd3e9663685dd197d349609e8071047e08ec1484d0b81ae133a61ac8210f9926f611d81ea9303342c6928515186925de0d082c6929f0b54375407d81ce01f480949318f724102457c4690dca228606e84d48c130f0c27fc7390f290ca63568747200d0aa63a09198809300dc0248d868097198c33582c28093306c60e80391b2e00ec6d389770c1248a4077860513020ca449880491b5e41241a9820709fe17b42f886a325f1012649885db130200e46cb92711b3e306c60e803b1b4e25dc304922901de18146da85f5008e012c02487690c6a2324457885d11423ea4154811b065a0dd2498c9810072365c9388d9f1836307401d8da712ee182491480ef0c0a36d41948fd31b2a4bfc6d78fa50ed2253c4de830903a236844988503076e1c8c1a981c706094bfe01c8d971836307401d8da712ee182491480ef065241241a985010e4548a601d8da70072365c4bb86051b6a2604194873f24e23f4c6cf93051b2925de4c083290072365c01d8da7007e307460d897706b20d4c1a58d9f260614bc29d8daf0e7e3f4c97f8d95245236d2981cd9f0072365c01d8da726061cfc7e98d9525fe36d4982d2290a1236ba97fc23725fd4c0e01d8da71fce367c01c8d97183a43f4037845d08be36bc7d293019fa64be497ec6a30bd93e966da8da51b2a17c497e49778072365c01d8da7183a306c4bb8215004a071c980853b1f4a046a980c03b1b4e00e46cb8977042a00948248daf1f3636544c083290e7e49c46cf92291b6a4bfe22f8648a4531cfc97e850b1b494126098852f023525de01c8d971f36365401d8da700de01ac4bb8daf0a5e10f4013811a92ef00e46cb82351b3e08dc6da806b13021da44a783091b4203940bb89771b210aa60968131055236427d4c32909f200ec6d380470096143c29785591b5d260608183298072365c01d8da7130248a41a58d9f12861d047d48daf2092117c22c8db506523692824c7410072365c01d8da725f636948248db506534bf41948d94a45348a401d8da71fae14bc6d789810072365c4a18329064a1d046ca8d9f25f6369497e8db5209308dc82452fd8ed217744de52fb87de1072914c03b1b4e3f5c2978daf0a6e36cc22d85bb1b553f5e0728fa6930300ec6d389811f5304c4297845d0ac9260601c8d971f5208d411b8d9f130236ba7d4c2a91b223ea46cf80391b2e0d2c09683849f530aa46c8812d1b5e00e46cb803b1b4e307460d8fd700d2036c6d592291f5214dc2dd8db29f53046c7d4860901dd48a61ac83530a761c8c1fb84389faf0aa46c8812d007e01c46d7803b1b4e117c4c0c9811b6914ee29a853b0e4526063b4898085530aa46d74fa78256046a7d2c06d00d610f47d383f706b248a2303c23504290aa601c8d970076369c60e8c1b0b8e16f46d58db308b6) (ReplayFast.packedGroup 6 0x1b143ad860c83bb09440ee54b18cd219f414a54af8d920f8c7ac54a983e21832932d265295217baa56c3f32951466e3a5919aa95745ec15494a988ca1062a53c76121795296035806505bd528e34a88d29f9308fc16f43b187623f2281ec6af2079528603380650709527e2bc857b0e4219f41d14f7f8e823dfa5e9c62517a552761d286730cfa1edc38a857ea3870f748e1529d8d064a72a4dc6630ce21262a4cc23f07094fee9fd83a2a92f1ac43694f7f8d4217b47bf85ee83c3078401554958e9615343b754938c2a52460e685eea91f04dc082548d808610dc015548b8ce215fa8dfc763237d522606e82e887f30fe427b4a7394e619f42bd548791fa1daaa42c64b0bdd520e979864b0bd95206a3b806f08ca079c2f7547f82a20e82a3ec77709ba239aa3dd01d1ee317bc7b885f2a7df1cac9f7547982a251d27bfc1e11efd51de2f992f303cd47160a891c4a8eb0bec1eb83a4a8e709641ed83a4a8e31a74377485186720a9c41d8850a1a71afc37690d32179459e1289166a8df1b0c16a869d0dd60a3c30a81cd28d151b612b8209039551ae91c8f5d08be42147da857ca8d31a2c39785e085f31c8417c90170afd5196a3281610af215ec27a847d0055519e10681caa8cb13cc23d8576a8c711dc05086a9094107760ee81caa8c3054417a9124a46f48dc146816f0af947de8fb8328a1b71a6446f87090f1d3fa60fb8fe90c32436a835c6c72472083c30a906aa8bf1b0c12782d50d3a0afc7e9828ea887241432c9442a8bb3d749d69238a4031cd431294589d0b1aa4742920105254b1696286d2a8b71a3c39a862528b24a648d95155a2aa401a8c3d29320da461a953c2ef07524a9aa2cc3690e9a1db22fec5cd0bf93dae3ba8f6aa6fb11149be427b843a09ea040c13501014cfe332933ea26b1d5489a44f18f0213c287ec04321f94b463a992d0a5df0ef4977541b88ae506aa0ac0b728294fa63a393e8a79702f49e55457824a4a12959c6b9256549a61219268a4b711ac92d52078cae481a87ac73f21e9513e178944ea5d31ab497454498d325122a19c131286550b6091942ca8571124a15509b807e426a9e7c0bd279d4dc605e9370a6ef02f49bb52278246489a983c69d260d484e05b9212a4f7088c93d51278e92449a304c6a10c1150f63ad943ca86b04c4a1a450b847a142aa0ec23d2839124e234849286c70f041b1522f847a48baa2ac13b27110c6611d8318a8a7090c872537988ca4de29ddc2372775074e10e81d28bbf1a0c2ef53478d3e1822990c665268d49ae09a926a8bff117c2ff4f678d6a3d9a95ec6972579489622d9224a3b308e48ec51eb817a47aa8f2c0c923c944463a79110a21f1cfc88749098e9e2422478c74f11e123be3ae88ee91db08cc47648df8d82237a46bc77911ad20f605d82cf264220f2481c75f12054a8e11892a2810b033c0424049806a012297dc45925f54cae065932aa4c31d6c930517b8e8245eaa28c6a51ec50fd622d83f48c03116430052d187964b44487544f84960f2c1c7544d8c6e1f027b5c5cd1ed6409295fc3d9257d502617c9408a897405483c8155074541fe05085d308ee3e54250867f02ae056c206907ea3570b548d5544987861ee43c9544787861e4aa22c1b9036e01c2a21cf8f071d510631f8412a5df1d040f288e125de095412880f70055193e3278655240950fe3b18612a87b16c4930543b88d615a2846c23f211950e611c81e6a86f090432654358a62046aa19c34b0a4a046aa18c73f0be150be2338564a77b1a943ca48c390e6230a285c4652779140e281850b0e4550b628a80e3021950ae28884a7085950a63b08610a84f009408d5425806e048c3ec519f83ce467c0f4542384461774a10c1bd03a9507e06780b3010a440292ec05900a2025492e84028577096c15d9100a83b17ac0f5541b845e506609487d8a82f1a743764007806221d43ec800708011f8e3f18fcca82b12349095413853e4d5aa08c481099d503e8a38642a81b198c339828e907f20fc409540b81a202ca7cbc2411f2d502617b802aa80f0344267509b825a426a8b5c78122d5501636483e70f613ec68928fb1280705640aa9012a803175c2ea871d0e2614f49ffc45b08754efe34c9072a4ab479c07193be858b01a492a42bd858a19cc15e53fd87ae465a27fc69f09fd4fee3358794a7f3246c3cf53f783be072a9fac5d70ba610729f9c4ed0b5615da9f8c71106bd4fbe3aa854d22694fb634d82410dca416424c53eb8d0a4a4a9f4c7270de53ce612a80889b5b36b47a084a91e714f9e33187b6a7cb1afc30553e38afa06142bb4f77885618647bb505f8b5a417a9f0c183032215ea9cac44d07da129c9ca53dfa13e4e8a9eec6970bdd4f6603a93d8a7b7190c7bcc6a11ef14f6605b808ea7af03e42b453a1894e4e829eac1bd03f14f4e00c813708ce01c29e8c45d00e14f3e03c9370a79b00b40639381823e4e029e5c48924254f26442805aa31f463c8f353c78d9a13329e1c02727854f162408418852f04ec2b4428d851a19ac14b53c38a5e10e29e0c10d100610c29dfcf8702114ef62f5864896bf10c45af8404a777181410a53b988b610e29dbc13d07094ed609e938aa767119420e53b183ce4bf40f553af827a11ac2b253ad88be10e298fd31f03694eae1f7845908314ea62318560a74f)))) (q (q (ReplayFast.packedGroup 6 0x200408555fd86d21cb418755f3837a57caafdc4570fb157be1d3890f240e57baafcc5410ec21802afac3bd13e1243e3a68727121d481e1e095f5240e1cb4afc55f5a40e1cb41d3824b25a21ae41e08a4ea40f0e9c1e582f10e9a4b2442395f5240e0f04afcc3c31399481e1d3824b289e4b4483786b91236481c83a95f78b362bf2903c3a7289e41bc48d90750b2a1d341e582f1240e136492555f586d20c3aaf9c829103a07ec89381d4abe313045b155ef84964b44af6c6b9160d46c652a8a5709ba46c2af5c6b90b4e1e82af4c6b90b521e8251bc6bb146d243e17883cb0c9e1e1c48795daabcf19a433886ea850b1d84363860c84fb09f4142867e946f1ae451b460f8d7e183aaf2d14d0c1d18ee31d87610d7e10d430555e38132053c0be558989de4054ac4802aabc3026423c849eabbf1a8480a95df00554b5e12992d6abbf103424c55dd84a60b7a0f0c74103c1576e3279154921f241432c8f8f121d576648690b928dd4b0636392c0abaf42ec23b870f2bae06742be55d7ab7e1e32ae6c0192b99575634e86eaaba756c448b55978d7e565aac1c9151a5242a2a5cc625297141feac1907ea9531b143ad94a8aba3211c18655cf8d7e5602a9bc3a10ce654daae6c05f0209572e0e8929cab9300fc01e81a6ab8f15a42a155c5879e556aae1c36929a33314a6845ed8bda4eac8a74015910a0052ae0c477277a56fe3878576ab5b0f2c17885770afa165409f95ad0f3956f638488deab77092c96853078476503498355b983ee218c4278338a2bb1b448ae84b0ab2f1a5cacb55b788d2133aacac24d2b2913ee27d8625259a177a7b0c3bb1ec156d612c947f877651faad9c151073d56c63bc824b294556be23b905ea94711bca5155ad9efa0e5aad5c1f729c556a61b48ee4871b0e3446955a78e8e410aa63c7390be6531ca3b551f8e56136ca8f55a58baa190c69a50c7a18e43b2ad1c1d1236622de45b8312a6374c6c18955a18d7e1d8cac049038f72240a902c3cd0d760934902559f82a63e02acec0a5058d566e7c788b0ab331cf41e0878eab2f18dc37555958d7a11bc3e955318d861dfc34d9530a9e311cca7855939f9e043a7f8cff1122956463398292ab1f1a5c2f6558d8d3a0a42ac5c20906b95626a469587881a0feaac2c69d0525560e339902eab031d2c2a684db113222d428c915d1fb555fe3af9560aafb1f0c83b548583ce5204a42557b84660b8aabcc913198a239aabbc15d224913b63b284ed023216b42a054c98b5652baa09c0bb2825469e17e94c8a1df1a9c3bf824f0d860b548d390ef051e517c8b6877f0e72077c39182ff202d55d6351824f0d860b5437786eb052618fc685557382a6558aab8c24f28dd55be39c85eeaadb1d742d58930aad7059cab155698eba1c8aab3c6990f721e32ab2c1cd0619558e2d6814aaac31ecc3db86c10f8541463c890510f29517e1f0945eaabf18543b852078eea481aaaec3bb206554e63bc8f7b2a71556e35d9006a9b74184a6d857caab33d9419455578ec642f2aaac15d25d53f1e1f08fc6aaa71dfc3618faaa593218c9645207a40e1c1c854906f2593245496454b5a04a52d448952078cba481aaa8c4cb1f5d06be0d781ab010602ca81cc6c320714ff60a893fcaa9f118c2b4554da65606a2aa5c0a102f9552611982dea99b173423994ccaa8f1df43649038a7e711dc9f955458b5e54b291dc0692475550e2d887b2aa7f1a94a9f55418e7a42eaa9fc3bb0f2554f60ae8f5eaa770f943af87b0a17f1d7c1f290bea93b16bc1ef8167293954e638188e6aa6f1d742d882e4aa6b0ef4a9755338b5e4ca2a98c4771f064184a6dc4f309ea536c33f43dd85ea0ecc1ee552f85aa093c817552d87ca3d62a95c3e50b623d62a94c1a70f5606a2a93d10b021554960e69523849e23821eec3dd22355486362860aaa3f1d2c8f98fdaa34f1a9c8b691a6aa3b118c21054d5a9aa042a932c75d0d924992a8dc7392a331a7c2f955118b621eda932c5b12a2107860f09264aa2f0f7ca84453d8eba14f2a8ac3df20f5544e364951187ce1eda895d28b2255466e26d919aaa1f173435a847311a554360f890bcaa1718dc91c51af8b9a46ba84ec765213954260a89196aa0f19d4391506b87c241aa17cc2f705f154161de9114aa07502439147038cba1c0c1c755018f8a1f82a7fc5dd0805448e17a9122a9fb11543ec54fb8e1e15f2a7cc61507fa17b2a7bc3db074153d623788d2a9e720940fe54f18d7a234aa77c4a70bf153b630a9238a9d701040218612a9d319f4148482783f2209c3ff54e7876e45d2a72c1bf0425538e355861b0e9217eaa70c3b322e9537e30d87490ed9537635786d2a8db0bf4a3650cd804e00a486654db84b6095c01551bf87c246faa6cc8bf1ecd535e05780dea9ab1f243ff5047835a06ac0579046a9a7173435a88d2a9a347cca4a54cf89da1c8aa66c6b50fa5532e014840d28ed532617f802a9fb71cac7ed54c7a5f20bf42a254958e565252a5ac72b2969531620e849aa98704fc2bd54c18d4a0d8a7edc74b1fb51bfe34481d10c4a4a742f086ff219152fe34186250da152f64358800a97712f436854b98bbe4a7e94f86d0a653054c97551938d0618949949200854f20ec46582a70da607c48c954b790f21f72a5ac5cd0e9251f23e5c81d0f95077617b81dca967) (ReplayFast.packedGroup 6 0x2136ab9884c91731abc25f86d0909b163c8b3884d0b022cc43dc88ee909b163c42644fb8e5613ec487484da2ce16043ae872b09f21d341788b2d1662154c2c68aeb298229541b4876f11ea23cc7bd884d24ca287c1e488b921964a9c19c8b2b074e279c0f886c50c1a184c27f80a108be193497d924109354b7603c921091731d3430d95ab1172420a91bd265143d481e50b82cb13bd47ce96e9082a363296c50882cb1399432e17890caa2f707945a8516783ca456e2c08b32a07b1f0489c490f8b9647cc96948e9849a0e3a37bc6872079134e0a9954a850b1abc25f94be83cb079483a828507961d3480386b92bed0e5e2cd8b0c865319a47b1428587961d340f290070d720a1490390750b2a5704572858d050a07941e5874d200e1ae4903879715f20c4639d9050850b0f2c3a681e52b8a0ca41888285072e243cb0583ab0b12279c50f8b2d14aa54d42c98aea850b0c4439581e520ea16541e5874d200e196426983972c16079483a859507961d3480386b92b8a0ca4903866913c22c0c4b58a19050a0b548b3946489a7530c26943978e9a07941e595ed200d0c463a683cb03ca401c35c8af902060a161e5874d03ca401c35c8b07149e0eac48741e586221ca437b8725050a079448b92070ef24ef427f89e915da092caf98afe86230c440f2873d240e1e5c82843118796244c7bd828505e21d349038915122e42e40f288e9062222d42c085530ede0da44e68a5504960e5c09f8f811977163452648e98e761de47b1869f0d3232ec47489ed254e296a65dc9e9254e295a188c9e3254e2942142c1e5077e07943539207050a1c943ca4285a2b615ac196837f0622245445a884f12260f2c3cb874d05e21de41c4923722f646c4a5a947d06d251642e58cbb0672525430a8b1d166a0fa40f88284a2f722d442783cb0e9a0bc43bc8a51161e45ec1b494590b96449c19c861521522c440f884df294e2c2a91bc1e5240e13fa8adc311122a22d43a6915b161a29541b485530edd456e18881e50d4e245490383cb0f2e1d3417884ff0f26585c3ca870922b545ee5288b0f24022c4a8adc8b50e9a1f048ad85530b1a1dbc1b48a4ca2b722d4427874d14a22c3c1b49459224e0ce430a950d16210c460f286a7240e3d8a0f2c3890622243cb0581e5214a43d608187858b1e278a0f2d0f50622456c2c281e5048f163c58641e583ca243c3938917119642e4903874d0efe45ec23b946322e60ff425b84610f0a4fd420e84f32b5a091c32c88e1205e073416492ed0bc61b5459b517b8b2244562c78ae683cb1c9c48a88b50e9a0aa430a876d06ce079488a858b0b1225b49778ae683cb481c3a681e4a22b2c344ba859325de2baa0f2c1e501fa445439082a922f611943519237048251bca5584772c2a2382a37c01d08f601c4ad6809d048e0a528add0f50622243c1d5910f8b1e294287ac3110b0a040c18890f5121e0eac3a683cb122e42e4903879714ae29542e5868b09ce583c508910f2c0e296a887c24f0f7a51ba87ac90f07561c9c48a88b50e9a1a8c081894521ea162c5268f79082e02848ac81df094211e427550f58e9a243c1d581030e4e245445a90f522b62954887838ca1eb0aa4881838d8b222932188c31107193db61f7841a8623040c188465f8e7e4bf2188c311122a22d452f872d1ed9138e14283e886230c441c6c38d09c3160458b431182061e5c3de838d0b36143c1e5832d06fe56a452f89131ef6245445a884f108e0f2c3a682f10ef20da439692a71dee3334854819d09c2138c703814306210e361c696250cbe0f2c3cb87bd065a0e241f481032b510e36b128b3112263dec1e590f5071a4a9c32f810314bd43d687a865ea593153c5d050f5922a1ca445a81031edb1d345928f6d14bd0e361c6865f8f2e1ef459292c9162d0e361c690f516750e363a684e70cbe054c59d87970f7a245c903838ca66f064499b55759de6171471f438d8ef227c457a8b072aea1ae425d84cd16923c347098d1b0d0e0e324a7c69d0d86253aad4c32d06fe56a452f5625aae62cc2b11c467058a133ab10c6b311a5587e25f86d4ac3b130434386d4ac1b1ab4368560193fa163450255f38d72528aa48c77f0baa1b1c7d552d5897e2e0a32fc65f2c190cf639f94912c350cee25d92d486231d3419e836928b20cec19c876f0246042c1118801062200bcb0095f2ac37211c18849f78b0a16444fb5619882e518a41fc83f0369456639f9103082e18548ac850cac2f028423b917328c6118420e802907e63a14b0ac2472b59581e1948915116a2d8c2e092d28f9700bc3e59360867b00e401b833ca9f31b44a7c848e82031d0c2868411020153d634894f48d1b172c3469606ac271cb41865611886a342ab07c24d2c0e583623695acac170eb448748e9916a23a2b04c6710941581e3bc86bb049a234ab02c73d0f21574639482f106d2074495383a92ba2218a474c5cb0e5223a4af756038e5a5162b00c74d06720cec3b781f529ab048ca6a55fd8ef2092c34488d2abeb12fc25844d387960bc43bc839709a656b4431865711d13db62a78f6cabdf177c96983fd0a921432969c72925a5560e25f84c116a94b262a9872b0e9a0bc43bc850f0b3e136c2af958320e904060808070a40f0e9c903890f2bde4b24afa8a5ea5930e9c1e582f10e9a4b2442395fcabff)) (q (ReplayFast.packedGroup 6 0x1d0439e8b3aaa6b0eb49f454ff965e189459454f796262c3c3128b1497a3186c30b8bd0a99b117421e54cba71a40240b88328a9571a94a28817b0941426634e9098a88f12a46fa539f88d24e7a821c59f0ea2410a7c1c1531f0550ce0a99056a82f0f94abf538f87ca4e3a9f5c7470f3117be39f85eea127087484952518ffa209492852a180ea02a290bc0d505d141e60a894728c830b4c562815105a62b143208b5107761d3427f8b3d0e5241e489183a32956298438887950d321a9c5a595cb13e541e63208b5105a62b141dd898f11fe2ccc3358f631ed3160458c48ffaa7a23fa470c7c910160512462c25902a253da452c58b15ed211634d94730e3e41e481c464185a6190456246518d52094c1db88e10142105c0ef944b094119063c192170b0a163c5999291163118ae0a89124861f0f0481642d383ca0b4c1878a2b28660f2427d81e516321c9c178874d28ce2984865918710c61a2c3298691116a2cf426c915915ed0cf63de86ea861f0b4c0f282f109f61d3458c8b5114561cecadc83c9288e548482894ab14c20e9c47b88a529a2218c5a288470c6e40140e6961285a707941c4832d061e1e0c315837f2956519c16983c50f7a3b7a169c1e50c5629841879467295613ec58c872727d60bc43bc874d0d3a0b4c59386410e7e1944a6584df1666586457b8f69121622d419e86152c0519462e68651168a1e1c31b890b29fe17ba320c1e505a62c9c315830f28ce52ac393874d167a436448588b529990b4e9f582d50d3a0794187898f09f62c643c186c3065a211459e87bd0dde1bacacb86410c7e0b4c07f8070908b4fac16a824f0d3a07943158a61061e519ca5587270d860bc486c890b108e22d41869603224e073430a8b450522505c96080a12c2118ae0f2898f09f62c6418787270f064fac17887790e9a4a8459388450c5627cc349824b0f0e242c4828f8f118a04fcab284df166654c4a9a55658fbe46bc2e58b45167a18dc88192168c571e0c3de862aaa6b1e0c90b52a183ca0c3cab98585166518ae12783bd2a6a18ac57b8b3d2bb23da2422c783075a27cca9a92168c57093c16a83bd25410c3e9f586cd0532079417884fb0e9a2c645a8873b2b72548482889f3295629841d3824b0e5a18ac1878b3d164e153c3b788fb11ea22fc422830d039a401430a8637168a3d9c584554388e2234aa90c3c10d323d8a9f5c1e505e2511c39394332956519c5308b4b27d64b1c48554cd8a9e1dbaa23c1e528665334a238b51207a2cf2a86d00525f21832a65c72d0e0e239c42588f5299553fe4239564a88f0794a55874d0e52511c94e89f303a22982a66d52103ca56e45a854cb861a524c3b6546787562982a19c1032a414c1e16d9306a5f71a94aeb529b8ba6569293fc777299940e63c09038a3671144a7f4fab8efe3eaa896c6a12995445e3a895e8a1b71d74aa150a785fa519a689c68f236526363dc90da931703c4a19431983860c6247fc3bb02ba0e8c38892fb1a2520c601c927e8c471ca4896430f83ca429c5a881e5065a0c3ca909073205a44e434c83c129560dfc311929b1679188e246817b1ac50c3ea90873b053207943a682f10f821a648288363074e52aca8695c30c461db447a8a61108a0c3a311c6950496079434c836329561cec82883a70d9a56e43a682f10c2a26344c58a61167a55bc0e692f92c360c34a53883110962d1413b827911fe188431180c1222e155c3b755c384960794a5586cd05321d34178862b931a262c3158a60aa1b0794adc89f2a5370794a55874d288e189494d85dea88f07945a5517b80ce1932864c68f2366074486450a7a14e511ca86917aab831a6c375550da5ee5482853d0a703ca543457b55b9878656b63538f62ab5718dc881462b8d1e07441868849109642e441988ff236643b413c876f0c5a18ac0608557222d54360f28b5109f607943a682f10ef25304a8694ab0f8256a4a90944d13e6298459e824b0b960744b0d830d10c6210cab988c50fbe15bc599554b81f20c12a26d44d2205548627d81e51631429ea2384fb03ca54845a887c109f607943a682f1298252acad4954b2b562c6453084e5214d56ae0f294ab14c22cf494c89f2ab530f0ca97554b83ca2d12853cf7922b2073485388f4a5331a3c30c91b32532449aa90cb512a1b0e9ca288b18a143432c85095aaa9a30bc4adc90caa987198c81f54bf8ce215daa55c36914c1511e0f28af6998b1a9ca2348a78eb65482452c1e5167a57444f9465d914a229c854906f0cba0e52426c3c711bd13ee66284fb109a1cac27c874d05e21de4196837f2956136c2a6855f0b1a570c52654ab8b1a2ba2662ccc5109a13e42af85530b0254cc27d832d06fe2134395874d05e21de452a8b1b06d2136ca684cc589f6213439584f903ca1d341788779065a2c9c1bf8a6109b615341b48cc5292913ee2c7858d0aa652ac3a682f10ef252fc57a873d078213fcab38aed09f62bc2a5fc58f0b0252aca609533166115ee33481530af552ae0f2858d0b1e52aaa5acb330b12161ca55cb5129822bda157c2af2a91331647a88e70abe33128afc75b22c654842ca915ea8fb0f04b02451d807600dc28e546f8b1e2bd25bdcb830c4a2dea83fc77f20fd516603284cea2f301a48bc52fb8cd21e52976c68323e7189496992c31171459e355861b23e5) (q (ReplayFast.packedGroup 6 0x4cfe6388ca104da2fb2812c227045631aa19ed29b204a4ce4986833ca04b4a6c389871f0ba6176499f823903d20b5480d902506b94cfe193934f2536174c2ea85d9067a142cae1823d267e480c23586750e3a1c34286857d2cdd0cf6336866506795a4624a841aad1f17542eb852f087940962ea85d911da48249a787130e3e174c8ec80e5033e409487d568d98d21774648568b8a0e59fa08bd34f0e261c7c16a82db050e406c08b835cad13174c59e85d52d0f2d1430c8b4eaceb500c1d152098e261c7c2ea85d906be23b49045319a632312a5e5c17502d243ea5b9c5831795045e38986770e3e19941488b7305aa0b6c1b09675022e59e25b9c6770cca0a4416a82db20352296452859116e558de33a86652c6d5a062ec85d72d015a16332870d0f195a0e1e08ce8a5372d2c3e0929aad030584830567f88c64fd2b3eca2b059627ca7d4c7130e3e06347d4567b82e203e40bd90fa99671b3c6595679833e43ea94dc5d30baa2cf45a28617253559de0a790faaceb1c4c38f85d50bb2084c81256738ba617641409671847207a29a2cc63268a313ab37d4b516314d460e88c82a26719b433a871f0cca3ec286ac2ef0e6a092c0e890ed21aa0c32076c0ed26a117ee3a487290c3244cc2fd566d8ba61754321566b88d6191ab34c46709a947562e991d4accf11a490156658cd619cc375416384be058ca3a51d589ca1cfc8ea4fc981b23f22b31c4670ad1423e233908ea7fb287c16589e6a1d717142e18f44a07743ac1eb903b046a1d9417d90df02324ff40a8928b264e51cc1d2944504be02cc0d3566186420df27c2d1a71f09597e6d584af1e6d59767a48f3d095236cab2dcf331d5217dc3258f46acb3017c03185670ad21d742729650acaf0d6c1824fe58e923f929f5c6b927d55956362875b29d5594e54583c914514f0e22e93c32091594601f80430a8d527688680aaa9171d9417e872282cf059ca4e87170e42522ab27c5110a2a37e2915c13701ca250c29585010a1248aab26c4892c9712ac909564982464842972c31b25c9591e19a81fca7a3010c9e856458d4e1e52b21c59d097613347a0559d83e25672b20c915108e0bbc1d487352c7f0744189563da0fa5172b1dc6bb0de93dae359824b0d2a3daaadac3db2b69474e0a883b98d4e0ee412991d30f2940961ae819506c124268128ff9121155be31b956eaa0f116c21e46f98df21e1a7f9c7551fe5540e270877f0cea11f4a81457f8efe541c2bf47a18e9e1e820f0c4f309ea139c33481e0a9a31d5ca685639a54e3df488b56378132128280cc5cb0d16406486c45e38bc621e448590d8a40717542e9864890bf0f0482846f590be1bd437c92028deb401c37a885eac6b41dc10956338d0a1e1ab17c69f0f85576eadc87c2ab971cfc2e9875f0efa19ac127825b09d64ab43919477081e469aae1c23d03d10976180825d0749533e81082e09fe71ad47f954438ea21bca811c77f299d219e36687c08dfb1c1437e83cd10ce408a327c64f2bb6510c3c353e188ee4f82891c15122452e5e5c78b96951b190454641e188fa11dc0f04743ab862a12270c4e10b1e1d0aa5fc5970e7b167457e44e18e86160439e8b3109c21c44a4e84e10b5e1c3ca5f95cb09c216bc39e87090f861ebaae5c4e10b5e572c3a1873d0d8254b4b17563189f62acab17c58f2b2958b63128619167d0ec61ef83b0ac5758ac5435617ac2e2adab15c4fb157d585e27d8a7eab2b2b0c27d8a8aa3e31b343e150938072424a3a1d1f10b0a47c42708743161a54ccb0b548ba9161edaa5dc5cb2b2a2364a5d52c391724b0c82252cb8e9610ac35a92caa08b1d2c822561984da0b32a5dc6af2975450635f9140ac23172cb0851ab8d3a46aaacac7792b292b8e2c98af689c32b8c3a184e11631584e37486eb01ba133a571cae32c26164cb0c56298cfa1262571cae32c3213843a18b190b122ccab13cec50bba39da89dc74b22752b8e3878f82955f2b8c27d8aaeac4b033c1589548ac33138439e8b50ac271d0c573858f0e7a2bd27f0c58915d53d5e30a8423114d13b62768fe108ba3d5aae2c593151d23c630c88f089c35714270873d0b42163c5834acd879a0f3c53b4a95952a079456652cb8c324b2ab07c5a115993dde7bb836eab8b13842d095c4a9771894a5d4a9786ce4642270c4e1152e584c3a1870f0b0a3e0c58655c58e862be2a34c279018209da7bbc62d15a3089ca344a978b1e13823a0cad103ca2a5a270c73d2b961d0c58b84e1164a1d04ae28b310e122c1c2a696071692136c3a386b92aca3ddcb078914ab8b1cf4ae244e1ac2656bc39e8b310e861382b09c73d0e86586457a8b172c261cf4b0c95c58e862c5c3a095cb0e122c1c35c9573164a153426d8f772c0e2d0c5a486bf2b8958662c787432c2f164457356158b162c32b09c587166158463478feaac1f573c5a1504da09a0dbab05c46f0d19581e3a395a723b64b4a8f8c7430e7a2c5a7fecc3503fd1e7e7fe879e8cb31e7c3ce865923e158162d79512abdb1a74a0686eeabd31a3c4694bbd8a962ef2aecc6ad0f3d575e30b8f66a9df53bc36855cb8e7a1d0cae555d18b022c52ae5cb4d2a7b163c58a47418e8654f43a08b0eab8b403c2d49581122940e634d9038ab8713ec55e55a58a56157aa9ec58f2a7955fe23388a0aacb1ae42d38798aa7b) (ReplayFast.packedGroup 6 0x28242958c2d21be335c6829681261633ec2e985d5020603e42ad90132c6e2a849348cbf2cce340c2fb8c911fa6500c63a962513963292b33ccd70cee1994b33930d194a0a3c63a89cb84d60c244e552698c0e514cb6a8c909a0b058c504852b185a19b4332870d065a437c3ca952b0f7a3412907c2b92cc6126286fc1630a1e05dc0b8817b18b2311c5f8811f017e038c03b810924221fec2c1920ea09b19941b1912a936f26dc2c289c095432a842c18a8e99df05d40bb84a10f2a0ae20b1ca090cea1c7433b85d30cca17542ec870d21be00fc09580e50316065c08d81a30342404c62c8c47065a058c6778c11011202640bd80970afa335c3ca838b05722af4081850d03da4c2c63a8cfb24d20d2c65f812528ae089c184904ca4d31c4c38f85d50e1a32441ae85f724d2340a86fcc2d01ce5bdc62340e794121c4c38f80e70106053c0ce9013182233bc02090df2d863244b65833712695bdeb7b8a090cea19dc38f86650e1a04fcb7d817502ee063c0c884a119ae0e8c3ca8cef05720e2c07c896721f5467601e919ca63f047c071931ead6b1fe4b5a56fb98b217142e18cfd2dea33fab7cd09f272d5bde0a99060a4af1b9c92b56f5826e4e22b79c0e520255bc61508a149a031b843214a099a0219943868a092de21e52504c6750cca5bd42508bf11a025bcc623856d0e3a15dc2e985d90572040cb7b81ed18ea16e462c817719ae09c44fb8a08adef040cb7a8d0126425bc60bb96f0adeb34040ba96f0ade734040b496f18b723162041c03d0105541e2ea85d72a0d5bbe138826f18ea4d4465256ed84660ac480d56eb84da5ba603b80c101195b9e47a876aadcb01d404656e385220f12b68c6750cca0a1cb6856e1816e4a82b6fc5d50bae4ffab6ec03904461f52b6dc10326715b6601f80e5030e2f2a429c85306dd5b5e221966726615b562fb8d02ada705a4b67c0e52d9d5b4624c91faac3317542ec821504323e6ca01821b05325862b67c03f21f55b3613881d2ac3331d4b0c8ca4ad9717542ec8299054a086464856c9965207444f356c7824a20fe062883f0599302605c80c51811589633b86652c495b1630c8617168d5b0e33686772d8300f402082c6ad7f0cdc61454038baa17641198214a123500c020909097672ecc62850918cda19dc1ed909128071c7ca0140838bb2175c04180e700555af605c96bbad6e02a2b5cc0b926ae5ade3f696b5901a06d2982cc25186e17dc6174bb3a60a3132557caaf17655ace036806f06f959f6b3e8b4aad63174c2eb94c10206107ab54d6a91a0d5abeb538c5aad5b112c2248d26ad5709b45d456a99a3217dc64a56a7989a17dc6314d119a2234d2b30c1352cc15a96b3d89428c0f17542ec860698ef33ec2ee8c76822f045cb4456a380de15a2688cc9b0bee3442b50c7950f79500ea019472ad3f12345d4569d847e5222b4dcd351a0a17746415699a632318ab44ca8d169d59d633b871f2ce944a62e985d508d244a2acdcd132b364a9ab43c6651ec634642e2817718c51b8e23186e2ace311acb33c24124054d462e985d92ce14d3e63c8be3090e31d294dcbf1091233f2371c6750ba619942eb849f0835045e08b916d0ba617645a785d5167a5a1c37196672b8627cc9a8929b269e29840e88c790b8231f29a7d34f022d5a0e627826b18a94a6e08b929b0dc645b42e98b4f0baa2cf4b439667168a1d2439489f30a9211ac3b5920311f601ac85c943b1a2654845305351822e45b42e985d9169e175459e96870dc6599cae189f325361b84b41935114c15a0e08b86652b31599e2ea8b450e92174c59e8729022e45b44f9868f195e5a0c2a4876b11f642e468996670bc15a0e08b916d2536174c2ec8d270aa62c64b418c812a4207b2b41d16d13e6174c59e81d12ccf09acb418a608dc717542e98b3d2d0e2d3c37185490baa2d143a485d3167a1ca408b916d13e61dac47d90b91a2629849a7d4c1263b040c899caf715c7163458c46e38dc617542e98b3d2d0e4a6c6938ae30dce170468c4ae38dc62d3c08b86650e1a1e3ca5a8cce8dc7174c08b85d50cca1c34371878c822f2d442e985d5022e44cc12186750e3a199438686492cce4d3c235850d09322b8a899d31d022e5a64b448321137a32042e98b3d14c207444f9898f22654c7608b9699064205ec98e5699ad1219dc38f8ce92d325a6c0b783a328cf2d44a338ac4ad375a2408b89bd190233a433b86652d355a66b448ce9022e19dc332832316a23204b4c969b97f60a5413889f2ad33263c33b871f0bb2175c03e83a3158a0eb44f980f7012e00aa9a7c5d30baa090c9a7569797da335c2438cdca69f1194324531d822e5a2433b8665137a4c749a78295052252d611f91e8a69f0f145a890a519d13ec65f08c4f04da312a08bd34f022e040c58c968129690cf611b8212822f2d4419e8117269e19dc3328fb10522028457b96810b162cca7d8ca6116a2174c59e968913e6344c43c890b1ee5045e19e934f0cee1c7c2e986650e1a482408b832b167a2d4453080e520263ec463881d113e6589604b82949f63298433686750e3e1994a3383af158a3ec44f9547588d6480a08bd29b28ea0cf408b5475a4124d3c389871f28ea0f140b880f702f643ecb129695833e0d72b49c233203551d633b9475269e500ab37c06900ce480a571cae31631))))) (q (q (q (ReplayFast.packedGroup 6 0x1764b458c5f0ab2317424f8453019601ec01580e101ca03d407d8c2120b24c34091821b048608dc1208c4b18a23134627802f066a032441845598bae174c080968b18be119420d84810baa304437086011f3a1b8c5f0864718b6314462789b1043600ec2248129113d04064de81010dce118406884d4820330445f08c4f018219dc332810105223ec463185d50c02316c225803b0ba6175c230841b0902034462582290cea1c74b45808318be156461e857d18a204d45d48faf02465abc6108a070ada06846304a7198ae280615a932a937b5a2c9814101a65a314463181010ba61764b45808318be1da44de91d92ce605f24dec66d0cca4d143768b46820300f438e85d30bae118406893f50836280411d89bd00e204f40804a0198222f842e985d91402098c9a881ed189e09bc1938c5494033144b458558913f03045d445598ba6175c230841b09024fd427c8c1117c2175462f845702521da40418c3d00ee024c3f2889f0ab216d42878c611fce316c28a81a1184115de056857718c926de1218fc09363174c2ec82632b863ec2263c6750ba619942eb84c68aef15dc07347af8baa00f40208c131832301c2fb89b68aef306c01e866d0e26272c0c7818720c21ebc5508d30898f106c0ba849e815b039c0568b9101ce15dc9fa8461098d252634194b88aef039c0528577134924b668c84a91a1915de0738c11014a5b4c073968b0ba6175c230841b0902304406d85d50c02029438986750e3a1c342a185770fca4f645f98bf717ba12bc28a8bf902d213542be8bdf0b6601e4b2495670b0a26d4449457781ce5a2c2ea8601182228044c086750e3a15dc3898543014a174c2ec889302ee040c03089af13624c840f589490b3224b40e88c7e94031ff4b4585d50c021c7438985430266174c2eb84610836120460880db014a19b433a84d502d215f42d981910f62224c0bb81030dc201841c38a0117be2fcc5388bdc940300d40168075016e4f643f0880518922804660941b1a1931266198c4901c6051467a838b19c1280605b802d0266036c01a80a50cda19dc3328449192250945008c29265a3ebc6118c25037a32cc37182430582309c148807104da0a7c4914cb3984a209461b930524f607f414f832d2932309a648c13301b6174c2ec821b00e2010464890c3020607aa648c21b24052e462ea860118b612a462e85d30bae118420d848118222f849ec87e518222f8405b802d08c24fd42e985d92d16040c62f844917223084a12821b03d6312c901822918c52e4607c80a5007e59dc80940ad81ce17540568b910c02316a62cc6750cca127a5c8c0e70ba6175c26384611822106c2408c5924262fca5aac04301f243ea4e5c14d2695131e07380a5134902b605280e7098e272c4d285d30bae118420d8481242630440568be702d202ec6088bdf16aa2f748f387f10ffa29c25aac0a52d9d1fd641487f4815b30440528b9117be01e4056804f16aa02aa056cc11015a0a64b498be5054a2fbc0c48bdf00f22f745ca819117f12e562b6851724212e4660887130cda19d438e93e302fe06140c18bf90f6e2a82056cc11014a2f7c03c80ad16ab1fc43fe8a712d9e2f72538c0e3244e5a2c5fb46e38ba617543714a01889250624e5c5d30bae31742308c1108362f8424092128dc71b9485946078696181a263c0a5096e039c26386e3134b05d433a85d30cca175c24f841f0836018c449c0f917951b8e61e816f096e19d42e986650bae127c20d84630b82317a263c675096e1c7433285d90bae04fc03c857d098e16442c28b53133e578401580e113964dc2263c5c10e3a19d409f857d096e174c33285d90e1a131c5c88b9522da5ac43ca8a0114e207b40e88c4b18fa05e437144c78cea12dc22380bd0cca17642eb85810b06224c2638b55093e578464889a5171203e40154c918cca1c345abc17b0f292d562e985d50bae107c20d8b5716aa2d6c23286172d0d224e44987ed279d31662ea8600988f34d46598d1c985b0cd44ab4c118ba6175c23096909543045c389871d0baa18042a38b8f171526064c08aa10a22144c6174aa19a12145c6194a09a43202324e5d2e3028d058e22e968e81cf039c67f816313965a04386871d0a1a31d42e18c5893971c4c38e8921807e010c2a140e782c6143c50485d5261614ac67d9315185a272c01e8041182232445508c59023e02e465f8d03089617dc11189210f9a039c3fc8c4719af038c0854cbf93962fc6030806324052a864e58041192201840318a09261633ec33a871d0cca1754386816902ee15f43ca89b70bee480c68149cb82c6199438696811396040c07c855b202658dc5508c5902ea05dc5e58bf12642335c3ca94072dde4a6c652c9f713f92a864e580f9202601cc0b18a090a5630b4287811f029e311c071921102161fec84f8aa117e202fc2c1808e9543058c504852b185a047c28789cb01f2404c0a78c4701c6042c3ff87f32c6e156c9858cfb00f630449e78d0b19f9272e0b18a090a5630b4b4081370a1e2a840708c7518b2272c08f95fe93975a0409b86750cca21049078163141214ac616968118ea31644e58d050cca1c343ca904d02f632fc5f88335017e58646484c758cea19943868cee9543199480981052c6e0d8c15c49cb82c628242958c2d2d0204dc33a86650e1a437c3ca920f02c6) (ReplayFast.packedGroup 6 0x2d401f8131211a01c46058233180e17dc5aa8877236612046854b55837a014c0288829103a22a40fe936106d218d256bc04128064234904486b809e014c43542b5856a00f403d814d202523e605683fd18ee17dcb4642b5807a01ec8098a4b2dda1b8c2ec85d323b2011405a871f056a02cc14c88f916aa5b7c5be80e1015a19d438e85d5183e308c6128c2f260a06f41f6927b157a15f456b882296fb01ec1684b55949601ec15a86e305a230da56bc0ad0062174c2ea81bd0bba1f1c0a18bbe8dc711a437142b580f602d415a80b290d72b5c085442d87da10b215ac5d91496174c8ec807b007a404cb76805105320ad45be880110d620a46208c3f16aa4f525bec0e114965bb401e804f016a4c5c084850f2a0e2df419b833519e232f4913823f026a423c67a4b7d81c2323c6498333244e322464b823f27a521ae52582b5053201ec0bd803d20260384b7685d90ba647640298051015a20043fd8829100e21cc4358b55191e32341c58149028a160c2c0800d08012d562ec85d323b2014405a8337066a31cc65e81bd047e44a409a81fb00e233e422d85f719e121ae435882916fa2d5463993d5191d2df664693d518e12d561c583d0904f209c0844ad78ffe22042164a4b818a031c65480ad149613f46558467026e2a8627c85689497315c604803d00f6404c07c80c518ae302405a803d00f6404c33686770e3e16e4656819b034a310c1d28ca301660afc33b85d30cca05ec07b8ca11fa60e2c635828f14962b5c0e889dc81cf174c2ea8d00815b039cb4580ac937b112c3ed489f8ba6176464391d9218520c69ef87d48fd308b4112822b19024cb466547af97c64cb45f44647845e08a4661932d18f10b4601f96f281eb1cd4ad140ad81ce1ebc23280ad182203d490140ad8f5e175c07385d308ca106c05686750cca127c37182d10b8632aa168c831015a1ebc07384650cca174c2eb841b0cea127c3718c572766040c98680f9090203fc2ec8647113e00fc0158073011e1fa4420930d2cda0b44370826d19050b46b3686cd05a1227e07387af08ca174c2eb841b2766040c98686650cea127c41880ad0dc6315c2408b7d0b8631f413687e30129191e37185d30baa086c8128225043e191c636955118d120c65c880ac8f5f02b407387130e3e2a842308c1127ea03fc07c87af007e2d546308831016a031405f807117b62f9cb76823f2d2920c60738aa1182211849fa80ff01f21ebc630832d0bae176401f802b00e6174c20d8481015a17544188055024e227c5fb932d069618040478c7d192e478c3f281bd29e520c60738aa1182211849fa80ff01f21ebc630803f020631244e585d70bb2039c01f802b00e6174c230841b0902304405685d521f60344300807116fe086c2e981a1137a3f4c4188c7f0076170c68449bd8e261c7c1ae932d106226f463fc7d5213e023c5fb85bd17f1318601f934d023643ec0d09400989300fc073846127ea03e4608934d2cf12d560738aa108c24fd407c85d70bb21ebc01f802b0ba6106c08180ad03660294b5295e28f5f039c550846127ea040c2e985d70836304433b85d916aa02943d781ed21c259ec74247af815a1754073846126263f9c5bf8b7d262a30445c880e7182220c405680b90ba6175c230841b090201d49ec87e50fc21f643f687af053202a25aac0e7154211849fa80f901fe02b40738c1108c217549898fe716fe2e445aa80ad017e00b42ea80e708c24c4c7f393150ba6175c20d84811822176401e80d1005601c4039821b1891315e06280bf17cd31265be87d5213e023c5c8c5c317ed2dfeb568d0908ae34325bec127023e30ca5aac5c3182d2a8698780ac93fb0b1c1a581a6937b00ec01c8c92936303dc85240f580de018407a489f824e04946634831805e00b45f147af8436406c8614577818e4d22263caab0c2e2aa220fcd2726a6343208bcc892d7e32f2080c5d302025b1457641018ba617545be8b7f0c4a2dd207ac5d30cca175c9fa841b2bc203e480940ad81ce15dc07a8101015a1ebc01e80cd2d1604cc0bb81751062199438687952d021c4c33a871f0ba6175c08b849f098e227c20f806f2dda040c8eb96b32db20d9208bc03d02ee59d409980cd0e2619b423093f51f5e06340818187031e4d0c3db8117154233dc67290a52145227eb3a86750ba619942eb849f083e040c44f90a519c2170466e489f8cda1994376870d0f2a26f444f89b1169126f63328675093e1c343ca8ce91a3232bc5fd848904de27f24d8c5d50c2e2d0a44fc5d316751ebe44f85d9007a0334099817702ea20c42e987af03da17542eb89b127ea01c407c824500563ea405882189363227c0bb870d0cca1e5433684610dda1f0a44fc1770e1a19943ca89a5113e131a4d2c6e70f85227e0bb803d019a04cc0ba88310cca19d42e985d90bae01bc23082df093e107c07c80b1005520c633a86770ba619942eb8293052a4c8411c810300e2107c230849e8f5f1c7c2e985d90e1a040c19593f500de07a22acc18d031e1eda056c10101ea02b407386650e1a26940bb816920c205d4230879527ea224c5aa87ae820303d42bb80e70ba6175c9d98101134a224c37090408203039c07a810108ca131a080c0f5019a15dc073846501f71b8426a40f58aee02b40738c030ba6175c080846508364ecc01e86750cca)) (q (ReplayFast.packedGroup 6 0x1c340ba816f02f630f43ca857d18aa0e8c08b804518ba126405e84851806020c07c80f702722b2c1c58a708273315409c83ab156104e6533858914c90116076800f02ea17642e9811723b2312c0b78c3d01c61c7c33b817b07463154332870d0f2a011405683fd0baa1b8cb4c8139180601e4b6f8c5b07da0ad40ea8c6505a23134b5781bd157a0eac3e542d18dce17642eb8041280600ac90480972d390ad62e985d50bb22f3c0d388ed2d5d0756007817501da05ec62a80f902de1c7c33b83a30e3a19d42be86650e1a1e5415c80a1136104e62ec85d323b202b41fe81750dc65a6438f816f0cee05ec1d18c550cca1c343ca85d52dda020cb6f96af01ee2af453a83ab179d045e007816f01da05d438f867702f60e8c38e86750afa199438687950e26174c2ea85d9189e02ec0648c0318ba020cb6f80f901ee316c08b8139265a3f4c0f6930d06c22ecc81796a72b8a2ab209cc6650e1a1e5433b828f18965a0c501411798aa19dc3328117051e312cb4189d1140a0eac4ee41178e261c7c2e985d5265a3f4c986836117665abc54d40838bb2175c8ce400f815a0ff438e870d010603040ea857705a2541c0078ca7184e32ac28a850d015a0ff433a866509420ad2007c57703aa0b44a838083016e03b405a80ad07fa174c2ea86e3022e003c19694030272308462f8c632d5e316c28a8bb7265a4c62007c11703aa020c05b80ed015a0ff433a871d0cee1994386800f00825a4cb768c030a1a4cb40bb8bcb2122301414a8c0f09421e544d882712c01003e08b85770dc607541689507010602dc076804f00a6014405a80ad07c604e462f8c4d2d5e316c1f6851508624f04441800f26c504e609c841f29324d0c60d441f847e1c4c33686770dce5a74173916d266e544c3df43e38aee1b8c0ea82d12a0e020c05b80ed0e261c7c2ea8c2118024c140c68365031e260454e41178aee1b8c0ea82d12a0e020c05b80ed0baa4824a018117083e0f8c6198c3718524c142bf441f8c0e31421f1d20928061b8c38682d12a0e19941f1841f199e26943d7c1770f29107e2e985d515522aac54f88f9083d181e2ea8c5f18c65abc2bfc76915550f8e9a8916d2412500c37182d12a0e17544d28ccf15562a7c8f185151302063c6094117a412500c37182d12a0e2ecc08b83e326a245b44d28c39066a326a1f1c5d30baa15fc6198c37260a0f8c5be457f8c0e15fa08bd2092806302c0c681168c0f02b41fe85d3066a324c64c968d0a2a1da45dc42d18e261c7416885428aff331c19a8c968aef075404180c1016e030c0768c5d182a32a4b768c951a2a30c4389871d0e3e06346798365031e0cdc68b85410a2629fa0eac1d50106030c0608ca9016e3054b7680ed18ba02d4389871f0aee01bc235845d1a325aa42bf818d06ca4eda2bfc0830186030465480b7182a5bb464a8c31015a0ff433a8665093a174c2ea8cc324120cd45538a8f0bba0ffc9a796db153515deb768c95007a04ec61880ad0ba617542eb843b211a01c466192090472090419a8c791a325aa42ee8aa683ab02d405683fd0cea07521f1c0ad07fa1774b468fa5066a308a1cec6750cca128215ac48d09fa2d72041c08317e603b45f082b52616063c5ed80bd17ea541c168c45b26250ad60418bf30e261c742ea85d7056a17542eb8440856b1504079c45d0875020e5ee80b5015a0ff433a80830a2e14545fc8bf7056a2f6c05e81d517e9020e05683ed17ba03cc5fa80bd17b6020c5ef80e305a22fe4253886a85a302f45ed82b581da063c5f040f381da2f8405683ed17ba013c02980f317b602ec5f386e317f605a45ef80e302161fec3ff8873110210c42fb8be5280648241b387af0bba46cc2c6840481e703b45f084230e261c7438f870d01062f7c0c78bf90a8e15fc05683fd0cea1c74332870d094222ec2b68bf70a1a13f45cf40ed80a602d405680bf0172292c079932f17b61b8cb768bfb17ca5b7c5f983ed0bee03b45ee808317be038c15a843110064c5a15ad6df17e602b41fe86750a2a2fdc0eac46726b903b605f80f301722f6c01e80ed01e602fc52580b917b65bb45f2932f0dc62fecb6f8bf30bee19dc38f85d517be07545f683a3157a0e2c0cf8bee83ab03cc05f8a4b01722f6cb768be5265e1b8c5fd96df17e617dc05685d30baa59cc5f185dd166903ce06382b5149602b42ec85d323b231e40ea85dd1a3209042bb803d00f6404c05a80f300e211ac98741d5818e176452585d323b20ad463c85772dda325401e807b2026038405683fd2da2337433b871f07c633cc1ce81d5102e181c1688c308c0f013c19b926e83ab06f402880b50ba61c349b081d504c60ebc1d480a3277a2b821f1ca4b056a28042bb42b58bb2292c2e991d9017202b42ea86e3056a306460285dd2dbe304c56b8c1707c60104a0188ed0f76181c6058b7f0ed22e64215811917711eee0d9807d034d0f8e05c82b515ae5b7c60980ad14961b8c60c85d90ba6476460285dd016a301c2fb8b7f047e19b433b8c1b0dce5a74173933522da0b1c1f187ba96ff305c60c85d30baa302c5bec76917992b5e05c82b52dbe304c0568a4b0dc630642ec85d323b230142ee80b50baa119c5be8c0115ae301c2fb89bb211a48246058335154d2df623380ad01720ad4b6f8c1307da292c3718c190bb2174c8ec8c050bba) (q (ReplayFast.packedGroup 6 0x69a7d2c08312253e760e4867e9edb16bc9264f678cd23c9e0a9939c9d8711eca814ebf8e4614341fe80ac8c2f185c689415f8606057c1cf4e9186d21d343b74e8985de2692739c6372b1d39b613583091399396e12893f69bdb11946cdc3f3083935469ce857d01d60412698c0770289345605f931e9a0b08fc11d828c91631a6436087b90dd10bde005832b05ee08423e9c4950831195605b933a8b5700dca16844922150c3e3a3859b0f31020e1d58654808b28640228a1f17b655cc50e40459a0a01145148a19050a2f6c46c8a1d1eca163c2c889d11436161450b8a2b0106287a022ca19050a011446c8a2b1eca569a022cbdb143a011450d858d0b02285c9f98a1e808b1abc25f894907fa2f6c50e873b09ca14342a48045143e16aca6540458b02286c36685db008a1f0c39d8a1908e61abc25f828517b64bb44a488d9143a1d241fe888909ca288c258850d2292108c8a34045808a161451440458bb60c3c50b86250d061ddc50c84730d5e5504508900d0b9654fc1e18a15138a092c022430f9442189434187770b9611c42c3858b143628a418795b9205a0eec50889c5142a344c12588b10fa61abc50c4d09897a2862682c59914312b365668a1307962852681c0e3028d2b4657882cb142d209e1178ad080170bcc1954009843e49443f880a90012002c4134d01879a474267fc2390655304667d889d112210ac6084cfd88b6501a67dc59b123247048158b0499f30f0452d47a18d661e82118c23129c933de0878f87273101fe03f80a2840f081c31e95568ee31ca4967877099eb180c7cd41f998d61fd40fc4cf38596525a678c7772a8533be06e88af08261352672c0a129624582670c4950132577a667c47507f5332e19a931e998f3a4474485f71cd9134606b84d09983350c6bc85151ae932fe11d837c997b00b4018846f0d0e12f42474cb39ece3fe48074c979f96523a61ac3cf192d301e0178039186a301a656cab107562932655c0e30289329e1508c6a8b471d5421586b50b4611cc26f8ff5096129d6653848d14e9329e6ac84851aad325e0fb8c96994709bc1358d50994335ac1368e8699371df4ab44c9982a20f7ca9b4c979fe63fe488b4c93858a4daa648c5cb0e6a0bb4473479f8f3e58ca647c9012c693236233907099130484084442180de12549b781e30841321e24096428ee71dcc80c4c83805e424a640c729259503d634780f4977312f45dc457f849615fa63fc3a921a931f601f96a498ef1764a4546fd8d761bf2276c5ad09d931ce1e494d084131b24104442d888a10b2013c45d004d0b4615882d098db08749ea4a8f8f722a3a635c0b926ad059e1ef816698d313848b54c6189c24ab2195c4e10655317e270922e8e171c2c386870f0e121424040462389c2188a62dc69f298d315e3a4916698931a8483f46ff8e5a1bfa3abc7571fd1310e3b994f498831dd4af94c3f8e6a432261ec77729e130e6394929c98671d1c8fb4c3188d24302617c03126f92df61f793b8890f11ac1208d36800b121c00387e5011e00140068b7c985317a460ac60521f917a627085e88cab1f3c7bd82ef252619541c7420985fa0f9412b8209182a0b1a613c76129d5177ead390dd0bbd30961dd84fe9847017c021803f00c61c24387873b2b8d045e10f911d022d3086384870f0a85307e6f684a91be1306e2e08e5a982f0d443914c15a95e1d7c0d0836498273f5481b4c0b85e6302a608c6b90b42137c23985190b8212c2607c63d21a1302e3b291b69813118c9164831805a20c2603c225053a4f52602c3ed088a101218dc235026a0c6c1be4c03889a00c406381250fa93006283813727512fe62838bf7826e553a1e8c109297a0f425f9c7650232150a5f7c42b23e92fb603480670c9522f63a586af0856186c2fc88bd09612fa61ad91ad06bd241e3938733120d2f9e233925697cb09c413d4be3817e4e8a5efc44d08aa3c9a5eec1310a4a159a5edc6830e96153c8f94bcb916a213c3a683692c060ce430a94a8977311bc35784b0976f1a2412482cb04ed242e1d482ef03a21cd4485884706252a76176836915392b6e2a9854b15b52ece091810a973f1a9c149c28d052607040f54b9982ee05c40d34b91807e42d2013c52f2092009c21e4b7f804611e4af0922909412df60188487089a44f2570cd9b1d7e0a9474a4ad79b6a3c941528eb0955b1a14555c3c9230d2aa626d89a4954f3af46ae82711ced2a7e34194ba953b1cd48d14a9b83a23a3a547c6990d821baa303c68f0c0d29d62448ec294e30bbc9024a6587560f34126963a8deb0eb437a4a4b82320d6a504c91711965832502c6ad0d0a1bca500cf31091a35fa186c36905da0c324eec59b2b4d27462d093ea93634d7424d49a58b9642aa4c0c26f1ce523e62a7874b0edd21ae24393d8905b387472e85dd1c9d207e09c87fe8f9710ac7f147bb8e92186c84146e380ea02dc50492a08c0f172c3e9882d21d915fe68983a9218d15de12782e8883f1d9427082f320450f8e020803d0cfa19c41634091818209b4a11881f103621b43f291b3001a0242168c0cf2af50b3606884d0856b11647b641d582be0c0ca394139805a00d49914117853e0b3207bc9430a02142439140838b564922022d4b71a25003e076800f008a05d46104045801e03b405683fd0cea1c7433b871f0cca) (ReplayFast.packedGroup 6 0x26062dc85831302277a6c0c77d0f4a14048f8873b1c2205c47b186650e46514408180f92696141c6a781372b72379436681992a260f9469c82e1060a037c00d81c71d2609146c08071088638a42e28ee09c531b341708e289c2303e4283850123e256e439d87a51bca4d2c08186cd1f1654a4a8983e51c223f0e06896689c231df424d8e2925da17140628e109c5313e48608dbb0d9e20b49014dbb9f8634f46dd8e28869f071c1a78304a1833ecc7198e511a9637149288e2a9f171b347c582e09dc34d8c8274aad9d3212f453d8b07149e2ab45594ea3a4c21cfca1885f324b6198c8be4e99942e2bd453c8ab1155a29326f2c73f0d9a141c6ecd62f0be52f7e9fe8bdf0596160c4ef4bdf8b06285a5e6c45d2181189e2238bde8c3b189c317861d179937366e68ee11bca0cd47514dcd9d3237641988dcc9d330ccc19b8e989c430ccc19b8e20a6ef0ccc98f4e119a2e1c8c18281c70b7237c47778e1119963aa268bc5b91a2d4dbe33596289c3f1b343218e1f0c3e38f29b1c11f024a37629a9c75f17d14d461138e8aa3e701e48f950cd8bae4332939d28b027a49ca992c625264948363af920ca69f51443e1534ba6961b343e1873b02f64ef29a6c06f0acd4836065807b24194d2e9a586cd2bb647ea7e9d2f90cbe3f4a6c0c0371b014d2e0b79528a693192c321823d2a314c263ae91d69b9700dc6e551e5818a4792939c5b10acd36e61988db8a1fb43f48f2522dad6a4c5a89ec11f2b2606d287ec0c921f939f6b7c93d8881311442ee84092459001e0039273001939e6116822504563b9c73e4d7180ea3f34b5d880f05964c226b7cd710d9e35ba715cfc30d9a38ac0908e79099a38e2715c4f9006e003601887d90fca12349c2800d227936ee6a38e2b1b763ecc0028e2ca4e71f949394ed99dce3b626adcd5b03da4d0e2ec8722a60313045264dc9a7023722773c21b26023a4a76cc227045e39d273cce290d9e38f26b0cdd91db23bc47738e791ac200dc08f827108a208a405f969ea33300bc2ee845123314cee3be87232a8e19fc15581c92cad372e01d80391b95360601c80351b01387e113822f1c3d4cde020823300e1102620487e49e4b1b3456392cf1c363c941c58f14881321d4204519f8cd6095c127919ea65f030c05b8daaa59f1b34967532d854a1b8a991c07526ed47ae06391ea8c53113420240058242001230fc6310c52187c5e6531380624e02812c03d20494c3e9c380a2a60b01040385303ab7247c2909d2131e96112c79b521388aa111c79f4d99816e030c6cc4d8d9b3a484c6ae4d3d9a7a02fc0638d589a7b351c0618e2c9a7734ec6c580b71a8d34e669e8d8d018602f469c4d8d9a9202dc6c64d3d817e031c05c8d3c9da716e476952ed8b8a16e476451eb817236aa8f2d1eb23ca3662967d1290c4a560a965d2cb1ced34ee05f80b91a754b2e9b08e96a55f11ac2b352ad8b8a3b32566cacd2d114a862c8929d8b0a2baa94dd48d07f52b4656889dea4f70b2c5135275926e0b2c495526f8b322c12934c4ff0f85440612d9101058143f605d8d8c9a1343f436682cb1a122b4292bc64b2caa01c26f0c49526f13506021845900e109be6f08d41091209bc4ef40ef8efa4a243d280ee9e8717142e18f42a45f04bc9175251818a032472e522f8696046a916c26d0129360e01a8d82a45302ec0608d38a41f02d40da4d7b8b7235ea906d5130165480e4f482cb1441463e150918ea3ef09bcb7251f3ad6e02aa8f1c0db2cd126f601d89bca3af1f0c3e093e71ec54746071920ca36f117429791b38262159a8d6c03122792a562cd85a1152a2e4a8d1c5990b422cca8cec7ab0f790d5e1ab9434a32b12a49e787f70859463e13786e29d3717047a74e9589c20c7c3914e939d2a3a4c116821f1d353a4e74a8e9304463aca74ac221045e08ac74a51879d3a087c75a5177845e53f28a9d3d108d6454a8b5c2330421459e9cd836ea28f46540155129968e130425f8b58a23b1d842a1433986d207dc19c510b9eba51748a6802928ed002614f8008982f149460b50fd8982277a876c1770f21437e86f8489090a35ca86fcf2b091a35da86ecd9d09523b1a253d65d0956129c6d34d55844e08ac73b4ca1889a0012553caa71aaa328286acecd1d1a3bcc7368f0ca1a3102c01550c98c86117c3009482a18f1ad495750b5888a00c401a918ea1671d6c46f46f9875a092c34986f9071d235e56188d7151542ae27085d50ec64aaa37ac24b0de9428e2c193d8a11f00f484750938382079a83fc7110e421432838c4a9279e1fdc217504d81ae118493a40fb88d203ea18cc5eb06321c8c2728dec8fd722143f54fbb8562507a1f8c1bf0566010423285eb1f7609f480a83f0a08304ec2b0503789c245da7fac5991e913f8e21588e7112e3f8a010c0211fe938966c68e25053e38b27efcfdf0cd24e72812c0cf00e1406e01f804106b540660e482611feb007c1824d67808208dc0384d5b838607b2651cca31fe928d635886af0d5628d24c0cd67130209ac1388d5a930326046a94ac984e217744f44ac79592130425f8ac69ff3380c70986cf1c353fd6740826d1ac93fa633586632d81353e018802f005a353a5cbc2a10dc50ce63a98338971f2e3c5cb4fe780de3f560358560972f2e2c5cb4fc18d2a33c21dac4e105ea0ed49fd4fa9a656)))) (q (q (ReplayFast.packedGroup 6 0x13ac1fd409182060014048852b01de001409880910a564abc0e1464d979e189430d8585177d13462c2859116dd070e04880050a5604c43d187ab01f23e9c0d0850902061e9c5e89431007e1df43668bcd0ace0b143e196f5114e01bc22195b91a8e38a40e1835301ee199463e8f6283870cb487c871f05fa070c9b786a51825070e0e18d4923ca11fc60341c3857a4b3c9788d0915c103be09892af0ace01bc2318fd30386009494480ee83874ec439f81ea81df00940e1811b0ebe0d72048c091000a04c43be81030d9a134428380ef1fa652cc284850101f21e2c94440ef826211ac986823d0c9a1cfc07784e51a71134604880050efa040c36692610a12140428384d10f1714c43e195b91ac2356a268c1030d9a02449308d830a0e3f4c07c800502623e9c3af906706ba44249a692308537438c58342678232159a048c00502621b3428387b7012211ac28480f9251214bc6ec940e81231edc002813101f24a242ad91b7114e141ca1886cd0f8626040ca809128a205f4268847f1e8e16e472e4091820600148db88a70a0e50c436687c32b721edc3d487a5130202441f3877d07be067c07c94cb02624a2428784f902f631f43c580f7203219fc236847f16ce1b341708a351da6480c9fe85cb0d061ddc36888db070235ec13385b91b61099e133829b0dc52d9e7338e511a9639546c7848d095e2d9a048d5b9026203e494485090efa0d54a578c1705c2199433a80ad1ec652ac0bd84cd17ea32546548c791a3212340484981896e2f4c0bd945113012f4e25b849b13034b3c4c085b71ccd1ede28386cd24c21edc75186428f6f141c00286cd1b8a156c29887b70cc619c469e800524c21edc364877d0a02142433687231b921b34266943109f21f0c8eb95b902f636045e94dc986a6071c10c4dc5800a46dc07c85010a12141c9308131007e1df42b3811b2dea1d7ca578f5920ce19c4336849907f61c8c8d38353029e06b49068dc4980f3bc478d8e8b1d563b2c0928c069b8b50c427c86cd0f8648ecadc8bd39b76389a5e8c46323652f3e5e88bd3179d37062608af49a7b128424c809f09a92ab655692f0800b00143be81030d9a34f43d187a70a0e14242808137179a1f0cadc92f91ab6184c6b04d8b94ea29e269ec1371a7a001408186cd1b1606ac0b887c323ae56e43ae934d03dd362e28380050d9a34f49308d83220e1f0a6c1c46b20953586883846b269134f6283800502061b3428485011a79352623f8e5c9a7b1e943be8d392bb6356a69cc7a50efa174c39181c30f86189eadc861f8d3e51da2f9d3b124624d0a0e7cbdf25d906be2c18a78800b040c0029273035d008669e8de4800b1b340108005269e1332002c021035e4d2c3668507026e2f340028d49039e229c30e817d1a7217ca30ec61d0c4e3cd42228f288be7353c2f9861f0b8a4d446b045f38b8a17cc7704d478f8656e41744005a69606bc283802102fa34e409b8bcd093613e43668e4d1a8e35240e788a71c3e00126a4c0210d9a49a26a3ce4f1a9238e46e08e251c72089c70e4d39833634e2494c11f024a377245ece511a96371471e8fb70242001a416c03b1b0517ce01d80371bd500860d786cd0f861cec3c585070be6073c01085b12de9073e235864d281e01ac5e64021a69600840d786cd0f861e2c283849b1b1634f439d85f31a9e16540818137179a229c71481cf0b620e6a23fd32526822ce21cdc56708860e6c99293811be50e6e57f8aed16722c7459a846f1179073e08186cd0f861cec4538e291ade34f424d8d4f2b72189c9678dc91252413a010c1af0d9a1f0c3c5873b26960eec28385f32b72040c27c850101f205c4168855b073650dc01081ce87374904a4442d18c8a351a010c49b0d9a19145e685c526c600840569209001e5b5ca01931517ea430c00640218d9a0b843d387a30f560084168952880431df4391835b2676433401085af08fd073e283849b2b721b343228bcd114e1cec2f9810309f2387c7d98171000a126c6a78d491c3a3704727882d1bfa394c246803713d201dc07183ed180a29a40e792e0800b13149678e511a9637140028e3c835f0e6c71581ae9c4f1b342668de51c4e38b472e8d491c3a393c204c48d0811389e96792f11c9238cc14e8e26835f040c1bf9327295e06ba715c10307360f941bf4e298d9a190c73c861f1ba23aca6b7cd6f26c5374673c8ed89adf047c0928dd10d9e37726abcd6f1aad38960908e11891a001a69ec0c51a79379669e80c9018235221cdc39b03561b346f2817126125bd26f2cde5073606ac36692610c864d2c8f895b91b02141c24d8d8b02e236ec14c898109361b34321861f259e4bb46b08ca32d8d36ee366864325da480c99289809b1713e47d990c11b761b3c7278d491b8203047154d818c8a0b8436487b70eba351e16290650acd26062e285b91e8d0e6e6f2934b0efa1b343d291f10e7656e41cd8d8108d61934321940f00ce01ac12082370baa4abc27284371f3e13547088507299605c424d81992a26351c976898127f9351e24d8d471a12389465189c49a8f29d47168d471c62592c6c54e118efa4d2c3d2839b0f52040c0be938d0a0e03e43c5849b1c2254a41f28021016538463be94af22020c1423f8f9c87371cec1dd8f6302fa1994280839b0e4536068f886cd1c2205c4a2884cd1b01) (ReplayFast.packedGroup 6 0x24045704e1d89361a9489c849f08ea10726f9cb170b0a2c326e9c1c5042103be077855e9b631b346e9483f9b623b5a367d6f50a0e126a168c0c5245103be0778d5909f212043be86cd1a8e4bfc08182d10f5a06440d181a507be0f9c7ee8c791c3a20fc09b85070a12140407c8567255e2f34391914908263fe46ee834f1c5237cc71686cf1c490b4608180ef0d9a4bfc6a38d5920ee496c88185072936126ca9d817b02ea028487281ef05a237742e290d49c5b3be476b8f4b1e7e3cc46fd8121019230ba6efc11f024a377a712cdd51d9a367476390dd1d8a047c85a4db19d2e17dc7634d7f813e06e40be4d578a0e371268ec6a904a20a424dcc6632c1120fe8f290fc81a7036c069924480133b347568ef31bea36ac05d8121001120b619b83351dc90e6e6f38dcf0662377a077c0ef0abd0a1e1108e9e84ff0eb455e4117900e051a077c5af04fe0a1c09b856722922f3495780f90a021424283817d0d9a324c0818d59205a1df407787ad034606941ef83e72476045a077c0911ab247241cd865f286247ec07781a6898f131c5c2861b1701131e26885851b610a1e92184632292351c09d92af0d9a324c081827f1ab240b404885af0316063c0c891c9107e0a1c168865f07373c9423f8f4a850f47245708286851326642c189b883930d3c18281c90581045e6f5882d1cbe36ac68e8f371bea3b3479591e50e46047c5ef8031088a0d3c13181171d590a1e6f58dab1c263c3478e8ecd07165bc213fc55f07361b3464985af026e159c8a48443255e351c28485071ab21df436682d118f247a4143828925fa501448086c907ce1e343898fd702ee09fc7dd84c71d6237ec6bf8f4b1df239ac11093cc8f1738b486f8be287371e2c2af85091ab21e343538663227204dc2b391490d9a324c2ca953b1c4a063c8fd8137255e157c6ee8c011aae00847eb85091a8e47a40818e290b8a0e6a712c55f0a1235643c5878d0cc654ec7eb86a71fbe1b346498137255e3892716cd5d1afe1b3c6bb4e2582ee2e646ee83e7155b1714712478b9ab21b346498137255e157c2b391490a12351c60085af02062ab40d081a502f605dc0108ddd23d220fc3c583c5237a085c715478b9bba35bc01092fd1c521e2c715483f92024d4a3c5c263042e0a643c5883f1dad38ae2e28df2955b1b346498137255e05ec0bb80211ab237742af81030ace45246a391e91c562e641f383e507be085c5568df29c57351c8f4855f1fae03bca9d91bb0cc619ccb714c1780c6017c2b3427f9a8e0b4463c828904fe240436483e7058e305c0d382150262509a713ca4d15da2ac4acd89de992f0f0464b4e2597be3b3270fd6271dad387636685d50ba659ac6234e019aee35c46d54dfd847a45426f9cdf51c263ab46658ef29bd74a846e04de5898212fc5724ddd9f4238d26ecc58f0b022cc26e9d0ff0b0a4ff26e8c31d0e4537265248a51148a13ec52e4d69824235a26e2c17b0935022623c80889b0706a46c181ac9b63186c5b64d998cca19d424c41c3a02a43440e14d8fa5ea057c8a34d8bab2a2c5a3a1c7431621360e09892889b031d2c3a48b1e9af735eca378ae69af716342c88b169ad30cd4004482d806e20b26b2ce931b961f626abc031005a355a6b0c46b1faa192a6acc0050abd352eb7c808c9a93374473c8e6f04523aca6a3c06f24b134f60928c2e9a731a8ca41464d84824092048c13d0121131e32692cf1b9a131a630d32718c25282684c669231532a6331959099471cb447396e698fb189430d8b74982f452460b443f88ba10fa63cd1c72476159a60bc77d2966229c7da8fbc980f0bf46094bd393de274c16989da809749ec4f7400582061b34002804b25160dfc921875f07ca16c40bb91d697a31cfc93b4bcf875e277a5b3d0a5075227c2570c6c9223d2b1e2c18b3087b329bc2c28a6684df0f648e6404b800a09bc2d8804b2292490a204c4bf12d5012e9818005027609bc2d892af0f56063c08186cd0f864bfc92182d10e7601bc2318d6103de05dca288f6300962b842044a359b9a2a145408a7f0b4629ea3d2c66929d11d1625f8a4e898b1a143418b3a84df00140dc87a50276040c36687c32b7209bc3ae936d24ca0b843a29391098a13fca288f631932475c15a936b20ce06340c18175146a2b1c9018ca313be276c4e289ef153e2782563cdd31d6e38047648d591ce2366413891d0946b1b34170912926024bc435895831a12464c6c54745800a1b343e195b904de499417084e50eba59442ad94450e761df408184c509fe3d8c64c8d5b0cca419c1228c9b038e552a262c177000909be00286cd0f8656e439d87a50276152408192af24865154168806f0886118c8a48d6103de05dc1378409820613e40ba840908fe2d9a137c6cd0f863d8c3358bcf0cc65144081873b1c5256e427c9129259e13149808ae1158e1cb451a83e72a260afc0ba874503e209bc3b5803711f622fca718bd1075227aa5e8cd691dba3bfc1b6800c979f0f7ca3f4b679d163bc47368eca881335947858e811dfa3adc060840895c34b3c9808d09146b39d475d83091d652606a5783e526a51ede16589d313d642844ed47a5800a06240c586cd0f8605dc07c8f6323ae419ca1a4091a516159a002c091000a040c133478b979e193426843fb895e5052133c1312516099c1bf41c38056)) (q (ReplayFast.packedGroup 6 0x397c2dc8f48982716dc2e28e688f671d743d942b78d9a55fc01042ab85560adc33f4bff9f0e5b825bfc44720e128fe1f68445086128ee406880f0ff2427c910810a9473038c9164a35a13e2f8a500c0e3262d24a6b428928937301dc9084929ad020ae2487c0c319411e7e356879e91db02645bf483184ae572a367c73b0d9d1f4e3bb950e8f171a2467947898d0a22e2137c75f04dd190e34c956e8c3b11843e945f3843a5082296c4752b0d059e2d78166873317d4b2d4371a036304a1a8c68729f10a9e35882a685a33ddc1b842458e52243a10ac3e1208d073e05f883083931dfca6d41c78cfa512a012d32d1d810086012817b02ee05c4190813d0d9a47a4945826727164c9c1bf912b00c2086c11d82352076139463c85070a12353ca189241004237746238ff909361e2c84f81c7272606ac29394291b96187486f87d50332047c6fd41c78ef6199c33d8d25078903ce51f8a3b0b0a28e2012c17b004903a653e8581150100960128507039205c41cc8c7901d2558c075d0df25422bd2074c17702e207241cc802518f2142489c85070ab6139427c81370d9a040c1dd80f921be03a43b085290a5a4d24714819905a22802074d0df0f1a198c353968522721dec36687231ab603a430a91b50c8608dc30985270a5e06ac1e38e2681d3558c6ee80e9007e04642958305038e091403894d7039d03a60108ddd1ff21e2c84f880f1ade06d2012c39902e2558c15c8177039203cc4769139073204dc01287610a5250ec49490df03320b42012c1c901e623b40b88351078244e4662948f004a07b46a780eb01d2007c4a18021026e45e42b4943b00de11747fc8ddd0a8e1e2c6b781a50fca02cc7ff8d6522a60852079c1770f1204dca1d81c90d9a008468185f32cfe0f0463e8943268a1c742ea85d71ade26e40798546937302b401893310a4e4c5482745f38ef6325a1a8c1770be65a140e4817106a206a42938021026e50ec6ee8d1d0b8a28d22f9c17702e217cc01f80e521f60d422f9c1710d9a54a43e04399839204dc24d84630a0e15a20e4c6cd039213321a8c5312ac61b344a184e1078235c45ff42d18b7239aa0e4c6cd1f8630ec0b88d610d9a141c4dc87c302ee19e46a4839d1a760b4408180f9023214c429580f7073207241a842d1987605c46b084e50a12141c1ce86cd13721f0c0bb80f9020634ec23382d1035214a42938fc524820e641a783c50c262de469c86430be530ee2338d5897ff250c29284e1064e0ef418e8723190a280a168c2d11876334465b812117fd35c63df877d2a5200fc07289430a4a43ec6e846798cce19e42504d6188ce356463c92f69ab304dc2b44d1d9a3a3b342448d5c9a9316c481f4d3d8eba544269dc1a70a5606b25ffcbff18ce35c460e4d1d9d9a43746c64d119d8237541998eb49a071d743e04c7d9dce352263cc6cd000a1f025efc1c907d12de635487a509412d9e8d18b6696eb456c58c4b67abee2c22565c0791a0528fe2c0858f147d2ab64f3858113c528d66ef8e00940339a477b8ed51e5e3cf40628d3c92533d247a98ed491db44e42318e1d2a3922f694f85e0833331f40cc47b5a5f245441ae41e383c62f421a8c1ad03520d441f447b18ada051a367d4512c8a47ea166c3af07522b2a162d017273906669998b7881df1b346ac80ef0332491c63c41998abe06640778d59248e4e3c9958fd70f6205d40cccd5901de4e3c7eb85090a0e13e48b1843f0a921b3436786630cd21ed480483df02060dfc16684811ac21a94881849b0d5238a425b9455078a05f40cc82c508fe0b445b388bd1e0a3bfc4948c2e859b03bc6ac938f1fae491c28491630d9a23b48768cc5227240b4321817103520b346dd8ddc91db3564077938f02061b3c33187b507be491c2838e992dea437a367c10301de1b3c33890090a0e26e43668d5922c614245569109248e28d46548d4717be07bc47646cf81de35643da81030d9e356407791630a0e1b342848aad22120f7c23f878d271e491c5008e98955b11aca418642946b3564077938f248e141c3668177020603e40b88d83155a0dfc51a4aad81a20b340598479094128d66ac80ef271e3f5c92391630d9a00846a3925b042e38ac6ee42cd88ce0b32476caa71c3e27a23d8c16f0351129e253965f2cb917c605e80c91b390026688800883b3076468e45659c663a9a168c2d11a750b1655e8ab3156e168c55c40ef81de05bc16284c7826e1b3c2b2942f1c990e0e233849a858b03bc0b7855f0b5e141c3668c931ab20b142ec85d50ba619b4389930b1c7a1ec462388ed16ea5b6c62342c58d9a03bc6ac8e4f058a39446ac80ef205a1d6c3d6875f0a12141c3668c93030a0e0c2f8847f098e17147a5438382063e6c6a3902d0d9a324c09b81970a920e0c6f58a34858b140428480ef0efa1c8c0b885010a12141c3668c9301de04dc6ac877d058a351c957819d030a50143d886630ce644242f9829505c62ab46ee45f3863e17ca728c17101dd34466fa8ead066a3bca4fbc9f713e12dd686f969b1a222dd2727c19d20ee496a726c463093538f6235940e898f39ac71e84c69c9339ac9678e5e9c7b35342448e5e9acb484c6b24e39817202fc69f4e33866a37ba716c5910b0628fa5b3d0a516ce297a712c9df0b1a278a563cac715e935862358d610c9608f49ed4ae1a0ee) (q (ReplayFast.packedGroup 6 0x96c0444999a29a3ed49ad4993932626b44c9858d133134ae2e08f1c9a1311946b349938b1e16444c94d019c021efa5b2c54f0a962d92677c0b719772b2c97191e698cb37dc68a8d7898373944593859d16111cbe1998c8889d713ac8bf802a8c47245445a89172172189431187212bdd178e345872f0bc52dd60918b7497af08bc91f4b9f89fe0efc5cf4b75825236f2557c125023e376a536cecf0b8638c2504c7e32349210638a850c84ab1aa4684902f0942095412890d086530ca49ce481599de13323c9ca092bb11b9e034917a8dc3138495546cf9e8639742e08e62858304846e141c98d86072215bc693056d082e10582c08c7b2e142c68bae88272abc5eb43b98e8e4a543b643b58e521db20e5ca6d0c3229aa03fc07f0e1a19943ca81cb0e3a1c7c38c87131d7e34e20e5d68100fd03a669585c318c901fe03f81cb01d245d420986a5206e45d40a888c52bc635fc4a185b3016606a2074c1cb00fe45d4209917502a20ed41dc817d128647ec07444139ec619ac7f6815102fa3f5c36780e98b6606a203fc1cb00fe03a2167c7791d1103a60748ab91ade51440a6c583156103a627f831103de1a943ca87931c021c942708b7501d22c6c2c08b0a81d303a4366859f082632ec14c83e10b6618f47308f1f0716306c70a86e70dc205347678f4d018a08b41678841102a06d408e81049977167c3a88d0109be38942e585810ef2294450d82ef197538962c08b0e9a031d443bc8b2914aa2c3450f85cb05de136c65dd12f1a0107be0f78bb18b06163458641ef95d607062c08ae680ff01fc5938ac5038213849de931c83832ec44f984ff167a1dec53083a903a232ec58c854b0b1a3a0c57b81ef03da38a47168477038235649204cbb9ec6514434c8cba97631de427f8b3d0b965914ad683bf0d4e1c243928b1914c238045a78bb109b60bbc584874b19022354a8f859d168a227430a86bf0c16108c89d407fab3e01fa269c4131616154c591407f80fe1384828407f80fe134c700866902a64e746fd44d38d323d8c6fd407f89a601fc7008cbb1ece1a341d48e2499771334716407f8d323d8c712807f07521a3665d8a5080ff1a643c9877b1c5a01fc0a9817c89a713fcb2295ad077e1a9c70084d30d1a2ba4719c58d16151a366fd87510e1e1dd4346900f15532b942c68af88d1b245c48a8aa91c66517c0a9857d08da1a32719c7750ea238cc48a4aa9949a0bbc554468d8b1a2c3c3468a1a9c6737241778aa90b1a2c541698a7c95532b9c5548aec9c031f043c94bb18a9e152c5d844138a9e152c58a41cb9c0245d40e587bf1c5239247008e3323fa13840818153099a05f49298469082639342c78e3c9c9b2c945a48b0716762f6c5a64e3d93c60eb455a4e3383961efc7248e0109a6133237ccf7b0f9e1be270ec15326524e346bd41cb9c0245d40e54c1b9c9a306a31ece331c390cae9948d7a83b7132c264807083971ef47148e491c7a38048fe84e1020635ec34d84cb0992054c7c195e302fa1c8438a84f509e6421482680fd005601c4979863d03b60cac192823f1f5e59940e54e5580da5162729d3570db34b8c565407f8db201fa716ce2d0b8617147844e518b42167c57d4e4f9e42170c7254e3d9c02054c0be8e3d0d3a1dfc6bd84f902064e7433887bd242a3924685904d08d2116c94591570dd6253c3848283283e182c02491190b863cec7a88daf1dea3a3c796829b045e02e40928591233139268758e650b82397a71ec4d31c01306e7248c1b1cc138ae7158e3c9c9b16d42dc85b71cb139262e185c51e81391605c91f280ff1b7406b807e9c8705440be48a388e6228caf54e4194aa0ebc4f34e3d9cd2170c7a74e338b6a16e47214e2d9c8617047204e1d9c8a170c7874e019c3a3802715c5b50b723992700cb2516a2167c3de8b4d0a9e380270ec5851c3a2cca714cf111c4f170c7234e1d8f7a16145978b1b0a9e167c700c5b31e9d356636c8d589bf72ac46f9c58d156936ee6dd8b46930316c4a9581190d8a26026f5cb47150e0da452d4dddad122ae454081e5165d127e24f86d90cfd3746056848d090a2fd25b7cb6f174e160c5b24b6f8b0216345b74dcb815a0ff4050839c9b7758ac589435b82320f841ad4d8d922a360e423963e9ae34a9c7be91c081d3359407482d3157235be2c08ab49acb57445974d618f86533a6adc13d20b5356636e867e9a9f047c07191ff17c52b1e6f78dfb0bee373a519d2a1158d28be7168a2f0b0a28ca69ccdd91be518f635f863d0c15347623394069a0711ac23386f08707118c1c14cf3815a11442228d0c99a329ec1b48a4e994308141ad4c978eca3f1a642d06f27f111c61ed82e085b311c47b542d785ae0b640384c7d879a286263cc2db05ba01c2623c3df21b530ee95389e6977f418c5774b6d8eea1d3c8979062815f1b0c05791a887ff2db41ff8bbe8c8b3df468042b78d1627a2075d4c30f190086075864518f20f0c89c92f7056e30ec29386cd0ab60084a1b82e12582141c0bd817718f2437c72485c503323d2a61dc1770c8a31e415b8c128c8b1b3401080eb0786191223ac475093d2fde9ec92192dc103ae5fb82b70d9a1f0cab98d5702f6141c07546458c8a45e4832856897ef2fdcab982b888eb11d4a624bf7856e30ec5fb849a9877008436680a1242e1914b514c139826) (ReplayFast.packedGroup 6 0x2b41fe85d30baa176400380610082010c5f8800f2d5e318c4dd931903d245b44e085911b96265a007c0070ba6175477f800717e2010c01f800f00be01740208063015a0ff433a8c371a1a24b408f84cf26ba120444f8c2f09f215a46934007815a0ff403e80071b32119cb1b9013001b04dc9eb400781d2001c006807300fa3d044e540e980fa001c2338d0a800f0034039810300fa04dc27c8615015a0ff433685d30cca03a46e881010dda416c99c800726322bb2003cdd1015a114407685c50c8e2fd46618125000d03a62ec85d7001a01cc07c802b02065a0405686650e1a05ec04b87952cea27dc0748c5d18aa121416683d881d31c3433287950b8a47f466e40738ba617541ff400d80fa02b42ec85d701d213e414884672dea0c9463180ed01f200ac0398d0b17f6123404787e510ea058c2dc8d351a5e2f9c985852b195e33cc98a87e90019058e0568057023e100461b83ed02c63432192c2912cde56da148c07d01d204dc27c80ad0cee174c33285d50bb2175c1ce8c6318ba59c4b37846b28ea359c2268485189e0c9410d823d189a314462580392d0203e4015807312522f847d88291001a09ec1b689fa92531994386817b012e1e54b418ca4873b0e742e28d18873b03b409b84f9015a174c2ea966f08d651d46b38325043624a42e28d17192a330c5fa930b007204941ce4929ad021994386817b0f2a28ca1cecd07001903a603e9179231a51d463185c5118e346203ec0ad07fa1c64332870d0c7a03a4494839d1322163c2c0807d20c22d5c2e985d5178e47e430c8bc0932302b41fe8929073a19943868b570baa1c6431e85d301d22644b4091f90c3242545d54991975e1614b408ba69253175438c863d0ba603a41ffc3ff0b1a160c4949681174618645d243ff815a174c2ea8b610b0224a4b4083fe92535a045b740e981d2349c63140e9815a0ff44948d9901ce03a2494c7190c7a4c440738928925b00f402180ad07fa36645f88d1918321214496899087ff0ffc30c8b6a96c3174c2ea8b6098b30374233908c96ef090c8f4419998b202b41fe85d30baa5a5c6388ce903322dda144c289132b16142c889949e8705d49ae4c71815a31c42ee8ce89397272c0be4d07815a11142268d069e83119c05683fd0cea4d7468e805d2cf5349e2e18d26989f03b462e80c9189d3cc64b3894507562622794c06300ba135a792c55f00fd3bfe4bc89830c3225f2752c45728491bbe36086ee873758c4582433387360ccc77f4e3b8a723f5a5decbbd230d38deade95669c4738dc19a8e22905b3a944168de69a573c442e08f0c96eb53ec3c646ef8de2499c3774aaf9a563c82160cb75155e0b0471d4f1b804203ba787c76506c13c2e272936d27a21502784c74725721dba782d6652b1926f611189bc9dbb3b74b444cd19cde16646684eff866e3a72759ceb314993bf62a98e649de32d3452f836915153b9e71c8b691a992e4e2d0859b17252f265e48ecc8f1f1a643c74bc99d8e367476291951c0527664ec8210973b19ac8624a0d979216645ce49d9981e08624e4c9c913b207dc5064287845e0a1a19ec60506793b8611491989dbb1d1c3a98a888a871c842a14ed989ca150a769c76517d1012e0258b469d971c24387854096eb049c5ba4ebf8eca3afa764cab3160a0b4c53d44a3881a128a6dec1191b7a06aa75fc11923be3ffa6dec11907c255326dccdb91b793aee11a8fd89d6f2b041b48a769d672bcc1b48a7899a3334458242938d520a4a758c13d0ac13aae058808884f3074434782789d47018402f838720351f2e3aa87ca9b1b1cd46c64c859eae4112467c5cd119e2442474c3cd190a23a274fc4bb25a93a66831900f160139b621f8e6c9ccf399c5a84e918e5a3a42749d3fd16593a2e0e88b3c917b1a0c45e4e8995e2569c57943d186660f42741ca51162a0da453e4e759cea285a740c2cb14352e2e5c585a70b4a2bea73cc36506be4a2c7d74e7595ee0f3c53c4cf18b9a1adc6784e71805210f2737ca5515020da45974e6da0fa1102735c6af0c3653ba733ca29079e2a2a25ac42b111e22fc25a959d1fe51a4634889de9cc72c2cb0b8b229cc32a0458684fb165d39761658a1c97ab0f2c53d4b6d8b9a2db23cdc24d079a1e6a105c25704152eee8568bbb17a93966393876a9ca30f2c5404e4d854a46825cdcd8b16991d063a08b9a9c7b1d1caad4e319796218a651c2ef19452f2e1768bca8cbb1a8471845738cba15ca422d09107b640e41f1884489d313a48bf4e31882e1cfca3b4e2d8c4a344a712cf111bc6144c789465d8ef2197231ec7130c79385686c908b0f0d096612c95dc893319a424c4bcd826e2f326f2c6c305aa51c2322c3cd0c8a23da6b4c0bb1ad119a633486710dd11e3e39d878e94db16d45364cef816e4952632cdf71cca385c7908ef5066631925dec22104563a5a5b4ce39016e36421a7d003069d2d9603c80bd19de2b2c25d936696bb160c5864ad99bca2c0c25d8af08e3f03fc081837c8aeb15d42be471d8e3a154c5de447f88fe2cdcb168b468e3b4b245d7463d8e1a1c7c38e8ebe83c70ad40f18d4080db01b42c685911742153c31e406d96ca2d72032c06d00ca135256acad90a9e2b525aecb5d0aa62da2700cb25156e0eac5294ddb9c7a2c5a6e1c323070d35be2309164935b01dc03c8d3e8113)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19c037806b1f5e3a5c0de82431dae086c76080271b3a074c6ea81a103263b5470180770b7a3b4432a8bf91d8a387c0b687e50fc2206c4029361060e250c27c80110f611956228844b1d8a302476341d38436019c037806b1f5e090c11d8e771d2e06f401780251c6a357476080271b3a02fc76b811f066e074c76891cb0ffe043c5b585131c06066c76a41d3823e3b046ae80bf04863b5c033806f00d63ebc74b823b043639dc017803917f23b1422887db0faa1ffc40c8b6b2846380c0b88aa682db357403b80bf2709009e05f8e9700723b5c03a82a526ea1fc4412928703f60cb419b85f5107e37540138ed1024e57ea012c06700de01ac7d78e970476074c0c0816b030605b46ce8d5d154e00920e9c1771d7a380c5fd823b1cee00bc033806f00d63ebc74b81bd0072090c76b806102ea35746828aa700ee2b240e991fd071234c4470880b07d61f9c6c78655031a36720e9c3070206074c50188170ad64e9a564cebd227240b48068ac9256d2ff65ca8ed497f70cac6ea80e317e305a470147b19c061ec476a432b82d2380c19581871b3a05dc75e81891d820e2c5f8835305f63a5c15e82a514292fc60c48ec102d2380c0c38d9d1fae062c86d8bf11da90cae0c48bfb01ca04b4082947d03160cac69c4bfb82063b040b48e0301ca00fc0ba81771d7a0e7c816838b23fa2b0c12a8bf58b2232b25f8c17502ee55cc6ae8ebd0ada02dc1c5814910161fcc9ab829907ff0ffc5994be78a4a0202245c4691acd120e9ec96e1273201d4241848b1fd602325f0c06f043610e41f591ac97bf05e475e4baf82d635725d5c56d00ee59225d4c5c31da12e9e0b78d5c888f114c223844d174b3b447638ec50a4e453240ac0b9034236723c0c44f08923b1476383ef244919465d990972145128e60f8d84881b10341db8ba4893b4cbc5d444118822126a206c1550ca210320aac30302aa4492206c3b7038e40c43548781081a3dbc1558baa881b02841db82531d0a071c80090310d521e040ac84a3005654bc155840d223612743888814894705540ac8ba700561b6c2514bab876e071c05082531d0a4004818862b06062e9c36d9160974f471c082465184a60edc05086511d090e361c69433221d0a9e12482cb054d2e960a8927c974725d44b6858712d12dbe1c58caa96d7038c19b810896d30a84b5e4b619be23bbc19a8ea88c43365c19a8d8685ef08cc17b4427884e18848f04b5789ca1cec33f4add87be3d8233ccd01198917f63aa85fc8a5b18dc85e92f927b9027e272873f082e1a8488192f301fe450c23580710a4e027c2968679094211e433a4a7baba64faa536c0b9018e12ca25acae9096a0704579854d0b3e29ec5368af094f71a641b18a4d0b3e1cac26d955d15620bbc5b68aef2b4224548078ae4896b070457487510f2e2bcc573873b2b72277c828859f0a9e0e9c1e083bb149a2ac43968d7105de19141e38a1714da2bc436184b515de542c91c8aed0c2a03d225ac6b316da418c26f891715d6054c572939d08da19f425a4a6d8f2e1b34b0387c122722bb2311c2ef0752189407a41c195e62ba43a88a7912d21e5c1698ab111fe2bac2d281c10f2e2bcc1698ab107761cecadc8f6309fe277c340869915da2bc4744862328b629324fdd1c12b9e24524ecc4e50b55272e8ed908291171afc31b950c8ca71aec78445fd885617343bc84df08e6239c2fe88d11116393432943418e920d02466c5cb0c4a23324cbc3591c750bde95182f693231fd4b70492d8d261e1a494c751219e169426f8ff08dcf132c37348e995720eb44f346918d261a4244fc3ab14a9224e5518bc709f62b723f4ce5115711ebe1e68a1e8a7b139429e479baab22362003c0071d291c8e0038d588dc3001c37042ab800e0aaa24fc007093d1c6600392828e27001c630470d800e301a37ac00722010fc600383f08633001c18c46ed800e302a1b8c00706e109f6003827c8cff001c64d40f7800e03da20fc007083d19de003922a8ceb001c7c2466d800e408a332c0072aa5191e0038faa8577001c15d4503800e140a31ec00718d10ab600382ac8c4f001c9c94081800e020229dc0070a75176600391b88baf001c7e545d5800e3f122e9c0070cfd16ae00387228aeb1d24735439b873629ea2acc3ed08610ffe50f83cf15010e765a68a8b05a62b0a1a0c5cd0c36328a19cd23915790c9672e89e486370b0c1f08bde85ab45ac4ec42cd8b3e43ca15cc6bb0f350a4635d88e885131524536420b8aea29ca0f1c1e3275503a617680e88333022c5b440af85aa02ba0b1c119192d0406363820a81db0d0418d40e9879e0ce2073c1230b5502b622f8c2880fb1ce431340738d261bd2007c7551821001e38686650cea02b41fe8007001e05dc0b481750f2a41842508288801f001c332870d0f5e001c00780ad07fa19d403980db08ce3d0a039c07d2d0201cc00380ad07fa1c4c33686651b321ba415c88930ab21ef203ec0070cca1c3407387af00f9039e00391e3001d01f6b408073000e02b41fe85d30bb2366415c810302ee05d499096751ba232940f683d9059a0662039c007015a05d4039848d1ba2039c5fe4073815a0ff433a8665001e001c09d943b02ea12840bb96750e1a1e5408193212d0251d411e967107b23294166933e801f5a0438c863d000e02b41fe8c74800f) (ReplayFast.packedGroup 6 0x462412e8195a0ee2b320b6c0250a1e0cac6ea85151d8e05b476b8123004e3b540c28e0301c60644760818f1b3a00440ca845b1d9a17c48e58e77037e07b4951419581c606440c28195042207b61968c8f0212074e3fd88070b6615ac56541958052097421e9077041a2b320b6c45f067a18147384025804e3b540c28e030656375407181951da22ecc3fd816d1d9a063c6ce87ff0fe601e42f880ab097600920e4c011288905b61958dd5004e3b540c28e0301c606547688bb30ffe22043f9818f1b3a01e401b80110392110c234846108b63b14763803107da15643e485f5107e06ec10982992dc205b20e4c0271daa036c1958dd5030a380c07181951da22ecc3fd84cf090200920cac32b1baa009c76a81851c06038c0c88ec1031e36740d98011196e152409d81c9032a12dc06d8071260a3a5c15e82a5066e24ec49a81110b9214a4290901b0a8a40ec370880111560d9c1758967126620a4423838b18da0c2a0cac0271daa06140c781c9002206540219444832b009c76a818f030a2fe45e4402780220654768813b004e367484785b71d99009e0ca8ed10656375400880270a2e3b1c021845d2889009e0528169032a3b4401381c988ce118c22e8bc8804f0044a2281690656375470180e3032a3b4400880431d8e12bc01387ff02221fac1968eb503921c7c75840278fe622049cc93cf085a009c6ae41c982d2380cab1856d133d06560b48e0306563754289812302ea357403b92228023074c00880e7975238d2008c1951c062e9c07380111a8e14bc6ea81d3024207220e9c19517e107260738d470a4e3b542978dd50a1e38d42df8ecd017e019c0378fcd282228ea0cac0e70022019c03781950392074c71a832b1baa04840ba8d5d00ee07b47da8c01136107b62878527242215b476a41d3832a1204008812503a6111c6ae41d38392065409f8011014205ec75e900d03a6415c08191fd24fa19740f68e770612297c2c28a5483a73f9c9468d3883933b440e481d31ba9111e3f18be283a70cac0e941c9832a12040088ed10392074e2e18e348393038c09480250ff6042c39785130391009684f880702ea35749ec8d9d031e00920e4c7e71d810656033806f032a072476a8e350b7e19520e4c1c903a635740ca8e3501ce086c67e81a11d9a375422393cc8393065471a81d31aba02fc0168011024a086c024904f1b3a38d4033806f1f9a3914407909f099e07245f141d3832a074c71a419580220cac5fd8dd5032a36740c7818d1d821cbc3fd880702da00965fd813f00490656008832b1baa04845fd83670436019c03781751aba065476a81911d8234443978cef0ff61ffc84f8139099e4f640e4c4b91d990656033806f2c9a1952073c0111d8e072470187b11c6a0cac6ea80e30fd61fec40380e71aba06540c781911b3a3b0403c817916de3af20cacec70392380c3d88e3500220cac6ea80e30fd6039c6ae87fb100e3b542b68195031a3b040bc814907163af2073c0111d8e1ec471a81c91c060cac6ea812101ce3b540c9c0771729039e01680111d8e1ec471a81c91c060cac6ea80e30fd61ffc3f9819306ce086c0c781911b3a344405b93cf01ce3b3445d8ed08fd70cac6ea81210e5e042c76085170fcf064476a47b18326019c03785c50cab133c76641d380de342c95641c980220d9c76381c91baa04840e98dd502d606040c181851aba36746888ed5095e145c67b41c9832e3b5419581ce83273b1c0e481928c67065c21941c9865638d400881250902086c0e485b90b864ab476a8ed10a564dec27c8c2f18023b120e4c32b1c6a205421941939d8e064c71a81c9086716e476a41c980220d9c2408dd5024238d40e98e0308663674071806700c206947608d1126ee1cbc68a8053018e1fec6ae8ecd10e601ec24a8497092202cc7629241194207241f68a810b021002219cdd5043602e42198a0125ba1fec9568581213e30bc5f18ec5209a3572219cdd50436143c28a8ed11fce13e461785071d89074e71a8dd500220d9c035806f1752073c76a819b033a367468880b9227a143c2b341cf8b7238d20c9c0111baa04847638367032636740e78e03030606146888ed50a2e12bc08787ff0fe64e645d741cf832636746ea84811d8e00440718079032a0644760872f0ff6427c40393d916de2f7c6ae41959b3a01e40088dd502422ff20c9c0111baa04847638367031e06340c08ed51a22380c28b80e3021e1fec403802502db05d46ae40259c0601dc3d840119d6a009471a92ad1d6a090c008816d004a38d411d8e77005e019c037806b1f5e3a5c01c821b209a3b1470f8d0b24a6120424b86cd2b82303c361932b1b3a02e40c993ff1eb60fac20185c310e63b443ea852f023e37520c9ced71d8e20fc1f686331186100a0b6ced708aa1144013cecd209a3b12008ceb5004a38d4033806f00d63ebc74b803904863b5c6ae8011004e05b476a81a3033a3754701819308ae11442258ba48327086c033806f279a073ca088ecc82db3ad40128e3504863b5c2de8ed102da11445fc8ec482db086c75a824300ce01bc0358faf1d2e00e411d8e77005e009471a8d5d017e004482780279c6a015c08f81271baa3b440d18195068e067c0728bf91daa380c7eb90491b3a3b142878ec7107e05b425787eb086500460128e351aba02fc11d8e77005e)) (q (ReplayFast.packedGroup 6 0x18746d28445270103b608181b3183a38e406291eb02de000ca3e899301cf017403080a10922125c16f82ab2b9102ae07380ab008200fc3108d970442361c09080ed02ea05bc6c88d8922ce280208bc445089236942838dae81db34fc01680ed0086369c02f8103022e06640c9844b089236d4a1d8dae8327039c020803f0c42365c1108d87024201249b241179a7e02ac020803f0c42361c09080430326369a076c94501cf02ac020803f0c42006c030830701ce365487081e701da0a2c6d08f99022e5732076cd3f0156010401f86211b0e04840218da701da36440c9c17702d236846c489ad0326038c6d9810d0ff6201c5b781911b4503b603083070036039c6ca81e72b9a56e487080ab008200fc3108e3901da368408bcf3112aa47544b940ed8082365c01f8d8702e2332c6c440e7815600fc6c38121061236840bb817b02e2364469f8d89135a280490887fb0b0628d2055c03f1b0e010c6d385151b5e143c60b405188a604a43eb40258a2a255a009d077087d004694091e68007004c0128e35255a000c6ce8011026e423a001c0251c6a000c7018051033a10ca028c0031c06009471a80510c663752028c0251c6a047c05c81b5101e427c00980031c060144287816f180235747628075270901460128e350172041c0018e0302a6004489e832d1a2244fc38f947d1a71004e01280e6800701446ea80251c6a047c05c8195004a01446ea8e35023e02e40da801300a237540718079028a093456580ed060e009471a811f00060f1c05c8035101a203c40888130fda1fe440c88570156280401386bd0eb2137c19682f1035a1d6435e8eb510a20c8c08b802f1ced06b60128e35023e0a640088cb51962332c74b8ff704224a8c41c81bb1cee355485481d70e520dda076c0251c6a01446ea811f0172065400880251c6a000c0288dd5027e02940d480ed02da44fc75a8013035a1af407183c700f202e4565814508e6093414c80251c6a004465a8cb1263e332c74b8ff71ba64a8c41b8e771ef60e04865868104e60e9c184828f139906b60128e3500a2375408f8e44832b201c9cb416d865a0f940e9802681db00940288dd51c6a047c05c850f1471014600181a31daa00940e7400380260a6409f80a5004a38d40088cb71d8206b40d382a51d2e014475a81250005037e18e85aa80a3265c072922f069614cc10b808125ca49c2001c0251c6a02e409f80a5035a069c0098ec1054a3a5c028880d10d2201414c80111d6a000c0a4856b01be04642d8821104ba2b3206fcfd70b660cb43cb83d2800705b400180251c6a02e409f80a5035a069c0098ec1054a3a5c028880f213e04acae48079006a00441c58ebd01da3554827844300e205ec06f8d5d0f024e147688ec50a5630020b6c0251c6a02e409f80a5035a069c0098ec1054a3a5c028880f213e20344028079028a051c1c58ebd02f6428c6ae4051804a014471a41178a1e07cc0fa87db0f92110c21283eb08723b1a076c32725f2098c145933d1ab9004e0128e3518d6004c6ea811f0fda203494240138026009471a8c6b196e045c0d18ed502da3ad407681950b7a3b420cac0e50e16262c1ab85aa82db1fb4406802528ae38d208bc013004a38d463587ed101a04fc05c80a5035a014602880e5004a38d4917852b1751004e0528013057a0f840088117266a3ad208bc0251c6a31ac3f6880d28ad034e19a80268027009471a8c6b0fda203408b80251c6a31ac0098e9701a61fc4196881b02da065418384e102064b2c3c885c301e63b44ab98bf9275e387a0cac13500220df20b6c0112cc1034e0128e3518d61fb440680b901a60c8c08bd4571d69034e19680d31baa0cd475a8135197d034e19680251c6a04ac65f80519d6a04940da40139d2e009471a8c6b0fda203405c81b5004a38d463587f10ffa009c6ea882518da39dc43a801100aa015c093812503f23b4475a81bb00262fe4191894303d63b1427c85db0809009e08f91ec804b0cac6ea80271daa06140c781911c0636747608079004a1fbc4038b6f02ee3af2012c32b1baa009c76a818f030a380c0c88ec1004a034c74b80511da204ec6ce82a50a1e4d5c2f893891d99014619b8d9d054a143c091851516d63b1c40087ff10521fcc9ab80510be207fc76685f525b5034e012850f065637540138ed5030a380c0718191031e367401b8011008205b408b8029037604040e281bf210e0b0c73b8441005e3b1c28a8ed10276478c18580711d9a034c56c411780820044a22816d053200941958dd5004e3b540c28e0301c6063c6ce8191006e004422181171da2048c28a8ec708b6117c22c8ecd1dae3b142f8803126ae1fc43fe941b284a042475a8229065a3aec73b919f0585045e0138ed50322063c008816d15c2009428781851c06367403c832b1baa038c233845d1d9a3b1c9e785b30fde15ac08b416d8082009c76a818f1b3a0614701801102da3b440ca82130bea0724233846308ba07b20cac16d1da20104012850f065637540138ed5030a380c071818f1b3a064401b8011005206ec12e81bf1cee00bc0ca820d299a3b1ca22830b80f2119c2318ecd1d8a4f3c1f6910c832b009c76a81911d8200440ca821683db3b1c7668ec507da2dfa0b6c0271daa0614701832b1baa038c0c88ec10022048c0b687ff0e5e042475a832d0422) (q (ReplayFast.packedGroup 6 0x261318019007a02540208033007e029c15180091906310c746849d050635da00cc0190f0600943de43778b0a16442c7897512d250cc4b643378b1e25b2012c0250b5e0064193c58512e90c7e2c2895884ff09fc4974019930600644c44305808600fc38b854280fb154c03e87470f3a245445a895505b33a444a2407d8c82258200cc31f0d320d8c18f80252b9a1ee4021801b007e56e4081831100320c9c32e84e500fa06446ab911d06ed01f601e803f173100663dc831107760e9c0308103003656e40f386990ef600f401f833700fa17bc32186150dae2e64030805f070e16541e38bf90032143c2d68305129a25444a38941124a0b644a54305833223cc7b291c1131d00661e3801900360df428182eb060a0f841c6831c86fb0f1c00b801b0ece0f8413085d308da0df41c6c98f12ce35c4495433786220eec1d3873b02061dec02f80430082007401e803f00c6106c0bb8b99066e1afc3098c270ace02aa19bc33706ed0df64a68951128e25047b5892486ef018c03086491dfe1b3a19bc05f0b2a006400d80630ace17544b382eb060a0f844c78291126d0c7e012805d0082005c00e803d00c2018c4bf83370f8259543d583772b720c7c17480a308360af493a8a7512d10dde2d78ba286af569c3a389ca866f1f04a608025007a00fc3d595cd17325142195c6b914f50c9ea1985b28333010c0208017003a00fcb01897312aa3084787872103310c764a88941052224ca185c3bb12cd00964b5831d0616010c01f8327004a1674b2c853f135e3db4a998992804b00f4021803f09460c74185805f00820184b2c94170a7e36b41c285c11e662d8401243278b320c74021803d064e59646d6432786160c741938043007e152429f8972864f5954021803d0b0a270421596591e6617046d6431d8f7a0c2e185831c863f1a7c39c801b00c256e40819484863b00f4021805f00ba0104030806312d6263cb2a87b924ae25f44c1897f0c3612fc1cc8f35095e36a2185c79706161cecadc896b020624ac4a285a10f821a643ca89830776259c0f28d7112aa0f1c751430b92d6010c01f805f00c615a429f803d0b4236b418589ab0a9e26a2185c5530a9626ca184c04300821afca1f42db8d5e587a14dc2e12cfa000a149c7b9277d0a260028288851f2b6c56a428985123b3c2dc8e2e85170f7c13dc1511f1109ce27094090b55085e04b8f388423012c0fcc2e1000507d60fa91fd074e07e44c481cf03f2133410881f5042e3db458b421783ea163457a41f984e607d44c491fd074e054c70e81f915ea09ec1d391fd03ea26240a981f9042e4e7433e828b2b0a0274adb87bd2bcd0a2e0fa83a723fa26240a981f91caa16b410b82dd05b6323463c807f08c206440c580ab20fe39e41ce427383ea084410bc6c11eda55145cd421183ea519c8fe821122e615ac58385a104e6054c10b87bf1c263d241c585ad1e3a068c0d281911bea36ac72f816d159647ac1f4880b05321fcc9ab4217a3fa07d4108828b2162085a145c7bd1bc9085e0fa91fd042245cc10b8a292ae6519c58385a10d72380488b8917111e582c19d8b3b05361ef495e427b8b1a2c5a139c4bb042f07d457a421183ea2b0a0fcc4770d5202848b981cf03f23e520ffc6af08de12f425941f597ea07d41d58f3123fa0e9c23b86a9014245cc0ff8abf03f2054c7ca41ffa3fa3cc41d386cd039d07e636d8ca883eb07b452a838d14bd07ce2f485aa83db161452f41d3849a17f20e7d17328c6118405092411142312414941c98a7e3b2c27295f92285026e1d38310803f11e400f90810136127a0d6cb3914ae0da454141998eca248433a41959dc23ba2044c0990111064e2f5831f000e140c6f640e781ca046ca1a8be681571c244204095812a36840b880951b4205dc6c480e71a7e02546d080ab1b3e00fc6c380611b223454196966081cf02540bd8da0812b02546c8817501cd045e87f800281cf02546c880431b4e01046cb803f1b0e006c03080491a7e00b40b48d89135a038c0738da5088a0fb424681172b9a13e4200887110ea1f143f281bd012648d46ca41179a7e02546c880e71b4a12340b48d89135a02ac6cf80411b2e0c1c1918be51b29039e04a8d9102d236244d68d3f0156367c0208d97003a018c07383070646040c6ca841904e2120413d40e78156367c02f8061070d025604a80e71b2a065469f8e3921c2176c030801b03ce098c01f8d87023e573408b81931b49045e0218da72b9a045c27c802d00920fb460288730faa123492e4195812a039c6ca80610036079c0218da70082365c01f8d870506000c10f80c52b9a065408b93131b49039e0738da5012a0656ae681938a0e03b62e18dae81cf01046cb821d007e361c08f80431b4e012422280e71a7e38e4138969e81cf039c2e28daa81cf00fc0b78d89012a573427c80431b4e11140208d97043a00bc6c3811f0156367c02f805d00c2018c02480e7261e098c38f832d004e20043ff8829103a1f6c6369423018a0a646da80030dca3fba073c1b3007e010c6d38d87023e30742408c2f018a039c0014095860e00fc6c3811f0156367c0218da70082365c00e80630646040c6ca80ed032634fc13896cd1906206c22287e51b4a4f1404a419381da01046cb80ab1b3e0c8c6ca821d005e040c01f8d870086369c00e85c51b56) (ReplayFast.packedGroup 6 0x28c2c08975003216543cb807d1305006602e806325d6133a00bc009021a25f404a80a3003a1d3c019803d007e010cae481a9078e16543d089131ef6006400e80952aba00ccae483e1007a00fc0d48595078e1e5c02f804100c21a641c38017184642743ca916f05d6259c1d3831d254e29c449140178ef600743cb800900ba005c00d8063099e16cc7c0847725f60f0c130872280873a8c0c883c70366007400484b700ba010c01f8063099e4f844ba859b19f61f4444e85c90a9214fc4c1897317de25aa086c05d00c60c2426a40a792aa07944c140a3801251f4a6083630dba3ca2019c033012b0ddc4c44033812a00cc2ca801d027e040cadc89451256028c0a889668147010c17783a904960e4c1ca893720de246c831907512fa3d744aa409592da16040a98974806700cc4b6858d0b0225a49948974806700cc4c4801d027e006c01e8061020656e44a2892b03ce532c4ba85830b3625a4a28865d074e0eec0b9897912ce07441c98d5317ee364a019c5850b1e16444ba896d249225a200ec98f003a006401987b9064e2622019c00900ba018ca9984ce8033017400c8008804b3a8419a8ede803b263c1bb89890012017403184d50d82133cb2a8061198a44e471b86490066570200cc06309a90026012898f003200244bf801d012a44e44c440958146161404a897481471cc4399896d0206251204ac019001200944bf8685131e1ab43ba803d012a0174021804100c2029c174892b000649d415e896b08120f1c2d08d1b1e6e40ac3cf84ad122e0994469401d8146262400e858512ea029e8b9859112d100764bc868300ba010400d801d007a018403182e903d2000c0539275128a0af4081896b08120f1c20e85a11e563a342ee8792814725e402e80170036018408682e9125607a40538945078253040518aa6821b0f0cadc900d12da16344b440a7925607442048e8c804b25ac00c8009004a010c01e8095021a25fc01e8043094e029c13484bf00863cdc01e809500ba01842d883e701de0b9c0018bb51e890096b2a8043007a018403180251306192c0cc893f127a186c04a8f3f1e9612a449c419980c2595403189830c9600f44bf8199012a0a941344199acaa066430d89a083330f1c020803d15ad00961e3877d00ba010401e8061057a0f8c7f486c90aee174a004c96b001200944c440a7807a0254021803f033100260048019014d0666a238dee814f0664021803d012a043413484a700be018413f85af217e0e140538331063d09fe134803d012a010c08682a5094e16cc49b815307c64e7419b4199807a010c25385ad064d043678e84a91e31002600c8009008600f42ca84a7021a06644ce92bb134e49342cd899e8333167c2cb89a71eda267a086c9a30b2a017c021803f00c6266c2b485530a7e37dc79d8517133900264b58009033209fc00c80252caa23bc85f89b5021a257a13fc025138509a601e80950086010475384a91d590666004898f003206644b58043007a16bc2534199803223bc4b5801900c2018cb2a86ef12e62654240803d00be0174021803f094e064485f83e70ace395c1c282df1bbe098c0508a091981043601e809500be010c020803f00c20cb41c280a70aca10ac4be403387ce0b7a004c009004b006434c9599277e5732004c019007a02541e38041007e0184031896b2056245c48a8913117e22d40048025130600cc4df810d095237d4756833512be0c243248199138104360218041007e1594478895f06122702019c7470f9e42e435c8775003200f404a83c70086010401f806100c6043413486150c92396418486bf184e09fc25484531a1e3a9c2b2822112b62474345803284ff010c020803f1e6e37d47568515185909a63e786b90eea00f404a8043008200fc909860f12f626ec2e590d90d16209c1d380331e6e37d475684ad066a0e044ae82a3127a55c41ea827e806700f404a8043008200cc01f80bd095212946f78ea70aca0e0409082a31ff9043639388bf0eea006401e809500860104019803f00c2018c2fa84272222192456381210332247c08682a91e6e02f425291770fae1f943f8881d055609a470a42ab803200f404a80431e6e02f40208ea70de2173400d82630be6331c8ec84831ae909a602180410036018415b81e913d2534c1348cc6855312a42fb8eac821b04348f041998c3223c4086c4a91e9500961e3902b122a22d435c8983008601043a380250e4e0ee430a860f1dfd00960218041137e0ed489386150c1e2702004c98900324af44be89830d2e0f1c8158915116a245c45f8019007a025402e80610e4e00240cc810d0532009416f861500060a7c48441998d720ee430a8024821b00648888367078e109c3a78697257a176c01e8095007e009430a8cb323c2396448484a9085215240948d211bea066419a82831d1a142c795810d10e230142c98402821b1fe4410924f02190a0e9b0921b18d9009602e8043008201843788c9d0cd20aac16f4009878e40ac48a88b5122e006401e809500be010c03080090c2a0aa41c38025014f3bcc2548eec804b0f1c8158915116a244c3b482d9128a0f1c041895507ae259a004c0191bca109c393874f0b9a22fc35c803d012a00fc3b68cb323c239644848367222204a425485491a4237d419a802503320022012c041007e24ec1828f0f1269)))) (q (q (ReplayFast.packedGroup 6 0x1f849c28bf919a9135e0ba8beb0312061c6698c0d224232fc64f8c6f04da2e5a046c17517d601dc047804f00aa047419181d718de206c3f2808d04da526464f41d78ba2172c0eb408f809e01542e885cd065a135c66f8123025230ac65c816901ca0d0c1a5834d188a322c0fe8823213e023a0ebc3070646075a047cbd902ea2fac03b808f270a12042448cd519b6140c6b7808089af135c615812119720cb402680470ba2173c2758c8b046a0c140b4817508c6119c6228beb19aa336c07180772a024e92275c04d008e01542e885cf0b9a07f441188250fe213ac6068181188a038c3e3807709df05d45f544eb89d601e4276c1691889075e0eb8c6e89d7013c02680470ba2173c9ba87c719a6038c0c18c4489af0cb402780550ba217340bf8189030e31146698c0d00f2135c64581fd0fea4dd226bc187181a062c671811917b20d4c1ac80f702ea040c5f590412c9a13562338cda887713942a085470ab610ea267c59115e112f63b182ff0b5512e65db92970f1512ce536904e895b450c3008ed8886f1abc31785551172237446d88b507021bec3b542c78d8e083c7ae840d058e10dc05882d8894b42ac91c8f5d081a0fdc9d6449d8d564b12243c4f5005511d631281d1117911060a88844887b38b443c88dd0f150a6e3df829a836306c40d580cd016510b621683bb0ac609ec1ef9688885b0eec21644338ff64c5a216c0450f2e0c42022c04516260eec4628a1b08662c641dd81cf0d322c3435d8b1513c60c3c1248795122e1ce458785cb0d1e10b2219c04507762c4c1ef898c808b073c0228c25161d10a636682e100060f7674089e2808b10a45868b1913c62be458a87290d9a176ca7b86830eee12fc3578473119a22f412481d1008a0f74528442988522c32216cc3d15f110a635687970d9a2c543e0830f0c4a245c46592a92a7e2b9a1d0c25f02b20e821e1c3c31eda37ca1e1c58315710efe270885e872f137c2d28b6c8407077c72d90a704063dc214ac4db0b9a1d547f142078e124fc20f5c1191d7e463476941cf8d4e0d8c8e981cf052a081a0e7d5b9039e2ad42c08396839f0f0c9a395b9040e1b340f58397161a2c3c58a8a51039e2be45738bdb050a2a7c58588dd143622d4a64920114f90e5e103858d077e12fc1cb43bf8786081c3668afd039e2b921cbc3c3040e4d1cb22858d0e4a1abc23a8b2929fe2bac45e9525072d07ae2c093472b720f0c10386cd0d4e2c3c58a858315ce02841cb9523085a07ac57c820917b649947314397840e1b3421442958d9a1102118cfb904620a52103c433289256e41e18397040e2c6424e8b32840f5124adc83c3040e2c5424e8b2e840f081c2ca83bf22de054c21e43bf840e168457e4207840e2bf4adc83c302a63e0455442078e8e0efc35d879912321f44a2495b90786081c0a995731f02134c1cc8479036612ec2e442078e8e0efc35d879912263dec48a88b5122e20ec14c84872aba56e41e186a7161a2ae42c690830f5e093457586152982028430493bd14aa2ca438491050c3204fc595817d040e434c0db81da877f56e41df8b0d143e1634ad48aea877f121cadc83c322de0efc0a987090e1e3e048778a170b1a286a251c1532ae651aa1cbc4330b020e5a24fc6bb079a0c3c56043978d4e0d8c2b595b928922c641cb8af9162a1d1cab28915090e557455a8777078629441779347161e517c4d28a1b0ade1bf2243d1d3289256e41e18483090e377424ec1532ae63e042c68478890f56e4a248581090729f455a82d3162911e625a8af688eb45bc0a985af087b1c3c2bc44298c120284adc86a7085248ec91e847488671104219843c888f16bc8344433aa2a56e42198dba887b10f42c68af088830f0c3538678887b56e4589443387861a9ca6080a10c1210a42168433247a093c1048e8488670f0c9de860901421a9c672847526aa082491d442d80de490423a442981420f0c8178b9f248249b2213c5d70209106e0a984ec88331ee4480406189c20bd40309122881b04648df41dd83ba018a204c59f208a476c83143e387ae41ea1eac13106690f4e1d4864484e7103c0154009801209ca0e7c009039d007e004801e813f002404f43b9801210321dac00918b10e660048f2484170024105438d801213aa03fc00900fd076e00481da84ab002412a42d780120b5a1bec00918f10b1600482c486ef002438641c38012070a19bc00919c10cd60048c8c864f0024243431f80124e7a18ec009136d0c2e0048830861300247614305801251120f0c00903c10be6004867485d3002447f42e78012562216cc009234d0ade004901685570024a9842a98012539a13fc00929c109a60048f7e842b002410a4265801251920f3c00905f1071e00481c6833300249774173801242320b0c00927d904360049174814f00240b040a380123e5a04ac0091a4901f6004916880e3002482c4063801213ba030c00909e1017e0048d3680bb0024475404380123d7a020c00920a900fe004901480570024015403d801201c2019c0331c42388a019cdb91b7d0076153886480371a241534019a5b2141200bcf4f2c9e3cf2004c017012a0064004869906163d8a004c0950032002402e806309ae0c2ca284017802e029c00e4019812a005c019801d12aa25b400c83c707963e244b34019801200cc04a801d002e) (ReplayFast.packedGroup 6 0x1ac10d805519ce122c645804d011f112402fccd907de489402f407183f60a7414f8cd3033e303202ac21b018a011c22b804d191608d465c805510fe4dca026c0c5008e013460681a100bf16f4671404d807217442e6829f03f6208441287cd0fe20004054403588c2426c06d817f188a086c096800b193e17442e68189030e334c60680bb05424d5c3f8882510fe07ec64582351a1232e402a8ce6801717442e6803508c203740058cb900be314c096909b01464cdc10d8ce71916013466f8055118220840fe83310312334a026c04d28a9017e0038fd7006a002c65c8461009a01462e18cde809b037409883d501464cdc10d823919ce322c08a8c6e801708fc0054035809a00d40288c52806b013462980f11972336c003813108c600d467382410c9a01c460680d517d63f5c2e7850f0a5614bc6718cd926461fdc9d040358262031c00380470ba2173c117845500be31bc11c803d204a03546068beb006a00b42f28075011e1f14070811a80bf08bc003802f011e3f5a026c0f11972001c0268cdf08c60c9c02f80e719ce0a1c11c8c8b18de3f5c08ac02f0b9a172c029808f16aa220a026c0d9025a03c465c8cdb008e114c08a9337007a322c10d8241047200e46738c6f00aa00bc464805b017a013208ac5cf08ca11646738cd900aa230443d942b0316338a078ccdb0b9e1734097823f01e22e446a0846319b20144629817f188a2dfc026405180a2337a078ccdb01b2033c6298c0d01e2049c66f40f18b9e17342df8ce3032e14ac6228b7f016b453466c40518b8e336a005c46101ba2e42003c00719aa01441a683430016322c1968bd90ba217342e580e50a06250c935830718de087490f400780a20d1c669812f0016322c0038cdf065a17442e785cd0b96113c07280f1043a088c10f8c6f19ce327c93584f9080a21dc438882910f608041528c0d0c9a117c66c84310a2206846714051800e337c65c832d0ba217340058c8b044207f441588c900aa339c411909f025603c466a84650b86314c0b48175188a2fac0168051048208f464f96eb18dd014619685d10b9a002c645822103fa20a401c800719be00f484d80b500a2336a078c32d0ba217340058c8b03fa208c439800719be173c2e580ad889e13f4202400b800e337c5ec85cf0b9a172c1a5835306b232e400584f90a063354227840510ee21c4454887b00aa339c07885e90b5613940568cd908621444671818b0227170c62940f1800e337c1a58cb9001613e42e585cf06a60d645ec850319aa113c2028877115201546738873101e04ac0238c6f044e03c4629920f046e3e8c2458cd919b600ec60140f1808e05d45f58e11121e02d42458cda80ab17342e58769045e115c31a400b869632e40038cdf065a011c2e685cb0016339c3b4822f08ae18d4464885d06e9002e1ac8bd902260d641a98bd90e1e04540f080f1193e015411b834b1972075c66d80c9025233541f992330015075e0038cdf089200ec02384692136314c062812919aa52b41f992330902125463796ab17d504560788c9f069632e40038cdf065a011c2e785cd0a1e14d466c84490862220c42d81151f5903c608c835917b203c4089c6e1128503c61ac835317b21c3c078811303ae078666c845f1829044e0898cdb018e02f40268c52822702d4089848a83af01541a58cb917b204a466a83f10017002c4a14129800e337c224803b065a011c2e785cd0b9600c49ac805b10b222144368431080a15341b98115860e250a02ac237069632e41ac835506a6001c66f8bd900aa089c115870f01e231bc64f81bf056604540eb87b503d204ac2f3812900d218fc17190f106e2174c0f090f6822b001c66f8115014607ce2e08cda83af09f415b83f88253028c01e812799b6036407bc5c718a5039e119805e811f14bc66c803b008e014c22593c8811b031c0628cdb193e015e119833480ab2f64110822f044e322c6738c6f06a60d640f940538b9e1734287852f19b2112c2184007865a2f642e885cf0b9a172c003805318a601544a1808d02ea13e42838c8b17d633540fe848d104621cc2034055800e014c629832d17b217442e785cd0b96015464581fd104621cc02b84f90dda141ca2a8cd50c52336a02bc1190abd015602a800b000e014c629818b19c603945ec8359037e1b84132810302ea149427b8beb030e0fdc1f98c0d19b20fec66a400780aa32e40988bd90436088411782271916339c6378359011a11ac003803d0a0214947c94053865a011c5ec85d10b9e17342e58057128613e42838cd5011a322c0fe8823104221cc406840500a606d2046c35306b203da02bc055197204c4196804717b217442e6830700ae20840fe8c8b06b21b84081852506de215c40881b5018e13542b0405780aa0c1c65c832d008e214a02acbd906860d3408c80f70206157a023cbd90ba2173402a804718a6049c092811f19be32e46158057065a0d0c1a5834d01ee322c90e81d680af011c629811f185603940928cb9024e337c02b811d17b2173c2e685cb1fae039c824850f09f2141c66c8b5f19a9011e0b4808f009e015c2e78c45008e32e4094812119be30ac0c58fd719c6061c287852f181a3364008c4af0021011e0238c44809b061c6064047811e013c0268047023a17442e7817517d601dc04684d71856048c0718cdf0f8a)) (q (ReplayFast.packedGroup 6 0x143c02a806b00a6378c071807717661ffc3f980550266063c0c88da11df602dcb70937505423a8475e80d904664c146a084611e0e4dc4786406f82d20152035c1691c1101660ba805580de01ac7238e271e2204dc2838f010b8a3c3402a8451088a3c546188f0680ab389c788813700b2391c03785c51e1a035c233803d0436141c780803100d6015427c80531bc6047c01b805b10da01c4240802708023c1c1f5937e80e3389c7888e470b8a3c342338d0b00b1015e02b8f0680b3391c02c806f00d6141c7808d6b091a05f472380bf00a6378c08f819b1cfa3682037ce29026e391c2e296631e1901ae0358e4680af0cb40298de300ae141c0818f0108a23c547df94530049015e02b8f1508a211547808b7d1e19015e19680531bc64ebc7df802480ab031c7868ced018a02fc05c8ebd1ad6368402a932b0922125c156405380a6391c02b806b8b723c4a029c0571e26014c2da8f1080bb05d46b5405382fe017402b81890f66052c029405d825a015c78985b727123c3202bc18b1c8e01648db8f07032e3824098805d19da03940d18fd703423bec1968da100ae48bc33b8c011d420c1c08183231e020a949d78e871e2a1774141405780f2391c76f81251c8a5af45b484a9054a3af478680571d41017e3f28875004d0176723852b00b3170c7884035823a048401e8edf047600d202ac07b019602cc8fd8055129e133202ac0cb2b6d014e5b38f1280a345347834047816e00e60c78da0806b3a1c11a8ea1037a00e41218f1500de0174001802f043605a40ba8e091ad62a9c03b80c12dd21f943f0881b284617cc78085db006a378c07187c507d610742838ea51e2100d60c48efb053a1b8c0c38da0804f0fb4222840080231da4666400b88ce4102003c00b19aa001c28381372cc6009a003ccdf0226011c5f584ed002200d40038c2b006e17442e780e300ee5352023c5c302ea314a01ac02700163354017802d18de2fac0ba8c5300a2035c23081370a0e108401e4027804e314c2e28cda804f002c66a81f319be118c66d813b02d231140ba8beb005a01dc01a8c0d019a009c01e4035800e30ac0718034804f173c2e88007185605a462280e302ea2fac016803700ee1f1c4118cdb0186002c66a81f319be118c023806704361f54013845519cd00d605e800b19aa001c6158037008e17442e787c7006a1fec254810b00a6336201ac5d10b9e5272008c00b19aa001c615850f0a2a02d2005c01119be172c2e7800b015900a6913880300bd004600585cf0b9604dc0088ce708a2100c20284f92cc600a2008c1370016173c2e5846b00222a842024029890a336a008c059089a111466d8cd90022303406880fb19d5004609b80a3193e11ac0038c2b00220c746b38cb91ad2322a008c5d10b9a035c5f5801119160a7c4c881fa8023035c5f580071856011c3029263087e00a428793bb067a0cb414c8bff021d002e43b887110521fb4005844300b2113c2268451088a337c66d8ce719b2004464f802701a2035c6068beb2dc20a6414f8c8b24c600a419e4027800e30ac2e885cd026e0c746b38cb92c8e322a008c00b08a2339c2268cdb089e337c09b80a28017002c62988710ff2001c615803519be04dc00880c5018e023402a8c9f19b6322c62283b501a632e2008c03110da00d466f8007185600dc023805b0436004464f822b044a32e463783231fb900460038c2b006e011c436803100b6086c01a8cdf026e002c62988710ff221ec439833519b6004460680cf204a4f442358cd919ce4e54b6e822919c6322c637819b05624a8c622832d004d004601a8cdf026e21d43f2887110f600c40358cd9002203544358bea80d7173c2e684a9085d017e28a8a3e80ab02fc0b78bea806b002c089401190da21dc0038c2b006e011c2e685cb08ba4f4410d805b017a03246068c9f0c9a4cdc0b9823919ce322c65c8b5518dd002e4388031000e30ac01b85d10b9e05d40b48beb188a01dc07187c4800f001c02a8ce301ca002c66c90490b6a337a005c035000e061c6068fd70a1e0154671817f188a002c66a85cf088a004405b84ee80ab062c01acc53001633540038bd90b9e17342e580e51fae143c01a8ce30a5606840d181971c7614cc29b8cdf181a334c6228cd9089e02e403c855910fa21bc43987f1080a4d5c653937509f20a6464f8c8b1286020417b40358b72314a005c03519be002c66d805519c6062c07b40558016336c01a85bb19bd014e287914c806b002c66d8007006a314c7eb852b0b7e338a01ac00b19b6001c2e785cd02fe061c6228c0d16fe4f0c66c400b8016327c0038461006a337c02a8c53213605fc10d8c450312061c6698c0d054202ec03c80a90fe221bc412806b191608dc67380531fad015601a8cdf08c246cc01a8cdf0a5616e4671403588c2015401a802d17d604ac026c0d7007900d60268ce708ae002c64f822d006a314c078805e809b00d4629800b193e001c5ec808f009a322c0388cd901c203c41158225197231bc09781bf18be33d418c871881c32f642e6802f12f6038463786030052064ca0e40f18076031400380470b9e17343e6887b0862143c7eb40e1805e00b46378de117d501c61f785ff092601c2026c21f0099023e01a808f18a501c69dd8605038a0fd42e9406b8ba2173403840558016327c01a8c5300ce) (q (ReplayFast.packedGroup 6 0x112112c3df07760544a3f839f0ce61c5c17240dd846a2ca45978225157203745998747046e40ec58d8b8f0a9e581c596823d0c2a186410982391656287c382876327ca1aec2119026847b1cb49668d128473153cb038b2d0e8e1dd430c82131656287c35f87630d761e6448a9581134a011426c873b0bb108de59780dd165207447378a8105da2ccc3968afd13a2586c48a40dd965207441318b2f044a2ae411b8e6f15020bb43a68c39165a08e430c80dd0eb62caa11cc7b903a21a3c61f8771074e154c3c78b0c846f098c5948b2f12061d7c11b8b2d01ba10f450f4225846a098c5978b29044a08e4737875f046e03742bf959b109a3a4a06ecb29165e1854a7f8619165a2cac54788df116242f406e82ae84732ca41d482ef18fe30fc164861529fe2a3c59642378d1e10641098b2d1a2621e446e88b915f9089659783a905de0e246ee8b33044a03d4109c6150c32084a11ac1cf13cd08b677b856d1c0d08ae55d8ac1149211d44ed42278d5a1e6c36842258e8e0ea41779205143d088e1708e930005088630d849c829f053c044c0b10111087e02b910a843b0eec5604213a4722caa101c5a7024d080658a8a5113c62ad43118b0e83fb15ec1b14059916a211cb01949300b107eeb448ac115122d1c35695bb039e27ba0f9cabb05a62a0a0f4c477016907860ef8e5b0e2249da0ebd5d71166185a0e2c249049a276a0e0c1cf13de09241258a272b6a2b02082c38d020906fe12882fd0405018e0158063253501ae0358002837b1d9433641bb8206295200cc6850031064e1ee8b1282ff0ef416f40df89c2037a0b9c385282e1ef209cc0e30e5d04be27083170b5504b626d8b6c82534ad485b86ea81b7036cadb41278fa6245c83140078752001cafe411d95be1664569411b9726283208bca95154a166454c4115a8c20ee2089d16101421e92072ca190d72401c3a38a2681ab3dec04192a71452073c4e240c781ca03545ce82f5018d035617a80f102a20e8c12c80d502f9042e05d91f681cb039436e951709c25a8207bc1030ad103c611f8cfe81cb05448e78103021a34e2070c37906f600f204bc40f012e00aa02bc057081a3d7412b825b05fe523206cc56b162a2ad469c87470b361a640e789e304960d8c52883a907a6286c06c89d115f10366177872d0eee24544898f7b072a15bc8d789a51622542c58740d38906034c2c08ddc81a7034c24180d915825a2454483cb0906073cab983bf17a60e6c73196391b91034e069815309065a2407081cf2ae60efc5e98c1b1b9216346b881c105562b32070c0d90905034e24180d301b3163c5cd40d389062b042a9872b14ee5a243ba8edd2ae60efc1cd8e630abe37241bf89d109b63adc1769578819f139433f40658d9a0192066c25b0dea0aec16140cb85fa562a064cad91e91031e0a883a281871a6c231846b093103064528b73170d00ce01985c51b9902f6374869d1f9102d688184170d4240d4250846924a502ce97c8080815b15245f940a993a2402c14240a385c2045a046c3c523fa002a040c613275a1832038ce2b1926304a037c0d7063d01ae1928b2080bb028412a402987be00a202cc72d0619015e1f082c680ab0bcc25240538e523f92028c0c50005011e3bc8ca28073291c1d789d6806b0ccc4164029a30a06148e440258b36583a009c32102f9002e02a806b00a6378c07180290026002c78040138072014c6f18c011e22489c028400b80aa05d46b58077005a00a40298de301c6004c78680db007204cc01b848d004a1f943f08805028e15b478980591e22119c005803d008e00d427c821b185e042402b87d880b3004c786805502ea35ac24680db007204cc0298de3006e048c913844f09fa3c1c22d803d008e2f82012c48d00aa014c6f1938527b2013c0608da10212042c75e8025031e3892012c0131e1a01540298de308ce0ed40738024805300e402a87fb213e201c0148f1118023c040ba8d6b00ee01749c240298ff6201c01480591b4101760298de301c601dc02381470ada3c4a02cc0531bc6038c02a81751ad601dc0a3856d031e3c4a014c055005202dc02e402980f2014c6f181230ffe1fcc3fd80e300aa004c78680db026600dc9ab829900b23af40518f1523963a1c11c803d08c2116c7808f0700620fb401489bd0f8e17d475081bb042501660298de302461fcc02a80131e1a036c09994131d42122c78a8457045a04e402e40138102368405e806f1c12014c6f180131e2615b42558cba802702046d080bd00de382403c80710072014c6f18c011e02004c02c8d6b270a482c565401380aa02046d0856b00264f2c02e401380aa01c40408da1007212a42d98f070322004a040c055031e0232038c4b71a5500e602a816900723c4403885b51e2501c60298de31c12038c01c80711e02143c02a81751ad601dc78880531bc62ecc3fd909f008e4e1201cc0711e02015401c84f90102149c783816902ea38246b58077091a011c02f9384811f21cc013408180aa01ac78980711e02143c02a80531bc605d46b5848d00f500e604084671e1a00e4046c5b71e2500e6038808108ce3c3402a81691c12014c6f181751ad60e0c86f8ae70b022d9401c4081852e015203dc07701c615b49b4407197f2015402e805300e23c4c788850f00aa378c0b48bab1c1101c602c8d6b1e22) (ReplayFast.packedGroup 6 0xb6409f83371d55033602c809b07c2073c01d80010e5a0c1c3bd873b01aa037434f821f22722cac3e086c3029a103c20a841715d6053c58d87650232139417c84ad019a157416b414f8d6617342cf9063122e56c457e414d98b6441c58d86150811035639d83a905de00ec02c809b04ea1d1c183872d0b36035407284d909be160c058814d039a0c4c4218f6513ba55948318b0315fe39cc580414d81f251b4a8d8aed007e52aa058c0b10e761dec20b840b163a053c17c40b18e761dec25a8aed0eca046413280572272103c20a82ff05b212b43e0825b0162157436182d70635039601d859b013601643a3872d16da160c0728843029a06bc5778057096906be20b840b166a015ca2e414d862205ec02c809b0e5a0c4c0e6951b166a2bb491c92f709361b9c07d40e58eea3d948c187de81ab0ea417787470eea1cb42e581d101aa1f7c421831281ab0ea412582ef0e5a360c431856f0729026e04d827500761d1c00080e501aa2ae424f8a1481cb556c07240d5813600ec4e88c7c813709d401d8001013603543d78ab881ab026c01d8915116a073c3a3872d0b02035417783cd138a286c12583a9029a28742c184df208a12d41678615220628820a6c1cf138a245445a891700b200ec3a3872d060e1d942728d8d144208e48ac8a23142e17343598fc081ab00ec48a88b5122e016413a81cf0e8e1cb4183877b13b6285455a86bb038a1cec18883a701aa1d9413284e505d6363455d823922b22af4558869519e1035613a8ab506220e9c0e789db12ca00ec48a88b5122e20cc85c87470e5a2adc11b854f1252160c8228abb0ede112c0d7409b8076244c7bd8915116a245c41990b904ea073c3a380010e5a05342c080d5013625944ed8a15156e2ad411b86bb038a153c4948583208a0c4455d876f08960e9c0d7c1d10d1e18b47ba836d28d20fb48d6409b9ef6073c04d414d98762ae206ac03b12263dec0e787470b02053404dd2a701aa278c04d8a70829b00ec2c08915116a016413a81cf0e8e1cb43bd89db156a1cec188826509ca0e9c1758d8d157645640a6405984ea00ec14282830a9209d401d80011bba1604241873b0a9e09f48a183fd09ca0c441d381cf17a61d1c3968917122a42e445a8f7503e61a7c8ac8059035d0a0e13a803b000237742cd85810906073c5e987470eea1cb41838283050e0da475b8297122e245448988b50ed6185414e8bd508e60ab42e585cd035a2a142c19139289a3aca156c24b2b620e04759868f220606b214ec6b91d910a5e13a828500750a1e01d82750e8e1cb43b788f31eca0a164e88ec885071d1c39691c11ae2245475b919084eb00ec000872d060e05441dd955d085a23142a98581143e0ffc7378652815b1d1c3599063122e245445f88b50bf21dac21180ac84cb1d944ec403b839e0004183872d0ef62cccb4489f32aba2b1417783a900762c9c3b2826504ea2cf47b481d10e7613942d58c7705fe00fca5583fd116e3dd213ad6890ef61ce42c08b1909ca31dc32e426595ee00042c18b3280772c240008b3309be165c3a5854f0a1e073c4f996892aba2b141d482ef0eee1cb42d9858315ee1a9401d88d50e0e2274425858117de2c645a29073289a3a2c189403b8b9617346918b3d168a157ca26913880031cb418381cf2ae6054c1748c1b00022b14b4489f3164e2c243bc82ef0496153c01d8af70d2a099435e86b5145651ac5a2426588de2c9cb44877b04ca15f423e847b05b22b8c39d85ab0ec6233c5a2426589ce2b8a01dc2e9158a1de45849573164e5a240a981cf0d4a3e0ca1984770e2a13cc27a8b1916ea0a543e08b450d7e0204445820d11da00aa000d57318360ba40a981cf0e5a1dd43a3826500022adc57d89e505de1ae49f5824b07a6245c50e946b163e17345b694a309b23e0c574400184ca1d1c3ba957318360ba40a981cf060e1cb43bd854f05063e0c2be857908f211b423e847b05b209d41d380010e02136c142873b0b561d8c74c8917122a22d43b7836b06da00ec55989e11602092c34a9620807755cc60d8e9912321f4448b888f1f0611e435c891112f600ea142caf913c60cac55a4275a0a20c441cc8709037206dc0c8818b1cf100060a982830afa11b4ab98f8308f2153c132832d0e8e306c17481cf0e5a0a1435c93eb0976245c48a8919110e20cc4478899116a1f44874851b0ede17241b5836d14da00ec98f802f005a000465e8963124e0e4c41e82748507153c13287472ae6306c1748153039e1cb438784d90e421c542739051074e0a149f58283152e2452142cab305de29c45b68a1928d62c02141c7470e5a4fac48b8915122620ec44c85190a3610ac083836106be07c41e383e105062ad44ed8abd142a27ec4728abe85070bbca9c42658e8e1dd4ab98c1b05d21cb476486b927d6245c48a8919111e22d43e8827d0a9e1dbc748836b06da3adc4a9803b05de136427390a90abe034c132403baae6306c0a98f830afa11e423684bb067600ec21284b30b9109f655b82d314fd09963e08d28800b3c6c002902c84b341fc5ab425793b60b2c50a42558b062c6a128c6cd07ba1634568424daada157c36087b90d320c1c0e789e322722c3c0948a9a84431d2411042418e761dec34f861f081e033401542398e7244e429687c0846f2adc82285830c2a440c23c4235a0a6))))) (q (q (q (ReplayFast.packedGroup 6 0xbe00d873b0002073c00a8b2f24de1ddc0e089ef005e414c5a7831115820e9c1778291144e00ec9df804715e6513459c8b050b961cd434784730d72360c3ee4047800200542c18b2e80771f040fd90bb00ae01c2017c1cf05261d6c8b18b472a260b840258288803700046b2801582a64bac9c68af30b1a2c52000c3070e5a000400a801b039e0a2c5598abf0d5e12fc115802f157216bcab98f6d2a662adc07784d3190e2ac2017c7390d3e2afc0e78581156a41cc7b1800507862ac48968f79082e026c97c80ab04b21b14040401b80021ee44778015005e006c56e8ab6805f1ee456e8ab28037153c00d830700021ee485f837f11de0054396859d005e3adc53b93bf05da2ad42af8cc9052900be3dc8adc803700043dc8add060e00043dc90bf06fe23bc3608699002a3adc55e81cf277e1d6c44589db0abe2aec09481d11cf5005600083070e5a0e24177803b04c6092c1d4801b002a1ee485f80b101661d2c2a7802f008e1d6c859888b22c60f1c2d7838f01ba218c26f8899116a0b3c8af81ad2abd02ce9df8e6281630e6c9df8af8808f4efc3a1402f802a16742a780010f721a6417787790e5a02cc14a9073002a00043dc90bf049a398200ac0010076092c00d80b10d12005401780ef05de1de4396854f01aa011c0728b011eda173430d951f15f103962d7854f226a321ca998aee81ab000401d824b003602c43448015005e153c6c082ef0ef2137c2c1824506822bbc59a86a50e7213fc2c0878d01362c42023cafd226a2caa017cafb163e12fc30d8c5711722c2c46c8f6d24fe2c6a00ac03b01621a2400d800104c60ea412582ef0ef21cb418385f50d8a1d6c023802f12de25c457d8b1b0d5e12fc2cc847308ea10dc58e950d0c2a22e446d88d91ef60e0444483950b9e1744258814302820054218402f800200ec058802f008f1d6c36286890752092c17785af2a8a581493083c7071e219443182a71796284a017c02f00021d6c362803b0d12098c396830715fa0374a868615258500be2a7874b00021d6c36285f5003603bc01d868904c60ea417787790e5a0c1c2cb84df008e091432d85cf0ba2195c2b98143028203548fa851d0846229c309861525f2411463d88fb005e232c3e388b90da221f4261842e81ab226c44a888f11e61dac30a860b2a1a108cafa8afe8163006c000803b04c60bbc3bc83070e5a2c0c590874b0a9e02c42d78b2d01662cfc362875b008e172c59b950d0c2a521c2e58b3723ea108c30992f90b022c4c7bc80cd8b062bc2023c4df0a9e1d2c17787790e5a235444e91f50846229c30a80468167137c3a585cd22962fba058c00100762c0c00d8b210b3a153c18383a904960bbc3bc872d01662cfc14a842b01622c4c512873b295e39b41bf8deb1dd502ce17786c524c254b41e38a871c620e3a058c6bd0ef2074c14a8b2d1eda2c4a00dc0010076098c1d483070eba16c493292e7003602c41b38369016637ac59f8a2507ca04648338a4b17d21adc75f820703e240742a485fb166d02ce1b385b124ca02b4ab980b314fa0f940f540b38b624b9c93282e10aa602cc2c08e9281670d9c2d880b31d9e33441f28ebe81670d9c2d8918d1e3626046688eb88163000401d85b125ce006c93280b3144a286451180b10d1212fc62b8a1a8167000401d85b125ce006c3ae826307520e24183872d0166033406a811901ca2cfcab99299165a2cdc62d85810c024db458940e58e5a0e2401d83a9000216c4973801b019a035469e866304960bbc34486ff0596435c1108b35039a1ce4802947b21923fea06ac263150e2a1434487b70441033697384fb18e62c4459f80ad800a02b2059c3a904960bbc39683c7071e4b1c431401ba4ca1d741d4824b05de1b14a1e952b078e0e3c43288631796284c00d8a868163000493295730eba16c4498873b01d602b40028a43147a4a642c18a411462026c27f40ad84b2180429e409ba206105c5f680fb1b8901661f286c9295e0824185948526be08144bb8ca080770bbc000872d060e00ec02c81cf13c227944f1854f0e763db44f3829313da44d45ed858313d627a44ef86c50eb63de489680b280b300043ae85b11262499439682ef0076073cab989e1138a27b44f189e70d6212fc00284730b3209640e4853d0232108c30089d309620f245e5888c80771de427d803b039e55cc2c089e68077073c2a989d313c227942ce829513d61604362954513cd00060e7803b0e8e0004396830704ea016404d80ad13b62ae42cd8581156a1cec06680b115761a7c10f8abd20c6245445a876b0ede08dc30a8367200a4be41ad40b1816208f2066c5490a9e2adc3b2811900ae12b2058c6150c320ce2056c03b013601640e7874700021cb417780cd13ce166c2c089e3016227a42e580ad13ca153c26f8397008e53b44f540ad89ca015c4f58619015902c60e780cd007600044f3858113c60c441d382ef00b2026c1f08275060e176c07284d909be279462d85830161033601d805904ea033406a858101b21f04589862322722c3a06ac0cd05de00ec04d8059039e0004396830701ba2c3434f8739043e2cac06a8b8f025a2c6a06ac3070e5a000401d81cf00b2026c1f080dd0d3e1ce410f8b2b029a033458683a904960bbc3bd876516ce418c5b6858d122613645758f7b18ee16ac896839505fe) (ReplayFast.packedGroup 6 0x2944a608ae7003a2d72002c001008a003c00e873b005e06ec344810314a6297400d800522860ff452787450d5e012c4a4824b14ae3094019404b8002293c35784730e8a1ddc4668a57082e012a017c059003a00bc59694c10199016639d95212ace006a022c0ab001e073c3bd879700e2000402c80450e760c441d383c119f2027c5298a4914ba166c272824b05a62914132876518ee046417582ff05222844361805707c2296452784ad024e156c2ae868f05ae090452b4045803a2c340228b1280b31e5c02c40718156003c00e80ad2982040c0388b0c815b00040568797013e294c5288a570b361cec1888a5d004245142ef40ad8d9a1e5c81e40ab8b0202aca60809e8157160400e858d15d5027e00e800114a901ae170806a8137153c3a5889b11f6321428c4059803a08d2007c01d0002016452a800f0b022942022c01d008a2c6406c848280b3003c02c8081a9821604038c58315cd0166a60801d17622baa007c001003a06ec39d80010a1e073c007810300360a4c52d800500b24ef497b84e914ba01c452b9103016a3de420b809b275a19c497c80ab0c2501c65ed8a4e80b30004025c5831499003e2878797001e530402c400f8002293c00783c7009609ec524404b8002293c00781cf139a1e5c287824b07960f345228a11009601662c18478809700040e789cd149e1d443cb85970e76143c35292f72aca2454489889900961a3c52b944d14ba2fbc52c404b8002293c35c84730eee073c093838114b2172c8858a56801f1ae42398001039e27343a887970eee1cec287800f2bd6160c52c8917122612d47bd93bd25ee0e9c1dd944d1492295c381824b2bd1011e44c8164805f000452d401daae6000400e802f0f2e294ca6081031c6611e2019c001149100be0e7801d005e1e5c3e080330b1a0ba40a983bf22723f7c1008b12806700cc00e850f096900ce017801d0f2e1f04352847702a62dd2017d5730066139c00e8797008e00bc7c18478808f000400e8797008d00be01780330d323d8c1d38001003a1e5c25d846f039e054ca908a5314ba273495982d30d2a296452282b928d62842019c001003a1e5c0198047877e293a019d573006500ee0e789cc806700742d08797005e0e24069800109a600cc5298a5114ba403c48a88992b421f2c52c4033803a1e5c1df402f803a1e5c00082e9077e292200ec01d00360f04ab98153298211e41948ae2803b3db400085af2a6607f4346401b8002298200ac7e9166500060e7800113de006c01d83a90496011c59c87392ace2d1c344802f039a005413b883511c60b6c5824015860e073c01792f90002006c0238b390e72559c00a91390f4e1eac00e832d06fe0b2402582bd057e424c0c781a1248200ca017c0010036011c59c8015005e57447bc858315e5011e0008047165e57440008047165e073c4f7868f0e6a172c01d824b0ef20074176801b002a0a4c5a385b1160a2c8c23986af09be1d644684047803616bc00a403b80022b0410e82e9165e160c2c08af328a22c5200ec01b00022a2400e8ac1043a0ba495f8b2f0cd63d8cae8401d80022a2400d801d0e7244e4ab3803b0c2a441c000801b00b2005201dc001168e00543d581cf13de092c1d4803b008e289c25c81cd2a3601662d78b2f0b06160457984171629011e39c869f0ebe073c183804720ba032ca409439200a087c80f4047839e00044f78b470d121ce434f8015060e087c5a086ab0da6236c4178277039a3dc4a3d935f1942068415e403b839e000439c869f002a0c1c025821f0b5e01646b2401d8002006c0e789ef16721a3c00e86151a26566c43c83c711ba38dc5a388b9160900760e7800113de2ce41d482ef01ea073c00089ef1672092c1d482ef0ef2006c5448015003a4a9c1ca83c71c6e2d1c23f9239144e012c35886070ae200be2d78b2e803b074439a83a905de4c6a00dc001169e00542ca81cf13de006c56083a9008e000400a8595005e2d045a7801b15820bbc0e789ef0752007458a858105222cbc2518a26803b2d3c0e789ef0e760a44513803b151203fc00e402f80022d3c00a8595039e27bc2e686b30382006c56083a9005e2c5483192d1122e59045448b3900e22d3c0e789ef160a16cc620809f15e501c60e081cf13de50cc5828c4115e500be0008b4f00362b041778775002a165427c87370b022cbcab98b2309a60a54582401b80020ba40a88b2f0b0210b200ac02f002a006c0bb8310808f2a2401dc3cb289e3df4456401d80ae3d7491c92af2c7900560008015165e574400082251582073c4f78293168e1a2401d8b410eb649843629513078e289c00e92a68077073c5828293168e12fc35789ef0d120054597847324de1ddc0e085f50b9a00ec3308b2311223d52017c1cf000227bc00a8b2f24de006c39d802f1682011c5918071169e0a4c1128b051cda2d1c56085830856075c1d48af31e7a3c0c04d8b3880e300040178b41008e2c8c3aa801b0e76073c00a8b2f24de07044f787970d66414c18890cf15820e9c489964105de0f4cadd8f7b1672289c5448583072a1a7c89c8af3027e1f04a20841725e60852023c001005e2d0400d81cf002a2cbc93789ef060e139401d9053169e0c44560874f0d66418c1d382ef0c8a56ec6c68a2715122ce43b283e10232316c2a383ef087500ee14980ad168d)) (q (ReplayFast.packedGroup 6 0x163c2c88a1f1436415c50b40ab860202aa01ac0f3006a059c12681f3040d03ce01a812d03e6081c0c980f305760b8412282ce832707cc103810d22e20edc0c9403583e600d2035c1c90b1e29f201ad515006a04b462380ef053208641128003059646c412f806b06fe4b7c4e94035853200d431e83b10327089409e80030b0a163c11184e7032507162d388a2807300e40e241bf8d4606fa00fc6a9003d07b60fa81ec8187119c0614243826a0ae2011c71106ed007e011801e844b00d4132412d844a04b211dc5b1043d08263ae820883f31d947c6412d965a07e40969433099d07e60fc8b12844b161409641f98b1e04b20f8c2b103e207e2105c615218d05760ae820a842f165c26f874b06ca0d7408383670a3623f447c4207806a40820eecfa902f906f62c893d8835b444c78c417f806a0f7c1044095812a110412c413b83a204be2c1808c81c32e3c2d98ef6817b19045a7409582a20f6c02140698dd21184b09406789a2002e0b285830359000600580290002436c09d81b900ce356c895837f04ce55cc3b2903b1cf2011417f8069074e081a034c1770265019e01481b905be038420f855b04b501860658581011900f62c680ca80430a1c0a6400b800207cc0fd86c11a7a00a2000c029000201a4033830480030254030800b00020f1c1b3813b0a920f941f083d703f604cc0bc8021017a356c1c3804504763c1401e8b4a817b03841bc817f077a119c23183831a060b5a04ac2df06fd0186005813b0ec20254a50837f23ba3ebc03094b309c502563b0800b00020cfc1a291ef247252cc308860d03e604cc293845d0a46198c33786730ce205e409785ab264e56fc04a81f8801700041218b77001500f65a38b3f0d663c24393812c800304ec146803d044a0b74000403d80520b8c16d813b0372060c0c48191051a13841d3818d05ca0de4070833f06920d141f081bd27a200f478584670c22151c38d81dd017a340c0fc902f03dd02f605e923a83bb19c436586f11f92085c0ee42e585be0a32171c28d03224e3c16fd18105bb040c8c642db851a19f40c182d9202200a216cc10304b50b5e00190df15a10a366ad83a702760dfc1c39033047609d40ba828c859f07cc00142b98476370a121c243057200f2163c32d22790b163a3877509b6466ca4a832f11cd084636681f11e9101ae0f9806b0a9e0842161c103008907762708627068a077208ec2dd21310096012811c857f164cb0a42bd8e4e297215dc103077107b60f68a5485734e0c38981fa856f1ca430c84088107020c48983ab0cb241b443042b58b16043459742198d9a0862153c637054d0a2e1458b0c85670114111813d020616240c942b183e6097e0a891ba806b00d43af81670392161454042478b0a39020d8c585048d00d601a875f0eba1c5c1ef815123860e9412f8fd7036108660f98210818f0ecc06340358ebe1d747eb875f05620ecc1bf87a30f5a1d6c01a82b3043205c412e42b38e2e05448e142b18f5a1c5cad9406b83e601aa157c03f0941029e05382c4855b029c17f82c4854f1afc34b873f2b1e17bc95194a72bc904ce0fd800a81d732b40e840298abe05d4263802903f63db412c40c985221614737402982664abc600855f02ee05d42638103005251540b48669273a0962014c55f28aa07cc86f800b0052028c2d98b8f019100a60778f6d005232b4075420780ba09620fcc13d0b0a088a0f1cd41056a180431c81e2827b081c0fc404da81a0a34af693072baa11a402641138d5e42e446585e10da253740e684b70592044a094c137066900f6235813d007903ae094858301d50a762d785ad00fd004e0a9801285371dfc243800882e7054c0214001800205ca14bc0012af90a56000829a83eb00040fa41ed800207b2149c00117750a460008ef0851f00043a0428b8002224a144c0011d3d0a1e00090b0850b0004733428380022e6a13ec0010e3901b6000806c84f700042094277800227da13ac00123f909960008d6084b7000469c4259800228ca079c00101e509360008a2e818300040604245800236c2120c0011bb108f600084c4847300041ec42378002362a11ac0011b8108ae00088d6844b00048ce42218002594a10fc001282d08760008b7a842b000451b420980025582103c00121fd081600090e6840300045c641fd8002438a0fdc0010f7907ce00087c283e300043df41eb80022cea0ebc0011309074e00089f083a3000457a41cf8002261a0e4c001151507160008aa28383000451441af8002283a0d6c001170905960008bc682b300045e1414f80022d0a0a6c0011585050e0008b06828300045a8412d80022d22094c0011789049e00083c481f7000452f40f580022d6a075c001170503960008b7081bb000454940d9800229ba06ac0011701034e0008a0a819b00045e040cb80022c5a059c001175902c60008ba0815b00045c440438086097410583a508f611f4055c3030055028e000810d03e9027e1c5828e80df46ac4a7806f1bc902360008b30810300046ec804a80e300045a64059800242ba025c0011bb50116000808c807700041ce403380022c92017c0011af500760ac912480372ba44fa89c713f2275461a89fe801f00043df80a2800b3f5c0d340018002003c002803a801f003c0818080801f00140e7801d13cd001600080ab000a) (q (ReplayFast.packedGroup 6 0x529411282a301ea3b946669033090235fc0e3816101c23be416580d304e2358c08e803903ee056208ec22d0b0206440d195751c7e377c82680b90329034e55689c913a63de481481f713d2245c58080d3140e1a2c61e41059fa24a8c0018e7f048a09ac16a824d04ed03d612c82a5054235fc74e9549000503a65268bcf03a101f607a818701d2060400281fb04ea40cc0c7818d06fe0324a4f822d07fe01f207ac0e904ea4cac72140e9918a09d2002c27502a209d493e8005012e0f7c64c81b707420e7c0af87110052041412c40d5812e096a002c27520660f7c0bf88c502a2001472140b396f20ba424d40b182ce1e1a056c0f5036203a413e80d5015a160425f80b10b4602ca056c581015903560d880d5023904f625f86af111e232c8ae411d81ba00d411b40f583620232074c0e90b0a16c401a821f050503a6586858f0b6200d410f828a81cb07cc6a440dd80e203662c28b2e81ab0f9414b40cd875607b204bc5af1eda054c975802e800b16c4995800480fb033403e8209012d033603e81ab012e111c10f80291e3e0334081837f01923b8a066c1b104f9025e0fd8f22810f07ec0008ee50242484403b81751ad901f603e814b04122d9a03ec07d088e52fc03e844715f6166458d407d971e4e3497591330402167c2c88ae8803b021ca0540119d5e3c8c1528db280175184a8a80d902ce00740668747012e002c154877504a60edc08e83b902aa02541f1907b02a20354064837f0c560f1c93e807d0d7638f4784871105d61c5c48a8549116a14343b680ff03c60b5c1a781fb1c0e00447768e9d215217dc2b78b2a81b3094ca3c801d019a1d1c04b800b04a60edc08e83b90192072407d872d012a054406a8285042a18ac93e807d2ab63c243888717122a1524286884f01fe03a40f182d7029d035604a80f2819b01c415483b909a1025e1dc809703a2025c154808d0b0e032a04bc2a9057e0aa41dc8ae707723f8200ec253169e51e4546400b80160ee400e83b7056a2bca00ec01d0b22002a00ec3b7021a0072005c00b006a0502005c3b903a241ec2608687076e0ee4154800b0e8e1ab40aa83c7200e57c411389170c2a232cb0e82c90b0607bc066873f0cbe4b5c93c8096803b0ee400e87270e5a036200ec25328f203241dc8aeb027a1d1c1dc819f0c2a186c00e858515ce087406a84dd0d4603745679125078e04fc0e280f481bb1c4438b82fb0bd9007609e819f0c4a18541dc8aed02aa1cfc06e865f24f2007413940dd8e7e04f435683b90e2e0bec0d780e501b203741b4819f0c2a186c06a914f040a0c3c07a8423122e11cc14492b0835f0ee494e419f98660f1c83d413d806a0ee457b410181421aa47bc841701f2077c15740198d56186c00c4047827a011c8e28044808f04f48e281d3029a092c1798689027a24040a0800f0286011c04682030b4e053c02a91bf0d8e083c33d89771a65011e0a182c3019604f43bf841f00aa00cc0a793ef00e1003e0078047020206bc0f9819e835f07cc1128003020609fc214858927f9067e112825700050406023800f04a20f6c43382c300c3163c55a4047801e011c1ed814c808f07cc09e400f84a20f1c159800f07c2011c148814100c2274c16981ae80c31ab434486d511b23d9497481c8808f0e24128886705660b0c02380610ad6054c9e382351c2604048fd819f031a06946bb8df51cbe084403b811f2422143c10081408203094443380470566003c1c482c300c2054c9e382351c2615ac14c8101031236ac6fa80bb1ca5040602382510566003c1c48867058601840a993c70ad60a6408081a3046a397c6d58df51c261b646354101808e0944159800f0712219c16183e100c2054c9e3877f09c2079c0d481010a7609ec253828e82030e24128886705660b0c023806102a606a400783e11fad0186065808d0b0e0742023c25105660b2400783e10712219c16180612b5e4ca47c181530b2a069438a84f301120a6c08082930282032c0a180331d3207f4023891480c30e2443382c300c10ace12882b302060af62c78b1885671ab41e3807321e909461f38250852312fc0a14251844a00d40f9800305860a440a985af25d60942148c1f3006a0894159800281b70c2c15e80db059d07c6290855e809709d4081804a819303240f882912866164475941f19d06163c14840a3874e028a01ac6cd006904b636681f0801f1b340074095812a04b2034c06902590a9e153812c85671b34159404d809a04b2063c0c70259047608e812c827b1b3409e406f80de04b20f4c6cd03d102d636680b48187030c09642978d9a0a5a0dfc6cd037d0a563668294803f007c096430b9bca04b216ac2d502590a26366828886073c140964301a7ca04b217fc66902590bf6ad5812c85f3266409642f7a6b604b20edc1db02590bd63668470815f02bc09642ed86fa04b2174c6cd11410b96739812c85c7579c09642e1acca04b216fc63b02590b763668c8685b7570409642d7a28204b2167c94f02590876366821c8597529c09642ab855604b215ec66502590aeeacb812c82c3058409642b9a11204b2158c637025907ce36681f2851b1b7c09642878db604b2132c6c30259097e360812c849b1a6c09642258d9a0b82111c4cb02590866264812c840f1ba409641938de204b20b3c733057903ce0a881c10b0a) (ReplayFast.packedGroup 6 0x2ac8968b290c2e3dd459583fd00c62e2a007c00f2a1101560038019238a04b200cc007022a011a003c04700ae001ca19917328c611843bf8f830e1e1c546cd80650332109a003c03b00b60b0c3c280570076001c02d82c30d5a011c02a8685075a4ca42ca93e92a79001e003804700ae00ec5a7806122e6518c25b83fd003228ac3588949167a07a415e4019808e015c030917328c6118425b80a1000e2d3c01d864729220ba46548b45074e0062030c00700b600ec16182bc80b7001c433405783e6001c0298b330d5a015401d8685165e377402d830707562994949804527d2287c486824f117e232c835805680b7014c0dd825a80af2cac2ba8afc800f00ec342805500ae014c02d81bb25262434023810315fa1abc03089e7024e242c0038b2908da02d2030c03b00a606ec39980470d0a040459494ff0225016e02b81b10075015ea99804680ab0154030803a80ab014c55c9433008d014e2c2803a808f00ec01ec591003500ee01d879700aa54cc01d80ad00761e5c01a805503e601c408182c301f6040439681eb047a189401e81c9240223ec0898142807b00ec3cb803500aa07cc161810103d608ec019807117b6050a01dc1f300e2050401d806b122e232c02d8047007a4aa400d8101047a015a01ec03d0a1e00ec03886150c36014a02dc071028200f40358915116a143c01d810301f61cb40e480c92c06537c30a805380a6053a01ec03300e200ec08180fb0e5a05042cf9043122a22d402d90448077050403880cb007600cc01e859f0c2a0d5a01dc0cb00e2154c0a0874703e601ac48a88b521061eec9698615029e07ac2c0858d011a006c946928f02ae056c01d826905ce011410681e080d727440a1403d828201cc035803d003501ce06580711fb623cc7b2900f028501ae0a080710c36053c31281eb0196153426d850f0e561d1c3ba81f30b3e410c2af8915122634a444c88b521520b142c082eb00d602340239239033255dc0e080fb03ea19140a64053820603ec0198053220607ac038862502861abc39684bf015211d44a488bd0282074c1fe81cd114e028421a80b280a7050c357876103e601c400d82350d0e11bc9e38f4b1a36347c02981410b42274448b888f119604f44698f910d8e0702029c61500e6014a02dc61500b60154039d10303d61894038405b82861abc30a810301f613e40eb81cf0ea201c439695a70c4a18c43178917122a07ac443888f1196211c45a873f2206006c11a868708de2ee40ff86f7017601cc3b78551247e016c3f2886d180a123cb72810b04da0c52039c0710c4a07ac0f980fb03ae0db40648bd7008e1f9413186a32dca0d4202bc8b9028501560a0813b00a603bc2d78f6d04fa00cc00d82dd0285014e0298d3d0ce2417c12c4053a78e08d407281430b6219c43d4905f1fea023200dc01b0087025c12c401b95ee014c021809503a201541eb805712261f3c12c8073021a55ac1d383b721b200bc00d8f731499006e021879713d20a9c00d407384b209fc029405780a601541eb83c7008602540798e3d20522a4202ac05302a2010c04a879700ae020c73a8595207629cc02a405780e6015c0298043012a556c079405780a61d4c3a8805714f101ce0e8805302a2465c48987cf00e6014c7b7919703a203a449689de8107074402981511ede465c0748043012a03cc35d87971cea2934348903b0e66510c574404380a61e5c433825902a2010c15483db05ea481c00140738e66293202bd03b15d1015657485a515d5014e5588053079a034c0e88af3142e1c9c02b807306ce020c57485850b3e23e457588f30efe3d9402a8bbe8107041402bc1d10f2e2ac457987270e8e014c1e68a1703f6034c066804500ae0f3450b83c703a2167c502830b015e56dc167407383a22ac41e68a1701a60bcc0b18ae90b0a167c575877f00aa2bbc35982b715da5414348953513bd015e574805708360962029c1d11562034c0708083065a029c08e8a5d14d6470448b8915217222fc45a80f509f2014c2ab807314d21a2c0e588f1224e0b4489b808f10a901ce08e8ab101a6028c574876503a2038404180f50e7e03ac52e874703a2059c327823905d619b2029c0a315d203d408e81d11562034c0708083014e29ac3598073139e29748e08915116a1d1c0b380530ed629a430a873f24f2197c207876503a2161453382ad0cd904760518ae9020b034c20f810303dd029e07a810301462ba407a84e503a22ac406980e101061e5c52e91c1122e244c46586f9139e298c08288670f1212fc5b193c70c2a348453482390cbe1cfc0df840f097a029a082c1d11562038404180a315d229748e089130df2273c3e780f50f2e0b7c07f82ed03f6033415d90d914d103d688a81d081c3028c57480d30b361684070841b15d503860698ab103a2015c5ac8b53145a107c71e8fa514c5028e2cf81d1222a074455880830146040c53140a383a2445408181d10b0a038455886b900e616a4041911712261f3c48a88b5139e299c52e8167208a18540e880830f2e028c0fd81330722436409f8a69273a2f4414082e281c3074488b89130f9e1a142c78ae7020603ac05840d394f22ac40f28af2807301f4002827520660544079837f019249f40fd80491b3e043407a8ee5020a096413a810d048e054493e80f31d3a0a7c00194391cfe)))) (q (q (ReplayFast.packedGroup 6 0x112024c00503f600cc6db800f1b8e350c03b8043817e17142e18df51bee2f345fc8467026e37bc6f48569091a4e141f6844509f2497a019c005001e07ec00381a1034600cc0218ee7009e05f409580490b6605cc00985c31e42385c6d78d7900963bd2009c17d000e004c5bb94b505c63542025c005024a06d4b5c880f0532427c0de8020809301242e18d2c802b0014003801500b22b3415c85890095013e021800503f6001c00781a1034600cc7328e4b18ce05f402485b302e6134ca198103003601142c882b90041012608c85390a66037c0234043800a001c0fd800f0342068c019817b000a07ec14e807f02320b640234041832e066c6c34033800a069c69d95a5026216cc957938905fe3c9a016c1ef070615a2014c0c303dd003e002800f0b66143c0fd818f0092062c0c28191037206dc0bb8175026600a40168033008235146db8e17016e463c000852717f2000c7038e0f006a38340948121088a12341f6821b048246b2020c00502ee04cc0ba81fb00f20e2c0208df71a862fe401e80b7231e00d43f793750006119c0738dce8083001403c8b6f01c6202440587fd0fe6335c088804f26ae0f3c05e40339b12361c6d789ad16de00044048d9f0ffa04e2016c0050266143c0fd8049005a36246c389ad006500b600281330a1e07ec00380411a8a36dc2e0802d00ea02dc8c781231c26000c143828d115e386c22b8043213e4f649c2848100d23832021c7fb0faa043c10d822f065a0e1470340418a1e001c03c838b0066350c2e080b7231e37d4001828d007a1fbc9ba93571b9e0a64aa4933704660b7c118403da13e201c851814880672dbc09188090ffa335a014c00502ea143c0fd801f1c16379c6b6807901c600a479086512c9100a6002817503f635b428780870a4e2fe42c1858121463c6402f8f16801f00140c58185031e06440fd856b2ae600cc196800f003e382c6f38acb01c620243fe8109024600a4790400f800a06dcab981730ad607ec003803d001e040c0bb802902ea04cc02084d31c2e37dc6bc8b650716463c7a28dfb000603c40ed40419b12027c6d7403d800a05cc0fa8b99026500ce002819102e607ec0038033008a03241bf80db159a3b92019c19103160614002957302e607ec00381030abe398c0ba803d1e4206b401982f900d900f6002800700b22b34155803c80673c84557821900d9008e02081f4803f00140fd8da2800b010c00f8097004600142c28b1a800b008c002800b01aa0404003825f012e01ac932952b006616145948a55143e2a043458aaa8067161455c40198b0a0062011c0050142002c06a8101003e00cc0f5806b24ca053407d82ef003e00cc038800701aa097c0e080631a7a16c41bf80c9039208843ab814f1796218c11588f7027e0e9c0be818900b5001606a801f0046050c019806503d649940e08103012e0234239877703a65844424803300e2001407d8a9d04760722011c01f012e008c393858516362bf491b8007012e019459489e70d26092435e806f2a2e295400c80b12d921dcc48685e308da20cc1fe827901160bda037c09713ce1a4c06a877d157223a43c3890512163e3c52a90cb0dda2a02032c0d50e7e440c7bc80cf020637f2011c09701b1007e04b80dd003e008c032801b00de18542a7874b01aa001c04b808d1652396417e88fb1656536457e406f81aa025c8818b2880cb007c04b85910119008e00f8097011a00f400f8097011a1a2c394854f0e96008c30a8e5911ea1f3c3c3806b0031008e00f80970a9e01945958023114d01ae08180d480cb025c6408afc8047007c06a8097011a1a2c394854f0e96008c0328e588047007c03580970c32008ca598b2a80d7025c39e402381aa007c04b808d0d161ca42a7874b00461dbc032c06511e9008e06a801f012e023434587290046225c032c7cf0f0e040c00cc08d0032227c0058ab880470d9c211801f000e03542a7874b0a1e147c08380530132028401181030191008e00380970c322cac3ad824d04be1df41f28213041a09bc1af82610045007e2c284df0b2e153c28780d5000e01ac3af8143003e07ac39f8065029e160c86392a50035019615882e5229a0c0200fc00700d6050c239825f2a76143c1f2875f09be165c3bb854f0e96035404b877d0b961ca4640814f01360194473812f05d6006c10b820f041a0704b0881d30142007c02a82f901f2070a035c54f00d6053c03781eb1902050a037c06b029e137c2cb854f01aa160c00d91030416050a035c50f01aa001c3ad806b03d61cfc15882e5081e453c20a843880d71d6c0e484df0eee1d2c00385cb0e5201944738c9105e203eca8b814c80cb153c3a5889711ea47d43b584230c2a0c02031c00704be54ac0194005874e001201ac49b00690186333866f040d0176132806f07c247ec4fe405b81fe03e4240800702d205d402a8057000a381476d8d5f00f6375a02bc2ed00b9015610c841080a7453417c82190935011e064837f1c7e170c77a403b8142076201ad0df00350066720808c801f1c5c39083090af9001e01d8047000e00d400c800f00a611dc948810d2aaa057448383a70b2a0f1c1ed879f0529014e0038019001e054401a8053008e00ec3428b3313ce1ab402a8a810ea6390452a87331ee61bcc8aa890d078e0ffc85c825d011241e40ea803f0e22) (ReplayFast.packedGroup 5 0x2e0998023001600140fd80450142096200ac005005600dc00781fb023e005400e817b003e2f345fc8137006a00a4957943b08d6143c08180392aea381c7748eed01ae22bc24580e3006211140288bbd2a4d00e600380c9065a40cc89e8045018a0bb40014029800a007c09b801d02f6005400781fb000e00e408183990ad216b40144039800a04cc01d800b918a002c01c403b800a04cc01185b30a1e00ac083800f03f6001c02280a1013a0b3c46381dd07d24cac19691eb227900d600f801d007600f40818501006a024201ec005003e00ec00e817b001e0e640f880358a5200d201dc1372876040c9da4035800a090c09b817b026607ec003803501ae119c1da88c70ad2013416d810304ca00e201ac00700c2064c6ad86e12931007e002801d02f604cc00a802b001e07ec0038e4900fe413406b850f003e04d4121831f006a031405c800301da08fca4c80852656076c02e4035823e00dc2e18e171e5a3a3c7a880e3006208a42289526803f007c07685c31c2e3bd45008fcf28ad007e08f81a526560a642e18e4f1c2e3bd4071838b07a1007600280150056041c00781fb02fa007c019801d0a1e009c07681a50069007600281fb002a003c0be8033003e00ac01d801d004d00ee07681a5007500ce003832116ee0dfca5a803305c251e201dc107006b170c6324033800e0c845bb8243296a0c0c022401d800a16b400f8015005607ec0038bf9026e00d4233800d0ad2040c00e804504c60bb400180331b1234fc50090972dd100ce23380d11a3a423c9ae803b007d0076002813703f62fe401a84670ad2040c003903b012a0dfc0648d9f04b2007417b401f800a00540158107001e07ec00380a5034e007c1c483d7018e0dfc06480471c0e358c01380e3007a143c219401f800a0054007802b020e02940d381fb003e143c2d9856b004e00cc2e18e16806700140b68acb07d2202c14c87f318d5009eb7a8bf90069007e00280150056047c0fd801f0ad616b496e85c50b86384cb7a8e16803f00140fd802b002a009c0078107014a007c0d34027823e35142e18a0125ba16046bc87fb0b062f345fc88731aea009c6b9401f800a02e408f81fb003e011413186e32dca0a643f283e90ffa0cb4087401f820603f42e181ef005a12046a78e16802b0014015800f03f605440a9819d033605c40b785b302663b9c2878015003e35b416c80750065005616380148067047c02282631a9500ae002800f03f600ac0cb80411b8e05bc6a18075008500ae002800f03f600cc6e3804902f617142e18df51bee413406b96f5179a14842338137118e333c00685690142578c015810324fa)) (q (ReplayFast.packedGroup 4 0x31c01282d302de36f408b4001800a003c0fd8007036e06e400a800b1afa16d42db8d791aee000423388c728aa358c2b480c9207605dc00680570089002e002816b00150056002800f03f6005400281b703f605d42da85b71af235dc23380f68027003c0099329249a00ba00ac1751af9002e0bc800a802700145b34009802600140d9800f03f6304c7158467002a41346858099003234cc6fc91b723662f7466781190a620024133801f81923bda00cc005001e4ca45b34013800a003c0fd801302de0052009c005020e06cc00781fb0352004c099817b002b16e46be4013800a06cc00781fb0026304c68e8e2a8027003c00283a7036607ec0038e2b02fa030c09b80a10ad2040c03e400f800a00ac00781fb000e005400c8103018e004c0bd8133073216b40f780a10101004e007802b002a006408180130ad6096a009c005001e00ac00a801901fa040c0fd80130b5a06c40168b0d1dfa0592009c005000e07ec007802b020e005400c8103003e353407e85b3004e054c00982c1137237fa00fc50f004e3994898805300d9006600281fb003a353400c8171006637fc71f80e300ee03241968c890ff6427c4038145028e0e242c1804504c6024a00cc00503f6001c099817d1c86054c0ce819b008a0ae4725801900410076002816f02f6) (q (ReplayFast.packedGroup 3 0x1e007932904b6000e00280130002022c00781fb000e0024005805500a6000c6098f4924863a6a001c00503f6022c00380550902088c0068e2b036e0c1410d80150006040c07c81770266015c03e40039e4636cc5fb82a100224cdc00140159e7a3d3c2248189030606346fc80171c3236cc091881f19ad003600281fb0116009a005c0050012003c9268013000207ec00d80c104aa019c24482cd2c463d22004c0050026000400781fb000e0024081837f003d00262728d33011607e42ad8bf9001a14247978c77091a006c01f82f68003001400781fb000e00240008e691a9a304c71580d7118e4ca45c7811b003a) (ReplayFast.packedGroup 0 0x281fb001e00040098003000e006c0f7848d0912492c7978d6f1e91)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34379 : (runProg 6 (evenMask 217) (s34379,get4 s34379 0) p34379).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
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
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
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
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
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
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h48 h64 h74 h78 h79 h96 h103 h110 h112 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u14 := (R u78 Z652 78)
  have u15 := (R u79 Z705 79)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s34379 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3428,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z943,(R Z5140 u103 103),Z943,Z943⟩,⟨Z1734,Z6034,Z1734,Z1734⟩,⟨Z2646,Z7337,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z208 65),Z3647,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1113,(R (R Z5435 u32 32) u96 96),Z1113,Z1113⟩,⟨Z1924,Z6394,Z1924,Z1924⟩,⟨Z2753,Z7525,Z2753,Z2753⟩⟩,⟨⟨(R u74 Z482 74),Z3866,(R u74 Z482 74),(R u74 Z482 74)⟩,⟨(R u121 Z1279 121),(R (R (R Z5603 u32 32) u96 96) u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u74 Z2166 74),Z6618,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u57 Z2926 57),(R Z7747 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u79 Z733 79),(R (R (R Z4459 u32 32) u96 96) u124 124),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R (R Z1443 u96 96) u124 124),Z5700,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u48 (R u46 Z2349 46) 48),Z6904,(R u48 (R u46 Z2349 46) 48),(R u48 (R u46 Z2349 46) 48)⟩,(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3498,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z978 4),(R (R Z5241 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1764 u66 66),Z6174,(R Z1764 u66 66),(R Z1764 u66 66)⟩,⟨Z2674,Z7412,Z2674,Z2674⟩⟩,⟨⟨(R u78 Z274 78),Z3729,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1137,Z5483,Z1137,Z1137⟩,⟨(R Z1975 u110 110),Z6454,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2785 117),(R Z7596 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3954,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u74 Z1326 74),(R (R Z5621 u32 32) u96 96),(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨Z2216,(R Z6672 u64 64),Z2216,Z2216⟩,⟨(R u121 Z2944 121),(R Z7790 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4536 u103 103),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1497,Z5759,Z1497,Z1497⟩,⟨(R u48 Z2409 48),(R Z7000 u64 64),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3237⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3550,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1015 68),Z5299,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1817 u103 103),Z6242,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2705,Z7447,Z2705,Z2705⟩⟩,⟨⟨(R u4 Z346 4),Z3793,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1178,(R (R (R Z5518 u32 32) u96 96) u124 124),Z1178,Z1178⟩,⟨(R u48 Z2044 48),Z6506,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u117 Z2834 117),(R Z7659 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z618,Z4260,Z618,Z618⟩,⟨Z1369,(R (R (R Z5644 u32 32) u96 96) u124 124),Z1369,Z1369⟩,⟨Z2238,Z6762,Z2238,Z2238⟩,⟨(R u121 Z2981 121),Z7834,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4704,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u78 Z1545 78),Z5826,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u48 (R u46 Z2465 46) 48),Z7196,(R u48 (R u46 Z2465 46) 48),(R u48 (R u46 Z2465 46) 48)⟩,(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3591,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1070,(R (R Z5351 u32 32) u96 96),Z1070,Z1070⟩,⟨(R u68 Z1857 68),Z6338,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2736 53),Z7480,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z387,Z3830,Z387,Z387⟩,⟨(R Z1230 u96 96),Z5575,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u57 Z2100 57),Z6550,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2902,Z7699,Z2902,Z2902⟩⟩,⟨⟨(R u79 Z638 79),Z4368,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1391,Z5666,Z1391,Z1391⟩,⟨(R Z2290 u112 112),Z6833,(R Z2290 u112 112),(R Z2290 u112 112)⟩,(R u121 Z3039 121)⟩,⟨⟨Z899,(R (R (R Z5116 u32 32) u96 96) u103 103),Z899,Z899⟩,⟨(R u79 Z1596 79),Z5970,(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨Z2582,Z7255,Z2582,Z2582⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3445,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z954,Z5170,Z954,Z954⟩,⟨Z1738,Z6054,Z1738,Z1738⟩,⟨Z2659,(R Z7361 u64 64),Z2659,Z2659⟩⟩,⟨⟨Z225,Z3680,Z225,Z225⟩,⟨Z1117,(R (R (R Z5440 u32 32) u96 96) u124 124),Z1117,Z1117⟩,⟨(R u46 Z1939 46),Z6406,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u53 Z2757 53),(R Z7551 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z514 u15 15),Z3875,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1299,(R (R (R Z5607 u32 32) u96 96) u103 103),Z1299,Z1299⟩,⟨(R u74 Z2178 74),Z6634,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R u121 Z2930 121),Z7754,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u79 Z737 79),(R (R Z4464 u32 32) u96 96),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1447,(R Z5715 u103 103),Z1447,Z1447⟩,⟨(R u46 Z2354 46),(R Z6931 u64 64),(R u46 Z2354 46),(R u46 Z2354 46)⟩,Z3197⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3505,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z986 4),(R (R Z5245 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1777,Z6190,Z1777,Z1777⟩,⟨Z2679,Z7423,Z2679,Z2679⟩⟩,⟨⟨(R Z302 u15 15),Z3756,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1156,(R Z5496 u124 124),Z1156,Z1156⟩,⟨Z1984,Z6470,Z1984,Z1984⟩,⟨(R u117 Z2789 117),Z7620,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4139 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u74 Z1334 74),(R (R Z5626 u32 32) u96 96),(R u74 Z1334 74),(R u74 Z1334 74)⟩,⟨Z2221,(R Z6685 u64 64),Z2221,Z2221⟩,⟨(R u57 Z2948 57),Z7806,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u79 Z753 79),Z4556,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1505,Z5766,Z1505,Z1505⟩,⟨Z2418,Z7025,Z2418,Z2418⟩,Z3246⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3568,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u53 Z1027 53),(R (R Z5327 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1827 4),Z6274,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2716 u124 124),Z7459,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u4 Z353 4),Z3799,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1182,Z5528,Z1182,Z1182⟩,⟨Z2068,Z6515,Z2068,Z2068⟩,⟨(R u117 Z2847 117),Z7675,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4280,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1374,(R (R Z5648 u32 32) u96 96),Z1374,Z1374⟩,⟨Z2242,Z6787,Z2242,Z2242⟩,⟨(R u57 Z3001 57),(R Z7841 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z854 65),Z5072,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1564,(R Z5836 u124 124),Z1564,Z1564⟩,⟨(R (R u48 Z2479 48) u64 64),Z7213,(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,Z3323⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3606,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1081,Z5357,Z1081,Z1081⟩,⟨(R u68 Z1863 68),Z6350,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2740 117),(R Z7487 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z3837,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R Z1234 u96 96),(R (R Z5589 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u121 Z2117 121),Z6562,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2906,(R Z7711 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R u78 (R u74 Z679 74) 78),(R (R Z4424 u32 32) u96 96),(R u78 (R u74 Z679 74) 78),(R u78 (R u74 Z679 74) 78)⟩,⟨Z1398,(R Z5677 u124 124),Z1398,Z1398⟩,⟨(R (R Z2294 u112 112) u124 124),Z6846,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,Z3072⟩,⟨⟨(R Z913 u66 66),(R (R Z5121 u32 32) u96 96),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R Z1601 u96 96),Z5986,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2601,(R Z7271 u64 64),Z2601,Z2601⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3471,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z964,(R (R Z5195 u32 32) u96 96),Z964,Z964⟩,⟨Z1749,Z6070,Z1749,Z1749⟩,⟨Z2663,Z7385,Z2663,Z2663⟩⟩,⟨⟨Z251,Z3686,Z251,Z251⟩,⟨Z1125,(R Z5451 u124 124),Z1125,Z1125⟩,⟨Z1954,Z6418,Z1954,Z1954⟩,⟨(R u53 Z2761 53),(R Z7566 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z519 u15 15),Z3881,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R Z1312 u10 10),(R (R Z5612 u32 32) u96 96),(R Z1312 u10 10),(R Z1312 u10 10)⟩,⟨Z2194,(R Z6650 u64 64),Z2194,Z2194⟩,⟨(R u121 Z2934 121),(R Z7762 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u79 Z741 79),(R Z4472 u103 103),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨Z1470,(R Z5726 u103 103),Z1470,Z1470⟩,⟨(R u48 (R u46 Z2362 46) 48),(R Z6945 u64 64),(R u48 (R u46 Z2362 46) 48),(R u48 (R u46 Z2362 46) 48)⟩,(R Z3207 u110 110)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3530,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z999 68),Z5254,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1789,Z6210,Z1789,Z1789⟩,⟨Z2684,Z7431,Z2684,Z2684⟩⟩,⟨⟨(R u79 Z321 79),Z3775,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1161,(R (R Z5509 u32 32) u96 96),Z1161,Z1161⟩,⟨Z1998,(R Z6489 u64 64),Z1998,Z1998⟩,⟨(R u53 Z2810 53),(R Z7632 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4179 u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1346,(R (R Z5630 u32 32) u96 96),Z1346,Z1346⟩,⟨Z2225,(R Z6706 u64 64),Z2225,Z2225⟩,⟨(R u57 Z2952 57),(R Z7817 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u79 Z757 79),Z4600,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1531,(R Z5787 u124 124),Z1531,Z1531⟩,⟨(R u79 Z2446 79),Z7034,(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3259⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3577,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1056 117),(R (R Z5342 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1834 4),Z6306,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2722 53),Z7466,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3805,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1208 u32 32),(R Z5540 u103 103),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2079 u103 103),(R Z6532 u64 64),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R Z2880 u64 64),(R Z7681 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4312,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1379,(R (R Z5652 u32 32) u96 96),Z1379,Z1379⟩,⟨Z2252,Z6800,Z2252,Z2252⟩,⟨(R u57 Z3011 57),(R Z7848 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z882,Z5078,Z882,Z882⟩,⟨(R (R Z1574 u15 15) u32 32),(R Z5860 u124 124),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7227,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3337⟩⟩,⟨⟨⟨(R u68 (R Z174 u66 66) 68),Z3632,(R u68 (R Z174 u66 66) 68),(R u68 (R Z174 u66 66) 68)⟩,⟨Z1093,(R Z5365 u103 103),Z1093,Z1093⟩,⟨(R u53 Z1879 53),Z6362,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2744 117),Z7506,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3854,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1248 57),(R (R Z5594 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2125 121),Z6574,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2910,Z7721,Z2910,Z2910⟩⟩,⟨⟨(R u78 (R u74 Z684 74) 78),(R (R Z4435 u32 32) u96 96),(R u78 (R u74 Z684 74) 78),(R u78 (R u74 Z684 74) 78)⟩,⟨(R Z1417 u32 32),Z5685,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R u46 Z2304 46),Z6861,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3076⟩,⟨⟨Z917,(R (R Z5125 u32 32) u96 96),Z917,Z917⟩,⟨(R u65 Z1692 65),Z5998,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2610,Z7280,Z2610,Z2610⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3489,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z969,(R (R (R Z5236 u32 32) u96 96) u103 103),Z969,Z969⟩,⟨(R Z1760 u66 66),Z6094,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨Z2668,(R Z7396 u64 64),Z2668,Z2668⟩⟩,⟨⟨(R u78 Z263 78),Z3719,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1129,(R Z5463 u103 103),Z1129,Z1129⟩,⟨(R Z1971 u110 110),Z6442,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2781 117),Z7582,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u79 Z538 79),Z3885,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1316,(R (R Z5616 u32 32) u96 96),Z1316,Z1316⟩,⟨Z2210,Z6666,Z2210,Z2210⟩,⟨(R u121 Z2939 121),(R Z7781 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u79 Z745 79),Z4508,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1474,(R (R Z5740 u103 103) u124 124),Z1474,Z1474⟩,⟨(R u48 Z2403 48),Z6976,(R u48 Z2403 48),(R u48 Z2403 48)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3539,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1008 68),Z5269,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1813 u103 103),(R Z6230 u64 64),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2696,Z7438,Z2696,Z2696⟩⟩,⟨⟨(R u4 Z339 4),Z3784,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1165,(R (R Z5513 u32 32) u96 96),Z1165,Z1165⟩,⟨Z2031,Z6493,Z2031,Z2031⟩,⟨(R u53 Z2820 53),Z7649,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4212 u103 103),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1363,(R (R (R Z5640 u32 32) u96 96) u124 124),Z1363,Z1363⟩,⟨Z2234,Z6716,Z2234,Z2234⟩,⟨(R u121 Z2977 121),Z7824,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z4644,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨Z1535,(R Z5804 u124 124),Z1535,Z1535⟩,⟨(R u48 (R u46 Z2458 46) 48),Z7189,(R u48 (R u46 Z2458 46) 48),(R u48 (R u46 Z2458 46) 48)⟩,Z3292⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3585,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1064 117),(R (R Z5347 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1848 68),Z6318,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2729 53),Z7474,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3826,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1218,(R Z5548 u124 124),Z1218,Z1218⟩,⟨Z2083,Z6541,Z2083,Z2083⟩,⟨Z2893,Z7691,Z2893,Z2893⟩⟩,⟨⟨(R u78 Z633 78),Z4340,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1387,(R (R Z5660 u103 103) u124 124),Z1387,Z1387⟩,⟨Z2266,Z6823,Z2266,Z2266⟩,(R u57 Z3015 57)⟩,⟨⟨Z891,Z5101,Z891,Z891⟩,⟨Z1592,Z5914,Z1592,Z1592⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7242,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3641,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1101,(R (R Z5431 u32 32) u96 96),Z1101,Z1101⟩,⟨(R u117 Z1907 117),Z6378,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2749 117),Z7516,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u78 (R u74 Z473 74) 78),Z3861,(R u78 (R u74 Z473 74) 78),(R u78 (R u74 Z473 74) 78)⟩,⟨(R u121 Z1271 121),(R (R (R Z5598 u32 32) u96 96) u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2136,Z6594,Z2136,Z2136⟩,⟨(R u57 Z2918 57),(R Z7732 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4448 u32 32) u96 96),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1422,(R Z5695 u124 124),Z1422,Z1422⟩,⟨(R Z2344 u110 110),(R Z6877 u64 64),(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z938,Z5133,Z938,Z938⟩,⟨(R u65 Z1703 65),Z6018,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2634,(R Z7291 u64 64),Z2634,Z2634⟩,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3430,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z945,Z5149,Z945,Z945⟩,⟨Z1735,Z6042,Z1735,Z1735⟩,⟨Z2648,(R Z7342 u64 64),Z2648,Z2648⟩⟩,⟨⟨(R u65 Z212 65),Z3649,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1114,(R (R Z5437 u32 32) u96 96),Z1114,Z1114⟩,⟨Z1928,(R Z6398 u64 64),Z1928,Z1928⟩,⟨(R u53 Z2754 53),Z7526,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u78 (R u74 Z485 74) 78),Z3868,(R u78 (R u74 Z485 74) 78),(R u78 (R u74 Z485 74) 78)⟩,⟨(R u121 Z1280 121),(R (R (R Z5604 u32 32) u96 96) u103 103),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u74 Z2171 74),Z6622,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u57 Z2927 57),Z7751,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u79 Z734 79),(R (R (R Z4460 u32 32) u96 96) u124 124),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R Z1444 u124 124),Z5703,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R u48 (R u46 Z2350 46) 48),Z6910,(R u48 (R u46 Z2350 46) 48),(R u48 (R u46 Z2350 46) 48)⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3500,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z980 4),(R (R Z5242 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1765,Z6178,Z1765,Z1765⟩,⟨Z2675,Z7414,Z2675,Z2675⟩⟩,⟨⟨(R Z277 u66 66),Z3735,(R Z277 u66 66),(R Z277 u66 66)⟩,⟨Z1141,Z5486,Z1141,Z1141⟩,⟨(R Z1976 u110 110),Z6458,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2786 117),Z7599,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z555 4),Z4124,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u74 Z1328 74),(R (R (R Z5622 u32 32) u96 96) u124 124),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨Z2217,Z6677,Z2217,Z2217⟩,⟨(R u121 Z2945 121),(R Z7795 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4544 u103 103) u124 124),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1498,Z5762,Z1498,Z1498⟩,⟨Z2412,(R Z7008 u64 64),Z2412,Z2412⟩,Z3243⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3563,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1016 68),Z5303,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1818,Z6246,Z1818,Z1818⟩,⟨(R Z2713 u124 124),Z7448,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u4 Z347 4),Z3794,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1179,(R (R Z5519 u32 32) u96 96),Z1179,Z1179⟩,⟨(R u48 Z2047 48),Z6510,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u117 Z2836 117),Z7661,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z619,(R (R Z4263 u32 32) u96 96),Z619,Z619⟩,⟨Z1370,(R (R Z5645 u32 32) u96 96),Z1370,Z1370⟩,⟨Z2239,(R Z6763 u64 64),Z2239,Z2239⟩,⟨(R u121 Z2982 121),Z7835,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4732,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u78 Z1546 78),Z5830,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u48 (R u46 Z2467 46) 48),Z7197,(R u48 (R u46 Z2467 46) 48),(R u48 (R u46 Z2467 46) 48)⟩,(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3593,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1076,(R Z5352 u103 103),Z1076,Z1076⟩,⟨(R u68 Z1859 68),Z6342,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2737 117),Z7481,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3832,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1231,Z5586,Z1231,Z1231⟩,⟨(R u57 Z2102 57),Z6557,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2903,Z7702,Z2903,Z2903⟩⟩,⟨⟨(R u79 Z639 79),(R (R Z4369 u32 32) u96 96),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1392,Z5667,Z1392,Z1392⟩,⟨(R (R Z2291 u112 112) u124 124),(R Z6838 u64 64),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,(R u121 Z3040 121)⟩,⟨⟨Z903,(R (R Z5117 u32 32) u96 96),Z903,Z903⟩,⟨Z1597,Z5974,Z1597,Z1597⟩,⟨Z2585,(R Z7256 u64 64),Z2585,Z2585⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3446,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z956,Z5185,Z956,Z956⟩,⟨Z1743,Z6058,Z1743,Z1743⟩,⟨Z2660,(R Z7369 u64 64),Z2660,Z2660⟩⟩,⟨⟨Z228,Z3682,Z228,Z228⟩,⟨Z1119,(R (R Z5441 u32 32) u96 96),Z1119,Z1119⟩,⟨Z1940,Z6409,Z1940,Z1940⟩,⟨(R u53 Z2758 53),Z7555,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z515 u15 15),Z3876,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1309 u10 10),(R (R Z5608 u32 32) u96 96),(R Z1309 u10 10),(R Z1309 u10 10)⟩,⟨(R u74 Z2182 74),Z6642,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R u121 Z2931 121),Z7757,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u79 Z738 79),(R (R Z4465 u32 32) u96 96),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1450,(R Z5717 u103 103),Z1450,Z1450⟩,⟨(R u46 Z2356 46),Z6934,(R u46 Z2356 46),(R u46 Z2356 46)⟩,Z3199⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3506,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u4 Z987 4),(R (R Z5246 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1782,Z6193,Z1782,Z1782⟩,⟨Z2680,Z7426,Z2680,Z2680⟩⟩,⟨⟨(R Z303 u15 15),Z3760,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1157,(R Z5500 u124 124),Z1157,Z1157⟩,⟨Z1986,Z6474,Z1986,Z1986⟩,⟨(R u53 Z2807 53),Z7621,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u74 (R u68 Z574 68) 74),(R (R Z4140 u32 32) u96 96),(R u74 (R u68 Z574 68) 74),(R u74 (R u68 Z574 68) 74)⟩,⟨Z1336,(R (R Z5627 u32 32) u96 96),Z1336,Z1336⟩,⟨Z2222,(R Z6686 u64 64),Z2222,Z2222⟩,⟨(R u57 Z2949 57),(R Z7807 u64 64),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4580 u124 124),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1507,Z5777,Z1507,Z1507⟩,⟨Z2439,(R Z7026 u64 64),Z2439,Z2439⟩,Z3247⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3570,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u53 Z1032 53),Z5330,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1828 4),Z6294,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2717 u124 124),(R Z7460 u64 64),(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u68 Z361 68),Z3800,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1186,Z5530,Z1186,Z1186⟩,⟨Z2072,Z6526,Z2072,Z2072⟩,⟨(R Z2857 u103 103),Z7676,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4284,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1375,(R (R Z5649 u32 32) u96 96),Z1375,Z1375⟩,⟨(R u48 Z2243 48),Z6791,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u57 Z3002 57),(R Z7842 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z859,Z5073,Z859,Z859⟩,⟨Z1566,Z5837,Z1566,Z1566⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7220,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3325⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3611,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1087,Z5358,Z1087,Z1087⟩,⟨(R u68 Z1864 68),Z6354,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2741 117),(R Z7488 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z3839,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1235,(R (R Z5590 u32 32) u96 96),Z1235,Z1235⟩,⟨(R u121 Z2119 121),(R Z6565 u64 64),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2907,Z7715,Z2907,Z2907⟩⟩,⟨⟨(R u78 Z680 78),(R (R (R Z4428 u32 32) u96 96) u103 103),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1409,Z5681,Z1409,Z1409⟩,⟨Z2295,(R Z6847 u64 64),Z2295,Z2295⟩,(R Z3073 u64 64)⟩,⟨⟨(R Z914 u66 66),(R (R Z5122 u32 32) u96 96),(R Z914 u66 66),(R Z914 u66 66)⟩,⟨Z1659,Z5989,Z1659,Z1659⟩,⟨Z2602,Z7272,Z2602,Z2602⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3472,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z966,(R (R Z5209 u32 32) u96 96),Z966,Z966⟩,⟨Z1750,Z6074,Z1750,Z1750⟩,⟨Z2665,(R Z7387 u64 64),Z2665,Z2665⟩⟩,⟨⟨(R Z253 u14 14),Z3689,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1126,Z5452,Z1126,Z1126⟩,⟨Z1962,Z6422,Z1962,Z1962⟩,⟨(R u53 Z2762 53),Z7567,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u79 Z525 79),Z3882,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R Z1313 u10 10),(R (R Z5613 u32 32) u96 96),(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨Z2196,(R Z6652 u64 64),Z2196,Z2196⟩,⟨(R u121 Z2936 121),(R Z7767 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u79 Z742 79),Z4476,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1471,(R (R Z5729 u103 103) u124 124),Z1471,Z1471⟩,⟨(R u46 Z2365 46),Z6956,(R u46 Z2365 46),(R u46 Z2365 46)⟩,(R Z3208 u110 110)⟩⟩,⟨⟨⟨Z88,Z3531,Z88,Z88⟩,⟨(R u68 Z1002 68),Z5256,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1790,Z6214,Z1790,Z1790⟩,⟨Z2689,Z7432,Z2689,Z2689⟩⟩,⟨⟨(R Z330 u103 103),Z3776,(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1162,(R (R (R Z5510 u32 32) u96 96) u103 103),Z1162,Z1162⟩,⟨Z2001,(R Z6490 u64 64),Z2001,Z2001⟩,⟨(R u53 Z2817 53),Z7641,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u74 (R u68 Z583 68) 74),Z4192,(R u74 (R u68 Z583 68) 74),(R u74 (R u68 Z583 68) 74)⟩,⟨Z1347,(R (R Z5631 u32 32) u96 96),Z1347,Z1347⟩,⟨Z2228,(R Z6708 u64 64),Z2228,Z2228⟩,⟨(R u57 Z2953 57),Z7820,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z758,(R Z4612 u124 124),Z758,Z758⟩,⟨(R u78 Z1532 78),Z5788,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R (R Z2448 u103 103) u112 112),(R Z7035 u64 64),(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,Z3260⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3581,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1058 117),(R (R Z5343 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1836 4),Z6309,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2723 53),Z7468,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3806,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1211,(R Z5541 u103 103),Z1211,Z1211⟩,⟨(R (R Z2080 u103 103) u112 112),Z6533,(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨(R Z2881 u64 64),Z7685,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R (R Z4317 u32 32) u96 96),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1381,(R Z5655 u103 103),Z1381,Z1381⟩,⟨(R u48 Z2254 48),Z6803,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u57 Z3012 57),(R Z7852 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z885,(R (R Z5089 u32 32) u96 96),Z885,Z885⟩,⟨(R (R Z1576 u15 15) u32 32),(R Z5866 u124 124),(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7232,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3341⟩⟩,⟨⟨⟨Z175,Z3633,Z175,Z175⟩,⟨Z1094,(R Z5379 u124 124),Z1094,Z1094⟩,⟨(R u53 Z1885 53),Z6366,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2745 117),Z7509,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 (R u74 Z467 74) 78),Z3858,(R u78 (R u74 Z467 74) 78),(R u78 (R u74 Z467 74) 78)⟩,⟨(R u121 Z1265 121),(R (R (R Z5595 u32 32) u96 96) u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2126 121),Z6578,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2911,(R Z7722 u64 64),Z2911,Z2911⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4436 u32 32) u96 96),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1418,Z5686,Z1418,Z1418⟩,⟨Z2321,(R Z6862 u64 64),Z2321,Z2321⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z922,(R (R Z5126 u32 32) u96 96),Z922,Z922⟩,⟨(R u65 Z1694 65),Z6002,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2611,Z7281,Z2611,Z2611⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3491,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z970,(R (R Z5237 u32 32) u96 96),Z970,Z970⟩,⟨(R Z1761 u66 66),(R Z6098 u64 64),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2671,(R Z7397 u64 64),Z2671,Z2671⟩⟩,⟨⟨Z264,Z3721,Z264,Z264⟩,⟨Z1132,Z5468,Z1132,Z1132⟩,⟨(R Z1972 u110 110),(R Z6446 u64 64),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2782 117),Z7586,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z543,Z3886,Z543,Z543⟩,⟨(R u74 Z1317 74),(R (R Z5617 u32 32) u96 96),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2212,(R Z6669 u64 64),Z2212,Z2212⟩,⟨(R u121 Z2940 121),Z7785,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4516 u103 103),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1485,(R (R Z5750 u103 103) u124 124),Z1485,Z1485⟩,⟨(R u48 Z2404 48),Z6980,(R u48 Z2404 48),(R u48 Z2404 48)⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3540,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1010 68),Z5275,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1814 u103 103),(R Z6232 u64 64),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2698,Z7439,Z2698,Z2698⟩⟩,⟨⟨(R u4 Z340 4),Z3786,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1174,(R (R Z5515 u32 32) u96 96),Z1174,Z1174⟩,⟨(R u48 Z2032 48),Z6497,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u53 Z2821 53),Z7650,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z590 68),Z4220,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1364,(R (R Z5641 u32 32) u96 96),Z1364,Z1364⟩,⟨Z2235,Z6719,Z2235,Z2235⟩,⟨(R u121 Z2978 121),(R Z7826 u64 64),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z811,Z4676,Z811,Z811⟩,⟨(R u78 Z1536 78),Z5809,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u48 Z2459 48),Z7190,(R u48 Z2459 48),(R u48 Z2459 48)⟩,(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3586,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1065 117),(R (R Z5348 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1851 68),Z6322,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2731 53),Z7476,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3827,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1221,(R Z5556 u124 124),Z1221,Z1221⟩,⟨(R u57 Z2086 57),Z6545,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2895,Z7694,Z2895,Z2895⟩⟩,⟨⟨(R u78 Z634 78),Z4348,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1388,(R Z5661 u103 103),Z1388,Z1388⟩,⟨Z2270,Z6826,Z2270,Z2270⟩,(R u121 Z3036 121)⟩,⟨⟨Z892,(R (R Z5102 u32 32) u96 96),Z892,Z892⟩,⟨(R u79 Z1593 79),Z5954,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2560,Z7243,Z2560,Z2560⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3642,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1102,(R (R (R Z5432 u32 32) u96 96) u103 103),Z1102,Z1102⟩,⟨(R u117 Z1914 117),Z6381,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2750 117),Z7517,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u74 Z476 74),Z3862,(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R u121 Z1274 121),(R (R (R Z5599 u32 32) u96 96) u103 103),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u46 Z2141 46),Z6602,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u57 Z2920 57),(R Z7740 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 (R u74 Z695 74) 78),(R (R Z4449 u32 32) u96 96),(R u78 (R u74 Z695 74) 78),(R u78 (R u74 Z695 74) 78)⟩,⟨Z1423,Z5696,Z1423,Z1423⟩,⟨(R Z2345 u110 110),Z6881,(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z940,(R Z5135 u124 124),Z940,Z940⟩,⟨Z1706,Z6022,Z1706,Z1706⟩,⟨Z2635,(R Z7292 u64 64),Z2635,Z2635⟩,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3441,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z948,Z5155,Z948,Z948⟩,⟨Z1736,Z6046,Z1736,Z1736⟩,⟨Z2649,Z7343,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z213 65),Z3651,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1115,(R (R Z5438 u32 32) u96 96),Z1115,Z1115⟩,⟨(R u46 Z1935 46),(R Z6400 u64 64),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u53 Z2755 53),Z7528,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u74 (R Z490 u66 66) 74),Z3873,(R u74 (R Z490 u66 66) 74),(R u74 (R Z490 u66 66) 74)⟩,⟨Z1282,(R (R (R (R Z5605 u32 32) u96 96) u103 103) u124 124),Z1282,Z1282⟩,⟨Z2176,(R Z6626 u64 64),Z2176,Z2176⟩,⟨(R u57 Z2928 57),Z7752,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u79 Z735 79),(R (R Z4461 u32 32) u96 96),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z5705 u124 124),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R u48 (R u46 Z2351 46) 48),Z6914,(R u48 (R u46 Z2351 46) 48),(R u48 (R u46 Z2351 46) 48)⟩,(R u46 Z3178 46)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3501,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z982 4),(R (R Z5243 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1770,Z6182,Z1770,Z1770⟩,⟨Z2677,Z7417,Z2677,Z2677⟩⟩,⟨⟨Z281,Z3737,Z281,Z281⟩,⟨Z1146,Z5487,Z1146,Z1146⟩,⟨Z1981,Z6462,Z1981,Z1981⟩,⟨(R u117 Z2787 117),(R Z7604 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z563 4),Z4128,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u74 Z1330 74),(R (R Z5623 u32 32) u96 96),(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨Z2219,Z6678,Z2219,Z2219⟩,⟨Z2946,(R Z7796 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u79 Z751 79),(R Z4548 u103 103),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1499,Z5763,Z1499,Z1499⟩,⟨Z2413,(R Z7015 u64 64),Z2413,Z2413⟩,Z3244⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3564,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1018,(R (R Z5314 u32 32) u96 96),Z1018,Z1018⟩,⟨(R u4 Z1822 4),Z6253,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2714 u124 124),Z7450,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u4 Z351 4),Z3795,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1180,(R (R Z5520 u32 32) u96 96),Z1180,Z1180⟩,⟨(R u48 Z2050 48),Z6513,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u117 Z2843 117),(R Z7666 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4264 u32 32) u96 96),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1372,(R (R Z5646 u32 32) u96 96),Z1372,Z1372⟩,⟨Z2240,(R Z6778 u64 64),Z2240,Z2240⟩,⟨Z2999,(R Z7836 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5060 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1548 u96 96),Z5833,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u48 (R u46 Z2469 46) 48),Z7200,(R u48 (R u46 Z2469 46) 48),(R u48 (R u46 Z2469 46) 48)⟩,Z3317⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3594,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1078,Z5353,Z1078,Z1078⟩,⟨(R u68 Z1860 68),(R Z6346 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2738 117),(R Z7482 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z3833,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R Z1232 u96 96),(R (R (R Z5587 u32 32) u96 96) u103 103),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u121 Z2112 121),Z6558,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2904,(R Z7704 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R u79 Z640 79),(R (R Z4371 u32 32) u96 96),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1393,(R Z5669 u124 124),Z1393,Z1393⟩,⟨(R Z2292 u124 124),Z6842,(R Z2292 u124 124),(R Z2292 u124 124)⟩,(R u121 Z3041 121)⟩,⟨⟨Z908,(R (R Z5118 u32 32) u96 96),Z908,Z908⟩,⟨(R u79 Z1598 79),Z5978,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2598,Z7259,Z2598,Z2598⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3469,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z958,Z5186,Z958,Z958⟩,⟨Z1744,Z6061,Z1744,Z1744⟩,⟨Z2661,(R Z7376 u64 64),Z2661,Z2661⟩⟩,⟨⟨(R Z249 u14 14),Z3683,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1123,(R (R Z5442 u32 32) u96 96),Z1123,Z1123⟩,⟨(R u46 Z1942 46),Z6410,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u53 Z2759 53),(R Z7556 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z517,Z3877,Z517,Z517⟩,⟨Z1310,(R (R Z5609 u32 32) u96 96),Z1310,Z1310⟩,⟨(R Z2183 u110 110),Z6646,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u121 Z2932 121),(R Z7758 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u79 Z739 79),(R (R Z4467 u32 32) u96 96),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1455,(R Z5723 u103 103),Z1455,Z1455⟩,⟨(R u48 (R u46 Z2359 46) 48),Z6940,(R u48 (R u46 Z2359 46) 48),(R u48 (R u46 Z2359 46) 48)⟩,(R Z3205 u110 110)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3527,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z989 4),(R Z5247 u103 103),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1787,Z6202,Z1787,Z1787⟩,⟨Z2681,Z7428,Z2681,Z2681⟩⟩,⟨⟨(R Z307 u15 15),Z3762,(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1158,Z5501,Z1158,Z1158⟩,⟨Z1990,Z6482,Z1990,Z1990⟩,⟨(R u53 Z2808 53),(R Z7622 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z577 68),Z4156,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1341,(R (R Z5628 u32 32) u96 96),Z1341,Z1341⟩,⟨Z2223,(R Z6688 u64 64),Z2223,Z2223⟩,⟨(R u57 Z2950 57),(R Z7811 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u79 Z755 79),Z4584,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1509,Z5781,Z1509,Z1509⟩,⟨(R u79 Z2440 79),Z7028,(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3256⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3572,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u53 Z1038 53),(R (R Z5340 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1831 4),Z6298,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2718 u124 124),Z7461,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u68 Z365 68),Z3801,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1203 u32 32),(R Z5534 u103 103),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R Z2077 u103 103) u112 112),(R Z6529 u64 64),(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨Z2859,(R Z7677 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4296,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1377,(R (R (R Z5650 u32 32) u96 96) u124 124),Z1377,Z1377⟩,⟨Z2245,(R Z6792 u64 64),Z2245,Z2245⟩,⟨(R u57 Z3003 57),Z7846,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z864,(R (R Z5075 u32 32) u96 96),Z864,Z864⟩,⟨Z1568,(R Z5854 u124 124),Z1568,Z1568⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7221,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3327⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3613,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1088,(R Z5360 u124 124),Z1088,Z1088⟩,⟨Z1871,Z6358,Z1871,Z1871⟩,⟨(R u117 Z2742 117),(R Z7500 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3840,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1239 57),(R (R Z5592 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2121 121),(R Z6568 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2908,(R Z7717 u64 64),Z2908,Z2908⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z4432 u32 32) u96 96),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1410,Z5682,Z1410,Z1410⟩,⟨(R u46 Z2299 46),(R Z6855 u64 64),(R u46 Z2299 46),(R u46 Z2299 46)⟩,(R Z3074 u64 64)⟩,⟨⟨(R Z915 u66 66),(R (R Z5123 u32 32) u96 96),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R u1 Z1663 1),Z5990,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2607,Z7275,Z2607,Z2607⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3473,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z967,(R (R Z5222 u32 32) u96 96),Z967,Z967⟩,⟨Z1752,Z6078,Z1752,Z1752⟩,⟨Z2666,Z7389,Z2666,Z2666⟩⟩,⟨⟨(R Z254 u14 14),Z3716,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1127,(R Z5456 u103 103),Z1127,Z1127⟩,⟨Z1963,Z6426,Z1963,Z1963⟩,⟨(R u53 Z2763 53),Z7576,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z529,Z3883,Z529,Z529⟩,⟨(R Z1314 u10 10),(R (R (R Z5614 u32 32) u96 96) u124 124),(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨Z2198,Z6654,Z2198,Z2198⟩,⟨(R u121 Z2937 121),(R Z7768 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u79 Z743 79),Z4484,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1472,(R Z5730 u103 103),Z1472,Z1472⟩,⟨Z2401,(R Z6958 u64 64),Z2401,Z2401⟩,(R Z3209 u110 110)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3534,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1004 68),(R Z5263 u103 103),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1799,Z6222,Z1799,Z1799⟩,⟨Z2690,(R Z7433 u64 64),Z2690,Z2690⟩⟩,⟨⟨Z334,Z3778,Z334,Z334⟩,⟨Z1163,(R (R Z5511 u32 32) u96 96),Z1163,Z1163⟩,⟨Z2003,(R Z6491 u64 64),Z2003,Z2003⟩,⟨(R u53 Z2818 53),(R Z7642 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u74 (R u68 Z586 68) 74),Z4196,(R u74 (R u68 Z586 68) 74),(R u74 (R u68 Z586 68) 74)⟩,⟨Z1349,(R (R Z5638 u32 32) u96 96),Z1349,Z1349⟩,⟨Z2230,(R Z6710 u64 64),Z2230,Z2230⟩,⟨(R u57 Z2955 57),Z7821,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z4616,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1533,Z5795,Z1533,Z1533⟩,⟨(R u48 (R u46 Z2455 46) 48),(R Z7036 u64 64),(R u48 (R u46 Z2455 46) 48),(R u48 (R u46 Z2455 46) 48)⟩,Z3261⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3582,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1059 117),(R (R Z5344 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1837 4),Z6310,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2725 53),Z7472,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3808,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1212,Z5542,Z1212,Z1212⟩,⟨(R (R Z2081 u103 103) u112 112),Z6537,(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R Z2883 u64 64),(R Z7686 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4320 u32 32) u96 96),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1384,(R Z5657 u103 103),Z1384,Z1384⟩,⟨(R u48 Z2259 48),(R Z6805 u64 64),(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u57 Z3013 57)⟩,⟨⟨Z887,Z5090,Z887,Z887⟩,⟨Z1590,Z5868,Z1590,Z1590⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7237 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3635,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1097,Z5403,Z1097,Z1097⟩,⟨(R u117 Z1903 117),Z6370,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2747 117),Z7510,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u74 Z470 74),Z3859,(R u74 Z470 74),(R u74 Z470 74)⟩,⟨(R u121 Z1268 121),(R (R Z5596 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2128 121),Z6582,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2914 57),(R Z7726 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 (R u74 Z689 74) 78),(R (R Z4440 u32 32) u96 96),(R u78 (R u74 Z689 74) 78),(R u78 (R u74 Z689 74) 78)⟩,⟨(R Z1419 u32 32),Z5693,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2334,(R Z6868 u64 64),Z2334,Z2334⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z928,(R Z5127 u103 103),Z928,Z928⟩,⟨(R u65 Z1698 65),Z6006,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,(R Z7282 u64 64),Z2613,Z2613⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3495,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z973 4),(R (R Z5238 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1762 u66 66),(R Z6100 u64 64),(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨Z2672,Z7405,Z2672,Z2672⟩⟩,⟨⟨(R u78 Z268 78),Z3722,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1134,Z5476,Z1134,Z1134⟩,⟨Z1973,(R Z6448 u64 64),Z1973,Z1973⟩,⟨(R u117 Z2783 117),(R Z7587 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z546,Z3914,Z546,Z546⟩,⟨(R u74 Z1320 74),(R (R Z5619 u32 32) u96 96),(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨Z2213,(R Z6670 u64 64),Z2213,Z2213⟩,⟨(R u121 Z2942 121),(R Z7786 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4520 u103 103),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1495,(R (R Z5751 u103 103) u124 124),Z1495,Z1495⟩,⟨(R u48 Z2406 48),(R Z6981 u64 64),(R u48 Z2406 48),(R u48 Z2406 48)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3545,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1012 68),Z5288,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1815,Z6234,Z1815,Z1815⟩,⟨Z2699,Z7442,Z2699,Z2699⟩⟩,⟨⟨(R u4 Z341 4),Z3787,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1176,(R (R Z5516 u32 32) u96 96),Z1176,Z1176⟩,⟨Z2033,Z6498,Z2033,Z2033⟩,⟨(R u53 Z2822 53),(R Z7651 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z592 68),Z4236,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1367,(R (R Z5642 u32 32) u96 96),Z1367,Z1367⟩,⟨Z2236,Z6725,Z2236,Z2236⟩,⟨(R u121 Z2979 121),(R Z7831 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4683 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u78 Z1543 78),(R Z5814 u124 124),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u48 Z2461 48),Z7191,(R u48 Z2461 48),(R u48 Z2461 48)⟩,(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3587,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1067 117),(R (R (R Z5349 u32 32) u96 96) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1853 68),Z6326,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2732 53),Z7477,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3828,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1224,Z5564,Z1224,Z1224⟩,⟨(R u57 Z2089 57),Z6546,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2899,Z7695,Z2899,Z2899⟩⟩,⟨⟨(R u78 Z635 78),Z4352,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1389,Z5663,Z1389,Z1389⟩,⟨Z2272,(R Z6828 u64 64),Z2272,Z2272⟩,(R u121 Z3037 121)⟩,⟨⟨Z895,Z5105,Z895,Z895⟩,⟨Z1594,Z5962,Z1594,Z1594⟩,⟨Z2576,Z7246,Z2576,Z2576⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3644,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1103,(R (R Z5433 u32 32) u96 96),Z1103,Z1103⟩,⟨(R u117 Z1917 117),Z6382,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2751 117),Z7520,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 (R u74 Z478 74) 78),Z3863,(R u78 (R u74 Z478 74) 78),(R u78 (R u74 Z478 74) 78)⟩,⟨(R u121 Z1276 121),(R (R (R Z5600 u32 32) u96 96) u103 103),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u46 Z2147 46),Z6606,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u57 Z2921 57),Z7742,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z4452 u32 32) u96 96),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R Z1441 u96 96),Z5698,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R Z2346 u110 110),(R Z6882 u64 64),(R Z2346 u110 110),(R Z2346 u110 110)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z941,Z5136,Z941,Z941⟩,⟨Z1712,(R Z6026 u64 64),Z1712,Z1712⟩,⟨Z2639,Z7301,Z2639,Z2639⟩,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3443,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z952,Z5167,Z952,Z952⟩,⟨Z1737,Z6050,Z1737,Z1737⟩,⟨Z2658,(R Z7352 u64 64),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z214 65),Z3675,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1116,(R (R Z5439 u32 32) u96 96),Z1116,Z1116⟩,⟨Z1937,Z6402,Z1937,Z1937⟩,⟨(R u53 Z2756 53),(R Z7530 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z493,Z3874,Z493,Z493⟩,⟨Z1288,(R (R (R Z5606 u32 32) u96 96) u103 103),Z1288,Z1288⟩,⟨(R u74 Z2177 74),Z6630,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R u57 Z2929 57),(R Z7753 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u79 Z736 79),(R (R Z4463 u32 32) u96 96),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5707,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u46 Z2353 46),(R Z6916 u64 64),(R u46 Z2353 46),(R u46 Z2353 46)⟩,(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3503,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z984 4),(R (R (R Z5244 u32 32) u96 96) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1771,Z6186,Z1771,Z1771⟩,⟨Z2678,Z7421,Z2678,Z2678⟩⟩,⟨⟨Z291,Z3741,Z291,Z291⟩,⟨Z1151,Z5494,Z1151,Z1151⟩,⟨Z1982,Z6466,Z1982,Z1982⟩,⟨(R u117 Z2788 117),(R Z7617 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4137 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u74 Z1331 74),(R (R Z5624 u32 32) u96 96),(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨Z2220,Z6682,Z2220,Z2220⟩,⟨(R u57 Z2947 57),Z7801,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4552 u103 103),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1500,(R Z5765 u124 124),Z1500,Z1500⟩,⟨Z2415,(R Z7021 u64 64),Z2415,Z2415⟩,Z3245⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3566,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1023,Z5319,Z1023,Z1023⟩,⟨(R u4 Z1825 4),Z6262,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2715,(R Z7452 u64 64),Z2715,Z2715⟩⟩,⟨⟨(R u4 Z352 4),Z3797,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1181,(R Z5521 u103 103),Z1181,Z1181⟩,⟨Z2053,Z6514,Z2053,Z2053⟩,⟨(R u117 Z2845 117),(R Z7672 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4268,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1373,(R (R (R Z5647 u32 32) u96 96) u124 124),Z1373,Z1373⟩,⟨Z2241,Z6781,Z2241,Z2241⟩,⟨(R u57 Z3000 57),Z7840,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z851 65),Z5061,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1553,(R Z5835 u124 124),Z1553,Z1553⟩,⟨(R u48 Z2472 48),(R Z7201 u64 64),(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3319⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3596,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1079,Z5355,Z1079,Z1079⟩,⟨(R u68 Z1862 68),(R Z6348 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2739 117),Z7486,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z3835,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R Z1233 u96 96),(R (R Z5588 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u121 Z2115 121),Z6561,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2905,Z7706,Z2905,Z2905⟩⟩,⟨⟨(R u79 Z641 79),(R (R Z4372 u32 32) u96 96),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1394,Z5670,Z1394,Z1394⟩,⟨(R (R Z2293 u112 112) u124 124),Z6845,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,(R Z3050 u124 124)⟩,⟨⟨(R Z911 u66 66),(R (R Z5119 u32 32) u96 96),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨(R u79 Z1599 79),Z5982,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2599,(R Z7264 u64 64),Z2599,Z2599⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3470,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z961,(R Z5190 u124 124),Z961,Z961⟩,⟨Z1746,Z6062,Z1746,Z1746⟩,⟨Z2662,(R Z7382 u64 64),Z2662,Z2662⟩⟩,⟨⟨(R Z250 u14 14),Z3684,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1124,Z5449,Z1124,Z1124⟩,⟨Z1947,Z6414,Z1947,Z1947⟩,⟨(R u53 Z2760 53),(R Z7560 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z518 u15 15),Z3880,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R Z1311 u10 10),(R (R Z5611 u32 32) u96 96),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2189,(R Z6649 u64 64),Z2189,Z2189⟩,⟨(R u121 Z2933 121),Z7760,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u79 Z740 79),(R (R Z4468 u32 32) u96 96),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1469,(R Z5724 u103 103),Z1469,Z1469⟩,⟨(R u48 (R u46 Z2360 46) 48),Z6944,(R u48 (R u46 Z2360 46) 48),(R u48 (R u46 Z2360 46) 48)⟩,Z3206⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3528,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z990 4),Z5250,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1788,Z6206,Z1788,Z1788⟩,⟨Z2683,Z7429,Z2683,Z2683⟩⟩,⟨⟨(R u79 Z315 79),Z3763,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1160,Z5508,Z1160,Z1160⟩,⟨Z1995,Z6486,Z1995,Z1995⟩,⟨(R u53 Z2809 53),(R Z7631 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z580 68),Z4172,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1344,(R (R (R Z5629 u32 32) u96 96) u124 124),Z1344,Z1344⟩,⟨Z2224,Z6702,Z2224,Z2224⟩,⟨(R u57 Z2951 57),(R Z7816 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u79 Z756 79),Z4592,(R u79 Z756 79),(R u79 Z756 79)⟩,⟨Z1518,(R Z5786 u124 124),Z1518,Z1518⟩,⟨(R u79 Z2443 79),(R Z7030 u64 64),(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3258⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3575,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1053 117),(R (R (R Z5341 u32 32) u96 96) u103 103),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1833 4),Z6302,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2721 53),Z7462,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3803,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1207 u32 32),(R Z5538 u103 103),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R Z2078 u103 103) u112 112),(R Z6530 u64 64),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨Z2878,Z7679,Z2878,Z2878⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R Z4303 u124 124),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1378,(R (R (R Z5651 u32 32) u96 96) u124 124),Z1378,Z1378⟩,⟨(R u48 Z2248 48),Z6798,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u57 Z3010 57),(R Z7847 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z869,Z5076,Z869,Z869⟩,⟨Z1571,Z5855,Z1571,Z1571⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7226 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3331⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3620,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1090,Z5361,Z1090,Z1090⟩,⟨(R u53 Z1874 53),Z6361,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2743 117),Z7501,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3841,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1242 57),(R (R Z5593 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2123 121),Z6570,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2909,Z7720,Z2909,Z2909⟩⟩,⟨⟨(R u78 (R u74 Z683 74) 78),(R (R Z4433 u32 32) u96 96),(R u78 (R u74 Z683 74) 78),(R u78 (R u74 Z683 74) 78)⟩,⟨(R Z1415 u32 32),(R Z5684 u124 124),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u46 Z2302 46),Z6857,(R u46 Z2302 46),(R u46 Z2302 46)⟩,(R Z3075 u64 64)⟩,⟨⟨(R Z916 u66 66),(R (R (R Z5124 u32 32) u96 96) u124 124),(R Z916 u66 66),(R Z916 u66 66)⟩,⟨(R u65 Z1689 65),Z5994,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2608,(R Z7277 u64 64),Z2608,Z2608⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3488,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z968,(R (R Z5235 u32 32) u96 96),Z968,Z968⟩,⟨Z1755,Z6082,Z1755,Z1755⟩,⟨Z2667,(R Z7391 u64 64),Z2667,Z2667⟩⟩,⟨⟨(R u78 Z262 78),Z3718,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1128,(R Z5462 u103 103),Z1128,Z1128⟩,⟨Z1966,Z6430,Z1966,Z1966⟩,⟨(R u117 Z2780 117),(R Z7577 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u79 Z531 79),Z3884,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1315,(R (R Z5615 u32 32) u96 96),Z1315,Z1315⟩,⟨Z2207,Z6662,Z2207,Z2207⟩,⟨(R u121 Z2938 121),(R Z7775 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u79 Z744 79),Z4496,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1473,(R Z5731 u103 103),Z1473,Z1473⟩,⟨(R u48 Z2402 48),(R Z6970 u64 64),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3211⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3538,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1006 68),(R Z5266 u103 103),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1805,Z6226,Z1805,Z1805⟩,⟨Z2693,Z7435,Z2693,Z2693⟩⟩,⟨⟨(R u4 Z335 4),Z3780,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1164,(R (R Z5512 u32 32) u96 96),Z1164,Z1164⟩,⟨Z2030,(R Z6492 u64 64),Z2030,Z2030⟩,⟨(R u53 Z2819 53),Z7646,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u74 (R u68 Z587 68) 74),(R (R Z4204 u32 32) u96 96),(R u74 (R u68 Z587 68) 74),(R u74 (R u68 Z587 68) 74)⟩,⟨Z1358,(R (R Z5639 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2233,(R Z6712 u64 64),Z2233,Z2233⟩,⟨(R u57 Z2956 57),(R Z7822 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z4632,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R u78 Z1534 78),Z5802,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u48 (R u46 Z2456 46) 48),(R Z7187 u64 64),(R u48 (R u46 Z2456 46) 48),(R u48 (R u46 Z2456 46) 48)⟩,Z3263⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3583,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1062 117),(R (R Z5346 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1838 4),Z6314,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2726 53),(R Z7473 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3823,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1215,Z5545,Z1215,Z1215⟩,⟨(R Z2082 u112 112),Z6538,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨Z2890,(R Z7687 u64 64),Z2890,Z2890⟩⟩,⟨⟨(R u78 Z632 78),Z4336,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1386,(R Z5658 u103 103),Z1386,Z1386⟩,⟨(R u48 Z2261 48),Z6821,(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u57 Z3014 57)⟩,⟨⟨Z888,Z5094,Z888,Z888⟩,⟨(R u79 Z1591 79),(R Z5872 u124 124),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7238,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3639,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1098,(R (R Z5418 u32 32) u96 96),Z1098,Z1098⟩,⟨(R u117 Z1905 117),Z6374,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2748 117),(R Z7511 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 (R u74 Z472 74) 78),Z3860,(R u78 (R u74 Z472 74) 78),(R u78 (R u74 Z472 74) 78)⟩,⟨(R u121 Z1270 121),(R (R Z5597 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2131,Z6590,Z2131,Z2131⟩,⟨(R u57 Z2916 57),(R Z7731 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 (R u74 Z690 74) 78),(R (R Z4447 u32 32) u96 96),(R u78 (R u74 Z690 74) 78),(R u78 (R u74 Z690 74) 78)⟩,⟨(R Z1420 u32 32),Z5694,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2342 u110 110),(R Z6873 u64 64),(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z935,Z5130,Z935,Z935⟩,⟨(R u65 Z1700 65),Z6010,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2623,(R Z7286 u64 64),Z2623,Z2623⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3496,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z976 4),(R (R Z5239 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1763 u66 66),Z6170,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨Z2673,Z7409,Z2673,Z2673⟩⟩,⟨⟨(R u78 Z269 78),Z3727,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1135,(R Z5478 u124 124),Z1135,Z1135⟩,⟨(R Z1974 u110 110),Z6453,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2784 117),Z7595,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3950,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u74 Z1322 74),(R (R Z5620 u32 32) u96 96),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2214,(R Z6671 u64 64),Z2214,Z2214⟩,⟨(R u121 Z2943 121),Z7788,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4524 u103 103),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1496,Z5753,Z1496,Z1496⟩,⟨(R u48 Z2407 48),(R Z6991 u64 64),(R u48 Z2407 48),(R u48 Z2407 48)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3548,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1013 68),Z5290,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1816 u103 103),Z6238,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2704,(R Z7443 u64 64),Z2704,Z2704⟩⟩,⟨⟨(R u4 Z345 4),Z3789,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1177,(R (R Z5517 u32 32) u96 96),Z1177,Z1177⟩,⟨(R u48 Z2038 48),Z6502,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u117 Z2833 117),Z7658,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z599,Z4240,Z599,Z599⟩,⟨Z1368,(R (R Z5643 u32 32) u96 96),Z1368,Z1368⟩,⟨Z2237,(R Z6730 u64 64),Z2237,Z2237⟩,⟨(R u121 Z2980 121),(R Z7832 u64 64),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4688,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1544,Z5823,Z1544,Z1544⟩,⟨(R u48 Z2463 48),Z7193,(R u48 Z2463 48),(R u48 Z2463 48)⟩,(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3589,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1069 117),(R (R Z5350 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1854 68),Z6330,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2735 53),(R Z7478 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z384,Z3829,Z384,Z384⟩,⟨(R Z1229 u96 96),Z5565,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u57 Z2095 57),Z6549,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2901,(R Z7696 u64 64),Z2901,Z2901⟩⟩,⟨⟨(R u79 Z637 79),Z4364,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1390,Z5664,Z1390,Z1390⟩,⟨(R (R Z2289 u112 112) u124 124),Z6829,(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,(R u121 Z3038 121)⟩,⟨⟨Z897,(R (R Z5115 u32 32) u96 96),Z897,Z897⟩,⟨(R u79 Z1595 79),Z5966,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2581,(R Z7247 u64 64),Z2581,Z2581⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3645,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1104,(R (R Z5434 u32 32) u96 96),Z1104,Z1104⟩,⟨(R Z1919 u103 103),Z6390,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u117 Z2752 117),(R Z7521 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 (R u74 Z479 74) 78),Z3864,(R u78 (R u74 Z479 74) 78),(R u78 (R u74 Z479 74) 78)⟩,⟨(R u121 Z1277 121),(R (R (R Z5602 u32 32) u96 96) u103 103),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2164,Z6610,Z2164,Z2164⟩,⟨(R u57 Z2922 57),Z7746,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u79 Z732 79),(R (R Z4456 u32 32) u96 96),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z5699 u124 124),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2347,(R Z6883 u64 64),Z2347,Z2347⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z942,Z5137,Z942,Z942⟩,⟨Z1729,(R Z6028 u64 64),Z1729,Z1729⟩,⟨Z2645,(R Z7306 u64 64),Z2645,Z2645⟩,Z3427⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34379 ok34379)
