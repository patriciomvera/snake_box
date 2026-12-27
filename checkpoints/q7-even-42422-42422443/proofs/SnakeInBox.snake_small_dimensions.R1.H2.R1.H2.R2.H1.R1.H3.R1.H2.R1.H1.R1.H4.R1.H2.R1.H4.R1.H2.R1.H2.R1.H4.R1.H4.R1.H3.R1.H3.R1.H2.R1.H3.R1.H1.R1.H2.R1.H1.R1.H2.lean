import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s30893 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178785) (lf 990888685379911706) (lf 90117)) (node (lf 810742502000967812) (lf 13690847308) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1432179320012849198) (lf 1035940071326990412) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 53332689952801) (lf 1022421579755667488) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1006739467) (lf 3211601) (lf 8191237164420267802660) (lf 1006739467)) (node (lf 97318390243469) (lf 9150395803058917769260) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436416069) (lf 1144031961552699476) (lf 5436416069) (lf 5436416069)) (node (lf 1007727) (lf 1130525564609478712) (lf 1007727) (lf 1007727))) (node (node (lf 1812111379) (lf 3506559) (lf 8191327260602071187536) (lf 1812111379)) (node (lf 3557187603) (lf 1116988373153382446) (lf 3557187603) (lf 3557187603)) (node (lf 101553901350691461298454544) (lf 1135039062928654438) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 974931) (lf 6493974566855176880140) (lf 974931) (lf 974931))) (node (node (lf 14698111123) (lf 1117010364392734806) (lf 14698111123) (lf 14698111123)) (node (lf 66524279136309) (lf 918834386253217846) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332287332377) (lf 1130512368053829652) (lf 53332287332377) (lf 53332287332377)) (node (lf 2089211) (lf 990879888884105236) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1335435) (lf 3326247) (lf 8191102054232423186464) (lf 1335435)) (node (lf 8486285992611741450374) (lf 16643981390) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12685025441) (lf 1135026966555738188) (lf 12685025441) (lf 12685025441)) (node (lf 15101305049) (lf 1022418281489170468) (lf 15101305049) (lf 15101305049))) (node (node (lf 42334217707533) (lf 3342681) (lf 7969840213335401267248) (lf 42334217707533)) (node (lf 34637904994343) (lf 1135024765384966188) (lf 34637904994343) (lf 34637904994343)) (node (lf 6107553867) (lf 138555109081172) (lf 6107553867) (lf 6107553867)) (node (lf 1859787) (lf 999902478013808700) (lf 1859787) (lf 1859787))) (node (node (lf 46732801155093) (lf 16643981319) (lf 46732801155093) (lf 46732801155093)) (node (lf 33538930286613) (lf 9150422829054728552500) (lf 33538930286613) (lf 33538930286613)) (node (lf 5704933395) (lf 1022418279878557708) (lf 5704933395) (lf 5704933395)) (node (lf 2056371) (lf 7674692288364302270476) (lf 2056371) (lf 2056371))) (node (node (lf 14832607387) (lf 1080990363466727526) (lf 14832607387) (lf 14832607387)) (node (lf 136901614280873) (lf 9150566945342316298294) (lf 136901614280873) (lf 136901614280873)) (node (lf 12765696389844703002698) (lf 1022418280549646358) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2089201) (lf 990895282047123476) (lf 2089201) (lf 2089201)))) (node (node (node (lf 188423) (lf 3277113) (lf 990895282852429856) (lf 188423)) (node (lf 11879653543) (lf 16913186902) (lf 11879653543) (lf 11879653543)) (node (lf 55531042021443) (lf 9372062994310682837068) (lf 55531042021443) (lf 55531042021443)) (node (lf 1859779) (lf 1022425978204897318) (lf 1859779) (lf 1859779))) (node (node (lf 9961593089371192508422) (lf 3457383) (lf 990896383974686776) (lf 9961593089371192508422)) (node (lf 8781505959783715651750) (lf 8855247898978539700270) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121510062301387) (lf 9150621006130030886998) (lf 121510062301387) (lf 121510062301387)) (node (lf 15906480301) (lf 1022439174357893188) (lf 15906480301) (lf 15906480301))) (node (node (lf 7896026202252887867526) (lf 98965106835508) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9002857885867424759956) (lf 1116991671688134708) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106587159) (lf 1022407284896333838) (lf 48934106587159) (lf 48934106587159)) (node (lf 2023543) (lf 8191075022739054264334) (lf 2023543) (lf 2023543))) (node (node (lf 990895282853150860) (lf 11677761582) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 9224227824150619963546) (lf 9150503897146556252218) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956382669815962) (lf 1130491477735243802) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178761) (lf 6789140491931134230550) (lf 3178761) (lf 3178761)))) (node (node (node (lf 79791760605869320014184452) (lf 3178821) (lf 990910676015448096) (lf 79791760605869320014184452)) (node (lf 12550791339) (lf 2064484) (lf 12550791339) (lf 12550791339)) (node (lf 98531217821732469624815622) (lf 123152013983822) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8121098343) (lf 124809335144496) (lf 8121098343) (lf 8121098343))) (node (node (lf 3288604689) (lf 3424627) (lf 8191246185913173721150) (lf 3288604689)) (node (lf 11879702701) (lf 95664223141934) (lf 11879702701) (lf 11879702701)) (node (lf 52232238784527) (lf 9372063002007264231514) (lf 52232238784527) (lf 52232238784527)) (node (lf 16040911023) (lf 1022439175700070488) (lf 16040911023) (lf 16040911023))) (node (node (lf 12416393367) (lf 138552156414028) (lf 12416393367) (lf 12416393367)) (node (lf 105015777091751) (lf 1116991671688265780) (lf 105015777091751) (lf 105015777091751)) (node (lf 122609976631495) (lf 1022401787740766228) (lf 122609976631495) (lf 122609976631495)) (node (lf 16577781943) (lf 7305793436785970806798) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013838499) (lf 12214452278) (lf 12013838499) (lf 12013838499)) (node (lf 139100906021037) (lf 9150566947541339553850) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825498701903) (lf 1130522264061280282) (lf 69825498701903) (lf 69825498701903)) (node (lf 3178773) (lf 7674692293861860409366) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 155659) (lf 3326241) (lf 7674692296060883664922) (lf 155659)) (node (lf 56628540203047) (lf 123158993305676) (lf 56628540203047) (lf 56628540203047)) (node (lf 17114325175) (lf 963882476215369804) (lf 17114325175) (lf 17114325175)) (node (lf 1585320401457250336) (lf 1022425977802244128) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 2885804043) (lf 3391829) (lf 990888686185218086) (lf 2885804043)) (node (lf 130304007577741) (lf 1135019267826745388) (lf 130304007577741) (lf 130304007577741)) (node (lf 663625) (lf 138553095569492) (lf 663625) (lf 663625)) (node (lf 811051) (lf 1022424880169648188) (lf 811051) (lf 811051))) (node (node (lf 10134659219) (lf 1106004) (lf 10134659219) (lf 10134659219)) (node (lf 12550840499) (lf 9150620984139798331438) (lf 12550840499) (lf 12550840499)) (node (lf 132506252353737) (lf 1144052859924365424) (lf 132506252353737) (lf 132506252353737)) (node (lf 111830139851395718072385586) (lf 7969714092754625363980) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 120409073868947) (lf 123152013983751) (lf 120409073868947) (lf 120409073868947)) (node (lf 11511308765289750265880) (lf 1116992771199713334) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 103972048137830297449857048) (lf 1130522263658627092) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 9335178535360133824700) (lf 7674584206371291693076) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1597603) (lf 3457327) (lf 7674638256163890004000) (lf 1597603)) (node (lf 1384489) (lf 14630469716) (lf 1384489) (lf 1384489)) (node (lf 1515697) (lf 1035940071327170636) (lf 1515697) (lf 1515697)) (node (lf 15101304993) (lf 1022425978070679588) (lf 15101304993) (lf 15101304993))) (node (node (lf 9887797121270128132100) (lf 3473755) (lf 8191210149419573297200) (lf 9887797121270128132100)) (node (lf 91277957943850287122169894) (lf 1135030262943186988) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14698520779) (lf 981902373222563926) (lf 14698520779) (lf 14698520779)) (node (lf 1663147) (lf 1022431477373730878) (lf 1663147) (lf 1663147))) (node (node (lf 10182981059645284720644) (lf 2064519) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 93091568025198314593337380) (lf 8855355988668131672116) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134419) (lf 1022421578413490188) (lf 14430134419) (lf 14430134419)) (node (lf 9224480056518695862450) (lf 8191237151226128269324) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12684894349) (lf 100067101294636) (lf 12684894349) (lf 12684894349)) (node (lf 1531963) (lf 1035927976699265078) (lf 1531963) (lf 1531963)) (node (lf 122610379350227) (lf 1022421579084578838) (lf 122610379350227) (lf 122610379350227)) (node (lf 2072801) (lf 999920073488187412) (lf 2072801) (lf 2072801)))) (node (node (node (lf 1237127) (lf 3440955) (lf 7674701306558673305632) (lf 1237127)) (node (lf 12416589993) (lf 131956025983066) (lf 12416589993) (lf 12416589993)) (node (lf 97926090784102505085681668) (lf 136347495596110) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678076771388835266596) (lf 124809335062566) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 783705509597364358) (lf 3342697) (lf 990910677626060856) (lf 783705509597364358)) (node (lf 8781505959233624260750) (lf 819750796404375598) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724033677) (lf 9372062999808240975958) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523751535) (lf 1022435875957178438) (lf 8523751535) (lf 8523751535))) (node (node (lf 1677910037) (lf 138550545121285) (lf 1677910037) (lf 1677910037)) (node (lf 1499191) (lf 8265123228703135580212) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 1022418280012775438) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147447) (lf 990883187016384526) (lf 8121147447) (lf 8121147447))) (node (node (lf 158336117121048) (lf 139649654702126) (lf 158336117121048) (lf 158336117121048)) (node (lf 33539064504365) (lf 1144016568389845050) (lf 33539064504365) (lf 33539064504365)) (node (lf 14832853197) (lf 1022418280818081818) (lf 14832853197) (lf 14832853197)) (node (lf 3293449) (lf 990883187553255446) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1646727) (lf 3342661) (lf 6789194542823244169252) (lf 1646727)) (node (lf 6862972516324592599178) (lf 16913317990) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 127007083520195) (lf 131948912345166) (lf 127007083520195) (lf 127007083520195)) (node (lf 7584129065) (lf 1022421581366280248) (lf 7584129065) (lf 7584129065))) (node (node (lf 10805715087) (lf 3408249) (lf 990910678028714046) (lf 10805715087)) (node (lf 11879702673) (lf 1144009971320078382) (lf 11879702673) (lf 11879702673)) (node (lf 1712209) (lf 8855473106447699329120) (lf 1712209) (lf 1712209)) (node (lf 7583965233) (lf 5903597691702104670220) (lf 7583965233) (lf 7583965233))) (node (node (lf 14563877013) (lf 139646433083397) (lf 14563877013) (lf 14563877013)) (node (lf 105015642841239) (lf 9150620987438333214772) (lf 105015642841239) (lf 105015642841239)) (node (lf 135804653068439) (lf 1022407285298987028) (lf 135804653068439) (lf 135804653068439)) (node (lf 8120901689) (lf 999920073085534222) (lf 8120901689) (lf 8120901689))) (node (node (lf 8338730055520019054755) (lf 136351656640566) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1548461) (lf 1080966172667314234) (lf 1548461) (lf 1548461)) (node (lf 69825364418639) (lf 1130525562596212762) (lf 69825364418639) (lf 69825364418639)) (node (lf 3293461) (lf 8191237156723686408214) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 548883) (lf 3227941) (lf 999920073890840602) (lf 548883)) (node (lf 88859811120685952419553286) (lf 16913104972) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1564861) (lf 1117004865827668044) (lf 1564861) (lf 1564861)) (node (lf 123710025212065) (lf 1022435873407041568) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 13624254603) (lf 3359063) (lf 990895283255083046) (lf 13624254603)) (node (lf 8707709976289488486564) (lf 1144008871808450604) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14564270279) (lf 16912253012) (lf 14564270279) (lf 14564270279)) (node (lf 1941731) (lf 936852083230507068) (lf 1941731) (lf 1941731))) (node (node (lf 10403111059) (lf 1089636) (lf 10403111059) (lf 10403111059)) (node (lf 12282388643) (lf 9372062977818008420398) (lf 12282388643) (lf 12282388643)) (node (lf 1080978823225868432) (lf 1022398488668962828) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2007251) (lf 7674584201973245181964) (lf 2007251) (lf 2007251))) (node (node (lf 10805797005) (lf 1144037459715145824) (lf 10805797005) (lf 10805797005)) (node (lf 136901614297269) (lf 1144014369366638646) (lf 136901614297269) (lf 136901614297269)) (node (lf 1117015867454570696) (lf 1130525562193559572) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 14093884496544902398014) (lf 990888684977258516) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 303109) (lf 3260721) (lf 7010591498306157215776) (lf 303109)) (node (lf 335911) (lf 16643981396) (lf 335911) (lf 335911)) (node (lf 1597507) (lf 1144026463994675276) (lf 1597507) (lf 1597507)) (node (lf 15101206689) (lf 1022439172210409508) (lf 15101206689) (lf 15101206689))) (node (node (lf 112711552835723) (lf 3408225) (lf 8191291214212866113584) (lf 112711552835723)) (node (lf 105015240155303) (lf 8855473077860397006892) (lf 105015240155303) (lf 105015240155303)) (node (lf 1679437) (lf 1008923970986836054) (lf 1679437) (lf 1679437)) (node (lf 7584194605) (lf 138003474792510) (lf 7584194605) (lf 7584194605))) (node (node (lf 1237015) (lf 94564711235591) (lf 1237015) (lf 1237015)) (node (lf 101716973740181) (lf 1035926877187457076) (lf 101716973740181) (lf 101716973740181)) (node (lf 48933972369429) (lf 1130517865075179532) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121131061) (lf 999920072951316492) (lf 8121131061) (lf 8121131061))) (node (node (lf 14832279693) (lf 16912842796) (lf 14832279693) (lf 14832279693)) (node (lf 94905178124558541550665754) (lf 9150620988537844842550) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 121510733373595) (lf 1130517865746268182) (lf 121510733373595) (lf 121510733373595)) (node (lf 1144052860462170336) (lf 6493974572352735019030) (lf 1144052860462170336) (lf 1144052860462170336)))) (node (node (node (lf 204807) (lf 3178813) (lf 7305793446681575456800) (lf 204807)) (node (lf 3959808043) (lf 15033204832) (lf 3959808043) (lf 3959808043)) (node (lf 109964384813188) (lf 1117010363385823310) (lf 109964384813188) (lf 109964384813188)) (node (lf 131407143297191) (lf 1022420481317765168) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1187857) (lf 3285391) (lf 8191237177614407335996) (lf 1187857)) (node (lf 62125695688745) (lf 8043618181331607306286) (lf 62125695688745) (lf 62125695688745)) (node (lf 8707854109071898132676) (lf 9371954915616207143002) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449927727) (lf 1022435876628267088) (lf 7449927727) (lf 7449927727))) (node (node (lf 2214797333) (lf 1080966172666970117) (lf 2214797333) (lf 2214797333)) (node (lf 65425170178103) (lf 1135026964945125428) (lf 65425170178103) (lf 65425170178103)) (node (lf 122610110882003) (lf 1022424877082640398) (lf 122610110882003) (lf 122610110882003)) (node (lf 7986798679) (lf 8191147080333092323342) (lf 7986798679) (lf 7986798679))) (node (node (lf 1319065) (lf 119858847760436) (lf 1319065) (lf 1319065)) (node (lf 173726931255340) (lf 1116994970223018042) (lf 173726931255340) (lf 173726931255340)) (node (lf 16980353229) (lf 1130506870898262042) (lf 16980353229) (lf 16980353229)) (node (lf 3244301) (lf 990888685111476246) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1253521) (lf 3260743) (lf 7674674287159932289060) (lf 1253521)) (node (lf 26941055082509) (lf 16913465464) (lf 26941055082509) (lf 26941055082509)) (node (lf 1035937878814244998) (lf 138553900974158) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13282160192310947151912) (lf 1130512370469748792) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 11879456909) (lf 3187075) (lf 7969930296323065118788) (lf 11879456909)) (node (lf 16174686381) (lf 138550142730286) (lf 16174686381) (lf 16174686381)) (node (lf 62128917192783) (lf 1117019159478976612) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175177937) (lf 5903624713299868942348) (lf 16175177937) (lf 16175177937))) (node (node (lf 1269787) (lf 123154362794068) (lf 1269787) (lf 1269787)) (node (lf 7010591510958326464662) (lf 9372062981116543303732) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076770979996205891734) (lf 1022418280415428628) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712114393) (lf 8191048004439824875540) (lf 16712114393) (lf 16712114393))) (node (node (lf 88255274378863047984037892) (lf 12482887738) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139100905971885) (lf 1135039059975864378) (lf 139100905971885) (lf 139100905971885)) (node (lf 123160269373654) (lf 1130494776672829472) (lf 123160269373654) (lf 123160269373654)) (node (lf 3227927) (lf 990906277297782806) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1204359) (lf 3211559) (lf 8191093047033168429088) (lf 1204359)) (node (lf 127005338427555) (lf 15033172046) (lf 127005338427555) (lf 127005338427555)) (node (lf 1564849) (lf 1135024767532449868) (lf 1564849) (lf 1564849)) (node (lf 15101321425) (lf 1022439171941974048) (lf 15101321425) (lf 15101321425))) (node (node (lf 11476885643) (lf 3211609) (lf 7674674293757002055728) (lf 11476885643)) (node (lf 8707709976289488437388) (lf 1116987273641623596) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1663051) (lf 138553900974164) (lf 1663051) (lf 1663051)) (node (lf 1958115) (lf 1022435875286089788) (lf 1958115) (lf 1958115))) (node (node (lf 14161240211) (lf 16107217008) (lf 14161240211) (lf 14161240211)) (node (lf 6863008549520194945170) (lf 9150404814656219037748) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1728595) (lf 1130491476795719692) (lf 1728595) (lf 1728595)) (node (lf 2023635) (lf 8191147079233580695564) (lf 2023635) (lf 2023635))) (node (node (lf 12684845205) (lf 131950455947364) (lf 12684845205) (lf 12684845205)) (node (lf 136901614297257) (lf 9150548930943806783542) (lf 136901614297257) (lf 136901614297257)) (node (lf 9150593986187843141784) (lf 1022407285433204758) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 9408965512754617893054) (lf 7969822183543728963604) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1351813) (lf 3473717) (lf 8191183119025716002848) (lf 1351813)) (node (lf 3825606697) (lf 123159664394326) (lf 3825606697) (lf 3825606697)) (node (lf 13624729795) (lf 9371981929517390020684) (lf 13624729795) (lf 13624729795)) (node (lf 843875) (lf 846767996055027750) (lf 843875) (lf 843875))) (node (node (lf 7527046280383705464964) (lf 3424613) (lf 7674692312553558081592) (lf 7527046280383705464964)) (node (lf 105015105904783) (lf 9372062976718496792620) (lf 105015105904783) (lf 105015105904783)) (node (lf 12248998395249496195084) (lf 1117010363385938006) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16175177933) (lf 1022431477776384068) (lf 16175177933) (lf 16175177933))) (node (node (lf 10256777044238889312262) (lf 1116987273641295879) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 101716973625493) (lf 1144013269854961716) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308436063486623764) (lf 1130525561656688652) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16980582645) (lf 8191029986742780477454) (lf 16980582645) (lf 16980582645))) (node (node (lf 990879889287708812) (lf 102266258800686) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 103916399648923) (lf 9372026953419035902006) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956933029675210) (lf 138003474464790) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293443) (lf 7674566193072293806102) (lf 3293443) (lf 3293443)))) (node (node (node (lf 335889) (lf 3309885) (lf 7674737335355692335136) (lf 335889)) (node (lf 11611234467) (lf 139653010145376) (lf 11611234467) (lf 11611234467)) (node (lf 47834058006599) (lf 1080983764853276750) (lf 47834058006599) (lf 47834058006599)) (node (lf 1108012517094375590) (lf 1130512369932877872) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 5435957263) (lf 3457393) (lf 990910677894496316) (lf 5435957263)) (node (lf 11215841098488869093392) (lf 9150422825756193669166) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8707854107422429315212) (lf 9150621008329054142554) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194343) (lf 1022439175163199568) (lf 16175194343) (lf 16175194343))) (node (node (lf 5972959257) (lf 1008918475777507404) (lf 5972959257) (lf 5972959257)) (node (lf 93696104730989123407855654) (lf 1135030263480057908) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804653084887) (lf 1022435872199081998) (lf 135804653084887) (lf 135804653084887)) (node (lf 16712130743) (lf 8191201123528620867598) (lf 16712130743) (lf 16712130743))) (node (node (lf 2885984291) (lf 16912908340) (lf 2885984291) (lf 2885984291)) (node (lf 16980091067) (lf 9150548933142830039098) (lf 16980091067) (lf 16980091067)) (node (lf 53332690034767) (lf 1130512368456482842) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162383) (lf 7969822184643240591382) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1646745) (lf 3457357) (lf 7674692301558441803812) (lf 1646745)) (node (lf 90673421238057828838834188) (lf 7527082324569524437036) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 4899528773) (lf 139654889193550) (lf 4899528773) (lf 4899528773)) (node (lf 893027) (lf 1130522266074546232) (lf 893027) (lf 893027))) (node (node (lf 14027202705) (lf 3383707) (lf 999920076709412932) (lf 14027202705)) (node (lf 1466419) (lf 8855419035764380090414) (lf 1466419) (lf 1466419)) (node (lf 62128917192777) (lf 138554572144740) (lf 62128917192777) (lf 62128917192777)) (node (lf 1085498367919390896) (lf 7674521151578461880332) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1270064574753816586) (lf 136348502523988) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 9076653869361651826838) (lf 8264979114614571089974) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348821) (lf 1022421578950361108) (lf 53332287348821) (lf 53332287348821)) (node (lf 1040507) (lf 7231844334202947633172) (lf 1040507) (lf 1040507))) (node (node (lf 99517413531813) (lf 131953878499386) (lf 99517413531813) (lf 99517413531813)) (node (lf 34638576148527) (lf 1144052856300486714) (lf 34638576148527) (lf 34638576148527)) (node (lf 139652943790294) (lf 1130504672277626912) (lf 139652943790294) (lf 139652943790294)) (node (lf 3162395) (lf 7674566195271317061658) (lf 3162395) (lf 3162395)))))) (node (node (node (node (node (lf 90119) (lf 3211553) (lf 8191147086930162090010) (lf 90119)) (node (lf 810742502202318980) (lf 13690896460) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 12819325111) (lf 1117004865827618892) (lf 12819325111) (lf 12819325111)) (node (lf 53332287299617) (lf 1130507970812559392) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1812045835) (lf 3244369) (lf 8191327236412815376420) (lf 1812045835)) (node (lf 130304007577765) (lf 1135006073687015468) (lf 130304007577765) (lf 130304007577765)) (node (lf 5973286981) (lf 119853479051348) (lf 5973286981) (lf 5973286981)) (node (lf 909387) (lf 855787289937690684) (lf 909387) (lf 909387))) (node (node (lf 3422724115) (lf 3539327) (lf 999920077514719312) (lf 3422724115)) (node (lf 3959873587) (lf 138550142861358) (lf 3959873587) (lf 3959873587)) (node (lf 101553901350691461164236816) (lf 1135043460975231078) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 811091) (lf 6936696424625011425292) (lf 811091) (lf 811091))) (node (node (lf 12550627467) (lf 1117012562409111557) (lf 12550627467) (lf 12550627467)) (node (lf 66524279136297) (lf 9150503894947532996662) (lf 66524279136297) (lf 66524279136297)) (node (lf 103971162662587912732344344) (lf 1022431474555158548) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2056411) (lf 8191075026037589147668) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1597579) (lf 3375405) (lf 6789194540624220913696) (lf 1597579)) (node (lf 8486322021408760414342) (lf 2064462) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1548465) (lf 9371927886321861476428) (lf 1548465) (lf 1548465)) (node (lf 123709890961569) (lf 846766896543399972) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 9887652990688889487364) (lf 3359067) (lf 8191201142220318539824) (lf 9887652990688889487364)) (node (lf 26941189316623) (lf 9371909854331165917228) (lf 26941189316623) (lf 26941189316623)) (node (lf 6107521091) (lf 1144050653250650196) (lf 6107521091) (lf 6107521091)) (node (lf 1859755) (lf 1022439173821022268) (lf 1859755) (lf 1859755))) (node (node (lf 10182836929063844724740) (lf 2064389) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339638464533) (lf 9371783757939645825076) (lf 31339638464533) (lf 31339638464533)) (node (lf 6107619411) (lf 846753702403866636) (lf 6107619411) (lf 6107619411)) (node (lf 1859795) (lf 8191201122429109239820) (lf 1859795) (lf 1859795))) (node (node (lf 10805747853) (lf 138553900974087) (lf 10805747853) (lf 10805747853)) (node (lf 16711622825) (lf 9371927874227233570870) (lf 16711622825) (lf 16711622825)) (node (lf 12765696389844703002650) (lf 846759199962005526) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2089185) (lf 8191201126827155750932) (lf 2089185) (lf 2089185)))) (node (node (node (lf 319495) (lf 3309881) (lf 8191201133424225517600) (lf 319495)) (node (lf 12416524455) (lf 139652339056726) (lf 12416524455) (lf 12416524455)) (node (lf 46734412161093) (lf 1144052857508446284) (lf 46734412161093) (lf 46734412161093)) (node (lf 1859747) (lf 1022431475763118118) (lf 1859747) (lf 1859747))) (node (node (lf 81605370723237347941498886) (lf 3178857) (lf 7674737348549831868472) (lf 81605370723237347941498886)) (node (lf 8781442908838841073806) (lf 9371756733043346669614) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912724082829) (lf 1135033564296691798) (lf 114912724082829) (lf 114912724082829)) (node (lf 1135039063399170220) (lf 1130525565414785092) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 963870386017198214) (lf 98962757812229) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 9002839869819446395028) (lf 8043744285419708792884) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232775721031) (lf 1022408384407977998) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523817079) (lf 7305649321597894688782) (lf 8523817079) (lf 8523817079))) (node (node (lf 1318945) (lf 131953073193006) (lf 1318945) (lf 1318945)) (node (lf 9224218816401005428890) (lf 9371864826031473524794) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123709890977997) (lf 1022407285701640218) (lf 123709890977997) (lf 123709890977997)) (node (lf 3211529) (lf 7674584207470803320854) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1187975) (lf 3195205) (lf 8191327234213792120864) (lf 1187975)) (node (lf 11745452171) (lf 17046683748) (lf 11745452171) (lf 11745452171)) (node (lf 98531217821735768226848774) (lf 138553498271822) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7584145449) (lf 1130525564072607792) (lf 7584145449) (lf 7584145449))) (node (node (lf 5436088337) (lf 3506547) (lf 7969930293024530235454) (lf 5436088337)) (node (lf 97318524526737) (lf 1035923578652573742) (lf 97318524526737) (lf 97318524526737)) (node (lf 52232104501263) (lf 1035951066443448416) (lf 52232104501263) (lf 52232104501263)) (node (lf 1144046262788341934) (lf 1130525566756962392) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 14563877015) (lf 1144026463994478597) (lf 14563877015) (lf 14563877015)) (node (lf 105015777091735) (lf 138550545514548) (lf 105015777091735) (lf 105015777091735)) (node (lf 122609976631447) (lf 1130488178797658132) (lf 122609976631447) (lf 122609976631447)) (node (lf 16577650871) (lf 7969885230639977381902) (lf 16577650871) (lf 16577650871))) (node (node (lf 11476983971) (lf 119858981978166) (lf 11476983971) (lf 11476983971)) (node (lf 12685058221) (lf 9371927876426256826426) (lf 12685058221) (lf 12685058221)) (node (lf 52232909938767) (lf 124809334964250) (lf 52232909938767) (lf 52232909938767)) (node (lf 3195157) (lf 8191201127926667378710) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 286731) (lf 3359011) (lf 7969840201240773361690) (lf 286731)) (node (lf 88858040197222780681601030) (lf 13691027532) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 105015911309487) (lf 112156897607756) (lf 105015911309487) (lf 105015911309487)) (node (lf 1585320401054597152) (lf 1130512368859136032) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 9597722763) (lf 3424597) (lf 8191147093527231856678) (lf 9597722763)) (node (lf 103915460010125) (lf 9371864818334892130348) (lf 103915460010125) (lf 103915460010125)) (node (lf 729161) (lf 126450683117652) (lf 729161) (lf 729161)) (node (lf 614443) (lf 1130511271226540092) (lf 614443) (lf 614443))) (node (node (lf 10403094675) (lf 14630838362) (lf 10403094675) (lf 10403094675)) (node (lf 12148170915) (lf 1135033561612337198) (lf 12148170915) (lf 12148170915)) (node (lf 132506252353681) (lf 1144052860461236344) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023669) (lf 990879888347234316) (lf 2023669) (lf 2023669))) (node (node (lf 120409073868939) (lf 123154362826848) (lf 120409073868939) (lf 120409073868939)) (node (lf 11511308765289616048152) (lf 138550679552054) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 136904298930391) (lf 124809334915092) (lf 136904298930391) (lf 136904298930391)) (node (lf 2089087) (lf 990882087907393556) (lf 2089087) (lf 2089087)))) (node (node (node (lf 7158066364012550996100) (lf 3178801) (lf 7969786161343779700768) (lf 7158066364012550996100)) (node (lf 2751782949) (lf 15033172052) (lf 2751782949) (lf 2751782949)) (node (lf 1515681) (lf 1080976068271964236) (lf 1515681) (lf 1515681)) (node (lf 15101272273) (lf 1022431475628900388) (lf 15101272273) (lf 15101272273))) (node (node (lf 9887797121270329483268) (lf 3490139) (lf 7305793455477668479024) (lf 9887797121270329483268)) (node (lf 91277957880799342247591950) (lf 9371954890327439704108) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 13758980235) (lf 9150566962934502342742) (lf 13758980235) (lf 13758980235)) (node (lf 9224444023323630321834) (lf 972881979761164350) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 12147925139) (lf 17046741118) (lf 12147925139) (lf 12147925139)) (node (lf 93091568025198314593337364) (lf 1135019268363616308) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14698569923) (lf 1022424876948422668) (lf 14698569923) (lf 14698569923)) (node (lf 2007157) (lf 990906276626694156) (lf 2007157) (lf 2007157))) (node (node (lf 14832377997) (lf 11543543852) (lf 14832377997) (lf 14832377997)) (node (lf 34638710399019) (lf 1116992771199893558) (lf 34638710399019) (lf 34638710399019)) (node (lf 122610379350219) (lf 1022424877619511318) (lf 122610379350219) (lf 122610379350219)) (node (lf 2040049) (lf 7674539171474529533974) (lf 2040049) (lf 2040049)))) (node (node (node (lf 1368199) (lf 3473723) (lf 7969849211738563002400) (lf 1368199)) (node (lf 1400875) (lf 136354072559706) (lf 1400875) (lf 1400875)) (node (lf 97926681079912863791333380) (lf 16912121934) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986798631) (lf 1022418282294476848) (lf 7986798631) (lf 7986798631))) (node (node (lf 79174434898054) (lf 3391851) (lf 999920075904106552) (lf 79174434898054)) (node (lf 1450033) (lf 8855256906177794457646) (lf 1450033) (lf 1450033)) (node (lf 121510062301325) (lf 1008926170010091610) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584211023) (lf 124809335324742) (lf 7584211023) (lf 7584211023))) (node (node (lf 2214797335) (lf 138550545121287) (lf 2214797335) (lf 2214797335)) (node (lf 34638441930803) (lf 981883681524891700) (lf 34638441930803) (lf 34638441930803)) (node (lf 52232641372183) (lf 846754801915494414) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523800679) (lf 8191102044336818536462) (lf 8523800679) (lf 8523800679))) (node (node (lf 158336117121040) (lf 100067638165556) (lf 158336117121040) (lf 158336117121040)) (node (lf 1423171021246464044) (lf 963872580610719802) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 16980353243) (lf 1130504671874973722) (lf 16980353243) (lf 16980353243)) (node (lf 3326217) (lf 8191102048734865047574) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1187973) (lf 3162439) (lf 8191147092427720228900) (lf 1187973)) (node (lf 1417261) (lf 136355548954736) (lf 1417261) (lf 1417261)) (node (lf 127008023060679) (lf 136347495727182) (lf 127008023060679) (lf 127008023060679)) (node (lf 8121000009) (lf 1130507972423172152) (lf 8121000009) (lf 8121000009))) (node (node (lf 11879456911) (lf 3424633) (lf 8191327250706466537534) (lf 11879456911)) (node (lf 16174686383) (lf 963865983540953134) (lf 16174686383) (lf 16174686383)) (node (lf 53331750412365) (lf 9372063005305799114848) (lf 53331750412365) (lf 53331750412365)) (node (lf 13577312605488510795824) (lf 6493893502061884063756) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12416458905) (lf 139646433083399) (lf 12416458905) (lf 12416458905)) (node (lf 100617327796375) (lf 1135033562014990388) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571270) (lf 1022408384810631188) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13872496543863466033208) (lf 5903633724897170210836) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1351717) (lf 16912924726) (lf 1351717) (lf 1351717)) (node (lf 16980091053) (lf 1116994970223149114) (lf 16980091053) (lf 16980091053)) (node (lf 123710025195735) (lf 1022407286104293408) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326229) (lf 7674737329858134196246) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260709) (lf 6493992592248802672672) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 139651667968076) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819308721) (lf 138552155996236) (lf 12819308721) (lf 12819308721)) (node (lf 123710025179345) (lf 1130522264463933472) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 10403045515) (lf 3424599) (lf 8191201136722760400934) (lf 10403045515)) (node (lf 8707655931444491223180) (lf 963864884029325356) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027399365) (lf 139646433263700) (lf 14027399365) (lf 14027399365)) (node (lf 2056429) (lf 1022431477239513148) (lf 2056429) (lf 2056429))) (node (node (lf 12013723795) (lf 1106020) (lf 12013723795) (lf 12013723795)) (node (lf 12282388627) (lf 1144052855495180334) (lf 12282388627) (lf 12282388627)) (node (lf 1080987069898653840) (lf 1022399588180606988) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2007219) (lf 8191093036038052151308) (lf 2007219) (lf 2007219))) (node (node (lf 12684894363) (lf 126452763508836) (lf 12684894363) (lf 12684894363)) (node (lf 12416639145) (lf 8043744286519220420662) (lf 12416639145) (lf 12416639145)) (node (lf 1008925627905540248) (lf 1022401787874983958) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 14093884496544365527102) (lf 8191147083631627206676) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 565253) (lf 3309873) (lf 7674674284960909033504) (lf 565253)) (node (lf 3288670245) (lf 2064468) (lf 3288670245) (lf 3288670245)) (node (lf 4765294659) (lf 8855473095452583051340) (lf 4765294659) (lf 4765294659)) (node (lf 8302034753247350751392) (lf 1130525563267301412) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 11611021453) (lf 3490145) (lf 990910677089189936) (lf 11611021453)) (node (lf 97318524477583) (lf 9150620983040286703660) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535388872717) (lf 9371954913417183887446) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693645) (lf 1022439173955239998) (lf 7315693645) (lf 7315693645))) (node (node (lf 10256632912558071889926) (lf 1035922481355735084) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 99517816152213) (lf 1080962874132250676) (lf 99517816152213) (lf 99517816152213)) (node (lf 46734814781461) (lf 1022435872064864268) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852564565) (lf 6124994650483552600078) (lf 7852564565) (lf 7852564565))) (node (node (lf 14832607381) (lf 139649520484396) (lf 14832607381) (lf 14832607381)) (node (lf 94905178124558541550600218) (lf 1135033562149208118) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122610245066907) (lf 972859989528608790) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162371) (lf 6789122477532624715798) (lf 3162371) (lf 3162371)))) (node (node (node (lf 335879) (lf 3195197) (lf 7674728328156437577760) (lf 335879)) (node (lf 3959775267) (lf 131956428636256) (lf 3959775267) (lf 3959775267)) (node (lf 112163408068740) (lf 1144031961552699470) (lf 112163408068740) (lf 112163408068740)) (node (lf 1108016365720846534) (lf 1022424879364341808) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1140973581) (lf 3375473) (lf 7969930291925018607676) (lf 1140973581)) (node (lf 62125695688721) (lf 8264979110216524578862) (lf 62125695688721) (lf 62125695688721)) (node (lf 8117504253868195217548) (lf 1117012562409193562) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523735119) (lf 1130522267685158992) (lf 8523735119) (lf 8523735119))) (node (node (lf 3825410069) (lf 1080966172666970119) (lf 3825410069) (lf 3825410069)) (node (lf 31339772698647) (lf 9371927873127721943092) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441748167) (lf 1022425976594284558) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986667575) (lf 7305739393590442262542) (lf 7986667575) (lf 7986667575))) (node (node (lf 1319057) (lf 12080414772) (lf 1319057) (lf 1319057)) (node (lf 12685107381) (lf 1144016568389894202) (lf 12685107381) (lf 12685107381)) (node (lf 1135030266232520908) (lf 1022421579353014298) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3260685) (lf 8191147084731138834454) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1384593) (lf 3293511) (lf 990893084097576996) (lf 1384593)) (node (lf 33538393350157) (lf 139654620758136) (lf 33538393350157) (lf 33538393350157)) (node (lf 8486466154191170060422) (lf 138554572144718) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282196221107966115880) (lf 1022431476971077688) (lf 13282196221107966115880) (lf 13282196221107966115880))) (node (node (lf 14026940557) (lf 3219847) (lf 990906280384790596) (lf 14026940557)) (node (lf 16174686377) (lf 9150548926545760272430) (lf 16174686377) (lf 16174686377)) (node (lf 62127843434513) (lf 138553900974180) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175177905) (lf 6051198665889813790732) (lf 16175177905) (lf 16175177905))) (node (node (lf 50031738707987) (lf 131948912214021) (lf 50031738707987) (lf 50031738707987)) (node (lf 9076653869361651925158) (lf 1144052855897833524) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061472918) (lf 846758100450377748) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712114361) (lf 6125039689778361270292) (lf 16712114361) (lf 16712114361))) (node (node (lf 88255274414891845003001860) (lf 123157785346106) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 16980091061) (lf 9372026955618059157562) (lf 16980091061) (lf 16980091061)) (node (lf 1144037465621479638) (lf 1022413883174158368) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3277079) (lf 8191291199919214952470) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1335431) (lf 3227943) (lf 6789149504627947126816) (lf 1335431)) (node (lf 127005875298467) (lf 819278) (lf 127005875298467) (lf 127005875298467)) (node (lf 1564833) (lf 981896875664425036) (lf 1564833) (lf 1564833)) (node (lf 123710025113761) (lf 1130525562998865952) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 13624369291) (lf 3227993) (lf 990893084902883376) (lf 13624369291)) (node (lf 1433647) (lf 138550008512556) (lf 1433647) (lf 1433647)) (node (lf 5302231115) (lf 1144040757645852756) (lf 5302231115) (lf 5302231115)) (node (lf 2056431) (lf 120958896332860) (lf 2056431) (lf 2056431))) (node (node (lf 7748434236364146507923) (lf 16107044871) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1482805) (lf 9371765743541136310324) (lf 1482805) (lf 1482805)) (node (lf 5839167571) (lf 1022407284762116108) (lf 5839167571) (lf 5839167571)) (node (lf 2023603) (lf 7231952416195958210572) (lf 2023603) (lf 2023603))) (node (node (lf 14832328853) (lf 136347495727111) (lf 14832328853) (lf 14832328853)) (node (lf 12416622761) (lf 981884781036519478) (lf 12416622761) (lf 12416622761)) (node (lf 1117015867454455960) (lf 1022408384944848918) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 2089213) (lf 990893083023835156) (lf 2089213) (lf 2089213)))) (node (node (node (lf 1613957) (lf 3424567) (lf 7231970441589584003104) (lf 1613957)) (node (lf 401449) (lf 14362116182) (lf 401449) (lf 401449)) (node (lf 14161600707) (lf 9150666036628746534988) (lf 14161600707) (lf 14161600707)) (node (lf 811075) (lf 1022420480646676518) (lf 811075) (lf 811075))) (node (node (lf 1171471) (lf 3457381) (lf 7969840217733447778360) (lf 1171471)) (node (lf 105015105872015) (lf 1144052855360962604) (lf 105015105872015) (lf 105015105872015)) (node (lf 12249124497688531386380) (lf 138552827215958) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16175177901) (lf 1130517868833275972) (lf 16175177901) (lf 16175177901))) (node (node (lf 118209782145171) (lf 138550008184837) (lf 118209782145171) (lf 118209782145171)) (node (lf 134702591025301) (lf 1008905279020630068) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544308434414017740820) (lf 1022398488803180558) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16712114357) (lf 6125039686479826386958) (lf 16712114357) (lf 16712114357))) (node (node (lf 990895282853200020) (lf 112161863598126) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 105015911211163) (lf 9372062982216054931510) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956933029675162) (lf 1022439171270885398) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3416479) (lf 7969714098252183502870) (lf 3416479) (lf 3416479)))) (node (node (node (lf 598033) (lf 3309887) (lf 7969930276531855818784) (lf 598033)) (node (lf 12550774955) (lf 15435874404) (lf 12550774955) (lf 12550774955)) (node (lf 56630687948871) (lf 1117012562409111630) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870067985174806694) (lf 1022431476434206768) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 2214731789) (lf 3482023) (lf 8191327249606954909756) (lf 2214731789)) (node (lf 91882494582086001678942224) (lf 1135009372356165678) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8707854109071898083468) (lf 1135033564565127258) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114734831) (lf 1130525566220091472) (lf 17114734831) (lf 17114734831))) (node (node (lf 5973155865) (lf 112156897542151) (lf 5973155865) (lf 5973155865)) (node (lf 93696104730989123407855638) (lf 9371954894725486215220) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122610110881943) (lf 124809334865934) (lf 122610110881943) (lf 122610110881943)) (node (lf 17114783975) (lf 7674701296663068655630) (lf 17114783975) (lf 17114783975))) (node (node (lf 87650737709102135901454371) (lf 139650057355316) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 12685107381) (lf 9371909862027747311674) (lf 12685107381) (lf 12685107381)) (node (lf 69825498701915) (lf 1022431474957811738) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211535) (lf 990893083158052886) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1646761) (lf 3490125) (lf 990895283120865316) (lf 1646761)) (node (lf 97318390292645) (lf 810742497637990444) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436416071) (lf 117654455763028) (lf 5436416071) (lf 5436416071)) (node (lf 893003) (lf 124809335210040) (lf 893003) (lf 893003))) (node (node (lf 7674638256168252850316) (lf 3408255) (lf 8191327255104513048646) (lf 7674638256168252850316)) (node (lf 3691421747) (lf 9150566940944269787182) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192721) (lf 138555109081188) (lf 62128917192721) (lf 62128917192721)) (node (lf 958563) (lf 8191029985643268849676) (lf 958563) (lf 958563))) (node (node (lf 1270064576834265106) (lf 16912121861) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 9076653868811560468630) (lf 8855274924974350483510) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426882133) (lf 1130507970007253012) (lf 66526426882133) (lf 66526426882133)) (node (lf 1007707) (lf 7305631310497920057364) (lf 1007707) (lf 1007707))) (node (node (lf 6641602578041397330052) (lf 136351925076026) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 69823216705591) (lf 981896874993238092) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843297) (lf 846764697520144416) (lf 1843297) (lf 1843297)) (node (lf 3195163) (lf 7969714100451206758426) (lf 3195163) (lf 3195163)))))) (node (node (node (node (node (lf 155655) (lf 3244321) (lf 8191183115727181119514) (lf 155655)) (node (lf 1368103) (lf 117661435084876) (lf 1368103) (lf 1368103)) (node (lf 12819325103) (lf 138552155947084) (lf 12819325103) (lf 12819325103)) (node (lf 1585320401457315920) (lf 1022424878290599968) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 2885787659) (lf 3342673) (lf 999920074561929252) (lf 2885787659)) (node (lf 103915728511117) (lf 9150404810258172526636) (lf 103915728511117) (lf 103915728511117)) (node (lf 598085) (lf 1080983764853276756) (lf 598085) (lf 598085)) (node (lf 909355) (lf 1022421581634715708) (lf 909355) (lf 909355))) (node (node (lf 1812127763) (lf 13691314252) (lf 999920078051590232) (lf 1812127763)) (node (lf 3959840787) (lf 1144009971320258606) (lf 3959840787) (lf 3959840787)) (node (lf 132505178579145) (lf 9372063008604333998182) (lf 132505178579145) (lf 132505178579145)) (node (lf 811059) (lf 7231844329804901122060) (lf 811059) (lf 811059))) (node (node (lf 14698111115) (lf 1117012562409111559) (lf 14698111115) (lf 14698111115)) (node (lf 66524279136281) (lf 9371864823832450269238) (lf 66524279136281) (lf 66524279136281)) (node (lf 103972048106303450790821912) (lf 1130517865612050452) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2056379) (lf 7010501419716539875348) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1335443) (lf 3440941) (lf 6936768493214165762080) (lf 1335443)) (node (lf 8486322024707362447494) (lf 17046683726) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1548449) (lf 1008918473428697164) (lf 1548449) (lf 1548449)) (node (lf 15101305041) (lf 1022420480512458788) (lf 15101305041) (lf 15101305041))) (node (node (lf 9887797105876965343236) (lf 3391835) (lf 7674701315354766327856) (lf 9887797105876965343236)) (node (lf 34637904994319) (lf 9150566939844758159404) (lf 34637904994319) (lf 34637904994319)) (node (lf 6107521035) (lf 139654889193556) (lf 6107521035) (lf 6107521035)) (node (lf 2056395) (lf 1130525564877914172) (lf 2056395) (lf 2056395))) (node (node (lf 10182981044251920580612) (lf 2064517) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 64325255864341) (lf 918833285265195060) (lf 64325255864341) (lf 64325255864341)) (node (lf 14698602707) (lf 1022420478901846028) (lf 14698602707) (lf 14698602707)) (node (lf 1859763) (lf 7674701295563557027852) (lf 1859763) (lf 1859763))) (node (node (lf 12684894357) (lf 138554572144645) (lf 12684894357) (lf 12684894357)) (node (lf 16711622809) (lf 1008906378800791606) (lf 16711622809) (lf 16711622809)) (node (lf 12765696388194831515674) (lf 1022420479572934678) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2072825) (lf 990906277163565076) (lf 2072825) (lf 2072825)))) (node (node (node (lf 581639) (lf 3359035) (lf 7231979448788838760480) (lf 581639)) (node (lf 11879653541) (lf 123159932829786) (lf 11879653541) (lf 11879653541)) (node (lf 55531042054213) (lf 117653516222542) (lf 55531042054213) (lf 55531042054213)) (node (lf 7852564549) (lf 972868785621631014) (lf 7852564549) (lf 7852564549))) (node (node (lf 9961593105863934074886) (lf 3260777) (lf 990906279579484216) (lf 9961593105863934074886)) (node (lf 8781505959783715651726) (lf 8043600166933097791534) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 121510062301381) (lf 9150666042126304673878) (lf 121510062301381) (lf 121510062301381)) (node (lf 1957999) (lf 1022431477910601798) (lf 1957999) (lf 1957999))) (node (node (lf 963870385950048390) (lf 98965107015732) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9002857884217955877012) (lf 8265105214304626065460) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65427317923927) (lf 1022413881966198798) (lf 65427317923927) (lf 65427317923927)) (node (lf 8121147495) (lf 7674593210272011567118) (lf 8121147495) (lf 8121147495))) (node (node (lf 158331889188880) (lf 136351119769646) (lf 158331889188880) (lf 158331889188880)) (node (lf 9224227823600260169882) (lf 981886979388588090) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101305051) (lf 1022408385213284378) (lf 15101305051) (lf 15101305051)) (node (lf 3227913) (lf 8191093041535610290198) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1253511) (lf 3227973) (lf 999920074293493792) (lf 1253511)) (node (lf 12550758563) (lf 131956831289446) (lf 12550758563) (lf 12550758563)) (node (lf 98531217821735768159698950) (lf 1144037459110920270) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121098341) (lf 846777891659677752) (lf 8121098341) (lf 8121098341))) (node (node (lf 5436219409) (lf 3252619) (lf 990906279982137406) (lf 5436219409)) (node (lf 132503030849709) (lf 1080959575597367342) (lf 132503030849709) (lf 132503030849709)) (node (lf 100949364644900102929465414) (lf 1080987063388242016) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1974385) (lf 124809469722718) (lf 1974385) (lf 1974385))) (node (node (lf 10805780629) (lf 1144026463994478599) (lf 10805780629) (lf 10805780629)) (node (lf 101717107859607) (lf 1144013269855141940) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804653068487) (lf 1022405086275698708) (lf 135804653068487) (lf 135804653068487)) (node (lf 2039929) (lf 990906276760911886) (lf 2039929) (lf 2039929))) (node (node (lf 12013854883) (lf 12214632502) (lf 12013854883) (lf 12013854883)) (node (lf 1548469) (lf 1135030263882711098) (lf 1548469) (lf 1548469)) (node (lf 69825364451415) (lf 138003474497562) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227925) (lf 7674701301061115166742) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 548875) (lf 3178789) (lf 7674701303260138422298) (lf 548875)) (node (lf 88859811084653856798556166) (lf 131955086458956) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1144019321196298414) (lf 1035940071327039564) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 123710025212121) (lf 1022431475360464928) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 10403029131) (lf 3473749) (lf 7674674288259443916838) (lf 10403029131)) (node (lf 130303739076749) (lf 1116987273641574444) (lf 130303739076749) (lf 130303739076749)) (node (lf 13490512069) (lf 131948912345172) (lf 13490512069) (lf 13490512069)) (node (lf 109412288176133264657432618) (lf 891816086956720188) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 12013707411) (lf 15033171975) (lf 12013707411) (lf 12013707411)) (node (lf 12148170899) (lf 1135039059170557998) (lf 12148170899) (lf 12148170899)) (node (lf 1080987069898653896) (lf 138001326563388) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 2056437) (lf 8191075021639542636556) (lf 2056437) (lf 2056437))) (node (node (lf 981886983751221386) (lf 1035951066443415559) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12416639157) (lf 1144014369366589494) (lf 12416639157) (lf 12416639157)) (node (lf 136903762043081) (lf 138003474448404) (lf 136903762043081) (lf 136903762043081)) (node (lf 14093884496544902529118) (lf 8191093040436098662420) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 106501) (lf 3211569) (lf 990888685782564896) (lf 106501)) (node (lf 3288670247) (lf 819284) (lf 3288670247) (lf 3288670247)) (node (lf 1450145) (lf 1117004865827799116) (lf 1450145) (lf 1450145)) (node (lf 123709622460577) (lf 1022435873675477028) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 11610988683) (lf 3318163) (lf 8191237171017337569328) (lf 11610988683)) (node (lf 97318524510375) (lf 1080958476085919788) (lf 97318524510375) (lf 97318524510375)) (node (lf 14698504387) (lf 1135026967226826838) (lf 14698504387) (lf 14698504387)) (node (lf 7584194661) (lf 1022435875420307518) (lf 7584194661) (lf 7584194661))) (node (node (lf 12147957909) (lf 17046757502) (lf 12147957909) (lf 12147957909)) (node (lf 93091568025196665124454420) (lf 1008905279020580916) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14698569875) (lf 1022425976460066828) (lf 14698569875) (lf 14698569875)) (node (lf 8121131109) (lf 990910674673270796) (lf 8121131109) (lf 8121131109))) (node (node (lf 14832607393) (lf 131952938975276) (lf 14832607393) (lf 14832607393)) (node (lf 34638710399003) (lf 138550679732278) (lf 34638710399003) (lf 34638710399003)) (node (lf 122610379350171) (lf 1022425977131155478) (lf 122610379350171) (lf 122610379350171)) (node (lf 2040033) (lf 8191048005539336503318) (lf 2040033) (lf 2040033)))) (node (node (node (lf 1630343) (lf 3506491) (lf 990896382364074016) (lf 1630343)) (node (lf 3154485291) (lf 16913219674) (lf 3154485291) (lf 3154485291)) (node (lf 97926681115941660810297348) (lf 981902372551442510) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6912794663) (lf 1130504673351368752) (lf 6912794663) (lf 6912794663))) (node (node (lf 95667176464518) (lf 3457387) (lf 7231979464182001549372) (lf 95667176464518)) (node (lf 26941189365801) (lf 9150404811357684154414) (lf 26941189365801) (lf 26941189365801)) (node (lf 130306155323533) (lf 8855446081551400173658) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584210991) (lf 1022439174492110918) (lf 7584210991) (lf 7584210991))) (node (node (lf 3825410071) (lf 1116992771199516679) (lf 3825410071) (lf 3825410071)) (node (lf 34638441930791) (lf 8855419039062914973748) (lf 34638441930791) (lf 34638441930791)) (node (lf 103367511432038939215151174) (lf 1022420479036063758) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523800663) (lf 7674638246268285353998) (lf 8523800663) (lf 8523800663))) (node (node (lf 1297089471455625232) (lf 102266661453876) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 173726931304500) (lf 102261292957754) (lf 173726931304500) (lf 173726931304500)) (node (lf 15101305037) (lf 846761398985261082) (lf 15101305037) (lf 15101305037)) (node (lf 3178765) (lf 6789194535126662774806) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1253509) (lf 3211591) (lf 6936804524210208047140) (lf 1253509)) (node (lf 26941055131661) (lf 16913399920) (lf 26941055131661) (lf 26941055131661)) (node (lf 127008023044291) (lf 16912253006) (lf 127008023044291) (lf 127008023044291)) (node (lf 8120999977) (lf 1022424879901212728) (lf 8120999977) (lf 8120999977))) (node (node (lf 14026940559) (lf 3449251) (lf 999920076306759742) (lf 14026940559)) (node (lf 11879686313) (lf 95664223191086) (lf 11879686313) (lf 11879686313)) (node (lf 62127843434573) (lf 1144052858850623584) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194321) (lf 6936615359831718608908) (lf 16175194321) (lf 16175194321))) (node (node (lf 14563942553) (lf 139647037456462) (lf 14563942553) (lf 14563942553)) (node (lf 105015642742935) (lf 1135039059573211188) (lf 105015642742935) (lf 105015642742935)) (node (lf 8191327264458147414166) (lf 1022413882368851988) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130777) (lf 6789077440436839301140) (lf 16712130777) (lf 16712130777))) (node (node (lf 55528894341157) (lf 139650191573046) (lf 55528894341157) (lf 55528894341157)) (node (lf 2072765) (lf 138550948167738) (lf 2072765) (lf 2072765)) (node (lf 140202699612375) (lf 1130493677161185312) (lf 140202699612375) (lf 140202699612375)) (node (lf 3162391) (lf 990900779739562006) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1138821) (lf 3309861) (lf 7674584212968361459744) (lf 1138821)) (node (lf 127005338443943) (lf 14362001486) (lf 127005338443943) (lf 127005338443943)) (node (lf 12819308705) (lf 8486466156383682871372) (lf 12819308705) (lf 12819308705)) (node (lf 15101321433) (lf 124809335013408) (lf 15101321433) (lf 15101321433))) (node (node (lf 11476787339) (lf 3490135) (lf 7674701309857208188966) (lf 11476787339)) (node (lf 8707709976289488486540) (lf 94564711563308) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14564270277) (lf 1080990361923141716) (lf 14564270277) (lf 14564270277)) (node (lf 1941707) (lf 1130517868296405052) (lf 1941707) (lf 1941707))) (node (node (lf 14161207443) (lf 15435874309) (lf 14161207443) (lf 14161207443)) (node (lf 12550824099) (lf 819754094939258932) (lf 12550824099) (lf 12550824099)) (node (lf 1080987069898621072) (lf 1022401787203895308) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2056439) (lf 7674638245168773726220) (lf 2056439) (lf 2056439))) (node (node (lf 14832378011) (lf 126452897726564) (lf 14832378011) (lf 14832378011)) (node (lf 12416639129) (lf 963870382527004726) (lf 12416639129) (lf 12416639129)) (node (lf 1117015867454570648) (lf 1022405086409916438) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 115457101795695841518534718) (lf 7010591491709087449108) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1155205) (lf 3375413) (lf 7969822190140798730272) (lf 1155205)) (node (lf 3825541157) (lf 17046683732) (lf 3825541157) (lf 3825541157)) (node (lf 13356277955) (lf 9150621000632472748108) (lf 13356277955) (lf 13356277955)) (node (lf 1859683) (lf 1022413883576811558) (lf 1859683) (lf 1859683))) (node (node (lf 13758505101) (lf 3514795) (lf 999920075367235632) (lf 13758505101)) (node (lf 105015240155279) (lf 1135033561478119468) (lf 105015240155279) (lf 105015240155279)) (node (lf 59928551661581) (lf 1035945568885309526) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315693613) (lf 1130525565012131902) (lf 7315693613) (lf 7315693613))) (node (node (lf 10256777027746147745798) (lf 1080958476085460997) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 103916265447589) (lf 1116991671688085556) (lf 103916265447589) (lf 103916265447589)) (node (lf 48933972254741) (lf 124809334849548) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852564533) (lf 6936651389728249266190) (lf 7852564533) (lf 7852564533))) (node (node (lf 14832607373) (lf 98967723868206) (lf 14832607373) (lf 14832607373)) (node (lf 94905178115550791936065562) (lf 9371981917422762115126) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610245001371) (lf 1022435872735952918) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195139) (lf 7010483406417541988374) (lf 3195139) (lf 3195139)))) (node (node (node (lf 204805) (lf 3244349) (lf 990899680899006496) (lf 204805)) (node (lf 3959775243) (lf 136354475212896) (lf 3959775243) (lf 3959775243)) (node (lf 112163609419908) (lf 1008926169741606990) (lf 112163609419908) (lf 112163609419908)) (node (lf 1108016365720846502) (lf 1130511270421233712) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 2214731791) (lf 3408241) (lf 990906279847919676) (lf 2214731791)) (node (lf 62125695672361) (lf 837765194913890350) (lf 62125695672361) (lf 62125695672361)) (node (lf 8707800064226900869260) (lf 138553095651418) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735087) (lf 124809335406672) (lf 8523735087) (lf 8523735087))) (node (node (lf 5972893717) (lf 138550947823621) (lf 5972893717) (lf 5972893717)) (node (lf 34638307581975) (lf 1008905279289163828) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441748119) (lf 1022431474152505358) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130791) (lf 7010609502809062080526) (lf 16712130791) (lf 16712130791))) (node (node (lf 1843361) (lf 131953475846196) (lf 1843361) (lf 1843361)) (node (lf 12685107373) (lf 8043744288718243676218) (lf 12685107373) (lf 12685107373)) (node (lf 1826911) (lf 1022424877887946778) (lf 1826911) (lf 1826911)) (node (lf 3293453) (lf 7305739397988488773654) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1646737) (lf 3342663) (lf 8191183121224739258404) (lf 1646737)) (node (lf 33538124849165) (lf 17047715966) (lf 33538124849165) (lf 33538124849165)) (node (lf 1035945575395639430) (lf 138555109081166) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13282196226605524254760) (lf 1130517868027969592) (lf 13282196226605524254760) (lf 13282196226605524254760))) (node (node (lf 11879587985) (lf 3416479) (lf 8191291225207982391364) (lf 11879587985)) (node (lf 16174686353) (lf 1135024765519183918) (lf 16174686353) (lf 16174686353)) (node (lf 62127843418185) (lf 1144040757645852772) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057660081) (lf 7231790286609372577804) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 50031738707979) (lf 131948912214023) (lf 50031738707979) (lf 50031738707979)) (node (lf 9076653869361651925142) (lf 7527109351664846848054) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 1022420479438716948) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16711884985) (lf 6493974571253223391252) (lf 16711884985) (lf 16711884985))) (node (node (lf 95119098552483) (lf 12483067962) (lf 95119098552483) (lf 95119098552483)) (node (lf 16980091053) (lf 1135043458022441018) (lf 16980091053) (lf 16980091053)) (node (lf 139653010940122) (lf 1130500274231050272) (lf 139653010940122) (lf 139653010940122)) (node (lf 3293463) (lf 999920073622405142) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1597575) (lf 3260711) (lf 7010510433512864399392) (lf 1597575)) (node (lf 127005875364007) (lf 15435874382) (lf 127005875364007) (lf 127005875364007)) (node (lf 12685090993) (lf 8855419052257054507084) (lf 12685090993) (lf 12685090993)) (node (lf 15101321377) (lf 1022408385884373028) (lf 15101321377) (lf 15101321377))) (node (node (lf 7453250302387237781643) (lf 3277145) (lf 8191183127821809025072) (lf 7453250302387237781643)) (node (lf 34637904994347) (lf 8043744281021662281772) (lf 34637904994347) (lf 34637904994347)) (node (lf 6107537483) (lf 1117024657037197396) (lf 6107537483) (lf 6107537483)) (node (lf 1958091) (lf 124809335242812) (lf 1958091) (lf 1958091))) (node (node (lf 1220629) (lf 16643981317) (lf 1220629) (lf 1220629)) (node (lf 31339638579221) (lf 837768493448773684) (lf 31339638579221) (lf 31339638579221)) (node (lf 6107603027) (lf 1022408384273760268) (lf 6107603027) (lf 6107603027)) (node (lf 2056419) (lf 8191183108030599725068) (lf 2056419) (lf 2056419))) (node (node (lf 12684845197) (lf 136348502524004) (lf 12684845197) (lf 12684845197)) (node (lf 12416622745) (lf 8486484158687564480566) (lf 12416622745) (lf 12416622745)) (node (lf 1794139) (lf 1022413882503069718) (lf 1794139) (lf 1794139)) (node (lf 2089209) (lf 7010609506107596963860) (lf 2089209) (lf 2089209)))) (node (node (node (lf 1105927) (lf 3211577) (lf 7674692299359418548256) (lf 1105927)) (node (lf 466985) (lf 126458199326806) (lf 466985) (lf 466985)) (node (lf 8338874188302428700867) (lf 1135039061183823948) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 811043) (lf 1022421580158320678) (lf 811043) (lf 811043))) (node (node (lf 43433863553039) (lf 3506533) (lf 990895284463042616) (lf 43433863553039)) (node (lf 131403384938639) (lf 6862999539014284247086) (lf 131403384938639) (lf 131403384938639)) (node (lf 12249124496039062568972) (lf 1144031961552814166) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16980484301) (lf 1022435875822960708) (lf 16980484301) (lf 16980484301))) (node (node (lf 819738705199775878) (lf 138550008184839) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 6936804533563976614036) (lf 98962758074420) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544308436063486509076) (lf 1022399588314824718) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16980549813) (lf 6493974567954688507918) (lf 16980549813) (lf 16980549813))) (node (node (lf 990895282853200012) (lf 11677581358) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 9224227824150620029098) (lf 8043699252721969889338) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956933029609626) (lf 1130525562327777302) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3514795) (lf 990879889018322966) (lf 3514795) (lf 3514795)))) (node (node (node (lf 335897) (lf 3350935) (lf 990906277968871456) (lf 335897)) (node (lf 11611234443) (lf 16107044964) (lf 11611234443) (lf 11611234443)) (node (lf 98530627489893313900199942) (lf 138553095569486) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584145509) (lf 1130517867491098672) (lf 7584145509) (lf 7584145509))) (node (node (lf 3288473613) (lf 3359091) (lf 999920076172542012) (lf 3288473613)) (node (lf 11216124826914795094032) (lf 9150503890549486485550) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 52232238784583) (lf 1135039062123348058) (lf 52232238784583) (lf 52232238784583)) (node (lf 16175194287) (lf 124809335472216) (lf 16175194287) (lf 16175194287))) (node (node (lf 10268893333) (lf 1080976068271767559) (lf 10268893333) (lf 10268893333)) (node (lf 93696104730988573316399126) (lf 1035926877187637300) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311441649815) (lf 1022439170734014478) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783959) (lf 990896381156114446) (lf 17114783959) (lf 17114783959))) (node (node (lf 11208532131) (lf 102266795671606) (lf 11208532131) (lf 11208532131)) (node (lf 139100906021045) (lf 981886980059775034) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332690001999) (lf 1130517866014703642) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244303) (lf 8191183113528157863958) (lf 3244303) (lf 3244303)))) (node (node (node (lf 7379454317793767374980) (lf 3457359) (lf 8191201135623248773156) (lf 7379454317793767374980)) (node (lf 95119232770189) (lf 8486313016404165951532) (lf 95119232770189) (lf 95119232770189)) (node (lf 5973286983) (lf 1035945568885194836) (lf 5973286983) (lf 5973286983)) (node (lf 892971) (lf 138003474743352) (lf 892971) (lf 892971))) (node (node (lf 1204243) (lf 3441023) (lf 999920076843630662) (lf 1204243)) (node (lf 3959857203) (lf 1135026964542472238) (lf 3959857203) (lf 3959857203)) (node (lf 101553310987325458780586000) (lf 1144050653250650212) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 958547) (lf 8191048000041778364428) (lf 958547) (lf 958547))) (node (node (lf 1270064576834265098) (lf 117656804687958) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 1515577) (lf 9150422830154240180278) (lf 1515577) (lf 1515577)) (node (lf 66526963769431) (lf 1022424877485293588) (lf 66526963769431) (lf 66526963769431)) (node (lf 1007675) (lf 7674566191972782178324) (lf 1007675) (lf 1007675))) (node (node (lf 774711505958748292) (lf 16912957498) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 69823216705583) (lf 1008918473160114252) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332690018385) (lf 1022420480244023328) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244315) (lf 8191075029336124031002) (lf 3244315) (lf 3244315)))))) (node (node (node (node (node (lf 286727) (lf 3277089) (lf 7010609509406131847194) (lf 286727)) (node (lf 30239724216359) (lf 119860458373196) (lf 30239724216359) (lf 30239724216359)) (node (lf 12819292335) (lf 1144026463994495052) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401457315872) (lf 1130511269347491872) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 1812062219) (lf 3375445) (lf 6789194543922755797030) (lf 1812062219)) (node (lf 130304812916909) (lf 8855355984270085161004) (lf 130304812916909) (lf 130304812916909)) (node (lf 5973352521) (lf 1117012562409111636) (lf 5973352521) (lf 5973352521)) (node (lf 811083) (lf 882808887701962812) (lf 811083) (lf 811083))) (node (node (lf 5570256915) (lf 1105998) (lf 5570256915) (lf 5570256915)) (node (lf 12282405043) (lf 8855473078959908634670) (lf 12282405043) (lf 12282405043)) (node (lf 132505178579089) (lf 1144052859253276774) (lf 132505178579089) (lf 132505178579089)) (node (lf 679987) (lf 7674566187574735667212) (lf 679987) (lf 679987))) (node (node (lf 14698373275) (lf 1144034161180262490) (lf 14698373275) (lf 14698373275)) (node (lf 11511025036863824265240) (lf 981884780365332534) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 103972048137830297584074776) (lf 1022435872601735188) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16980353213) (lf 7231862348601457147924) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 1597587) (lf 3457325) (lf 7010555469509138186272) (lf 1597587)) (node (lf 8486322024707295297670) (lf 14362001492) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12416589985) (lf 9371954907919625748556) (lf 12416589985) (lf 12416589985)) (node (lf 123709890896033) (lf 1022424878559035428) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 81000834017446539126980612) (lf 3440987) (lf 990896383437815856) (lf 81000834017446539126980612)) (node (lf 34637770711055) (lf 9371927868729675431980) (lf 34637770711055) (lf 34637770711055)) (node (lf 13758980291) (lf 8265123247394833252438) (lf 13758980291) (lf 13758980291)) (node (lf 2056363) (lf 1022424880303865918) (lf 2056363) (lf 2056363))) (node (node (lf 83418980840614172431630340) (lf 2064391) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 33538661720085) (lf 8265060178308352278580) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430134467) (lf 1130506869958737932) (lf 14430134467) (lf 14430134467)) (node (lf 1728691) (lf 7969876222341210996748) (lf 1728691) (lf 1728691))) (node (node (lf 14832378005) (lf 139654889193479) (lf 14832378005) (lf 14832378005)) (node (lf 9150418326558640242840) (lf 9371954895824997842998) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 104576584825607806998102042) (lf 1130506870629826582) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2072817) (lf 8191291198819703324692) (lf 2072817) (lf 2072817)))) (node (node (node (lf 1171591) (lf 3391803) (lf 7305766425083811184672) (lf 1171591)) (node (lf 12416524453) (lf 14630551642) (lf 12416524453) (lf 12416524453)) (node (lf 55531042086981) (lf 131948912214094) (lf 55531042086981) (lf 55531042086981)) (node (lf 6778560549) (lf 1022435873809694758) (lf 6778560549) (lf 6778560549))) (node (node (lf 96216999387275) (lf 3309929) (lf 8191291218610912624696) (lf 96216999387275)) (node (lf 8781505959783715618958) (lf 8264961095818015064110) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306155323589) (lf 1135043459901489238) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584211047) (lf 1130517868967493702) (lf 7584211047) (lf 7584211047))) (node (node (lf 1253401) (lf 1035926879402246196) (lf 1253401) (lf 1253401)) (node (lf 9002857885867424645268) (lf 9371909858729212428340) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 52232775720983) (lf 1130500273023090702) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121147479) (lf 7969741115451901263886) (lf 8121147479) (lf 8121147479))) (node (node (lf 1297089471455625232) (lf 16912859182) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1548349) (lf 1116994970222968890) (lf 1548349) (lf 1548349)) (node (lf 139103053766861) (lf 1022413882771505178) (lf 139103053766861) (lf 139103053766861)) (node (lf 3260681) (lf 7674593214670058078230) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1384583) (lf 3293509) (lf 7674593222366639472676) (lf 1384583)) (node (lf 12550758539) (lf 136354877866086) (lf 12550758539) (lf 12550758539)) (node (lf 118210990497987) (lf 126450683117646) (lf 118210990497987) (lf 118210990497987)) (node (lf 7584129097) (lf 1022420481854636088) (lf 7584129097) (lf 7584129097))) (node (node (lf 9731956877) (lf 3375481) (lf 8191291221909447508030) (lf 9731956877)) (node (lf 11879702697) (lf 138550142681134) (lf 11879702697) (lf 11879702697)) (node (lf 100949364644900102929465358) (lf 1144037459110953056) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211025) (lf 138003609256030) (lf 7584211025) (lf 7584211025))) (node (node (lf 12416393365) (lf 119852807864325) (lf 12416393365) (lf 12416393365)) (node (lf 135802102669463) (lf 8855473082258443518004) (lf 135802102669463) (lf 135802102669463)) (node (lf 122609976533143) (lf 1130491477332590612) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121147449) (lf 8191327224318187470862) (lf 8121147449) (lf 8121147449))) (node (node (lf 12013887651) (lf 131953610063926) (lf 12013887651) (lf 12013887651)) (node (lf 16980091061) (lf 9371954898024021098554) (lf 16980091061) (lf 16980091061)) (node (lf 69825364451407) (lf 1022439171539320858) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277077) (lf 990896381692985366) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 286739) (lf 3195173) (lf 990906277566218266) (lf 286739)) (node (lf 88859811120682653817520134) (lf 136353133035596) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12819341473) (lf 1080976068271833164) (lf 12819341473) (lf 12819341473)) (node (lf 15101321437) (lf 1130517866417356832) (lf 15101321437) (lf 15101321437))) (node (node (lf 11476770955) (lf 3490133) (lf 990893084231794726) (lf 11476770955)) (node (lf 6936768500368374268044) (lf 138550008463404) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027399367) (lf 136347495727188) (lf 14027399367) (lf 14027399367)) (node (lf 1958125) (lf 1022425979681292348) (lf 1958125) (lf 1958125))) (node (node (lf 14161191059) (lf 15033491552) (lf 14161191059) (lf 14161191059)) (node (lf 12550856883) (lf 1135043457217134638) (lf 12550856883) (lf 12550856883)) (node (lf 1008921229187940496) (lf 1022395190134030348) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2007267) (lf 7231862344203410636812) (lf 2007267) (lf 2007267))) (node (node (lf 10805797013) (lf 1080987063388209159) (lf 10805797013) (lf 10805797013)) (node (lf 101717107974297) (lf 100062269702198) (lf 101717107974297) (lf 101717107974297)) (node (lf 136903762043033) (lf 1022439171136667668) (lf 136903762043033) (lf 136903762043033)) (node (lf 14093884496544902529086) (lf 6789194534027151147028) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 172037) (lf 3244337) (lf 8191147090228696973344) (lf 172037)) (node (lf 3825541159) (lf 16107044948) (lf 3825541159) (lf 3825541159)) (node (lf 855787295642878112) (lf 138552156127308) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 15101272225) (lf 124809335046180) (lf 15101272225) (lf 15101272225))) (node (node (lf 13758472331) (lf 3375457) (lf 990906279042613296) (lf 13758472331)) (node (lf 97318524510351) (lf 138550008643628) (lf 97318524510351) (lf 97318524510351)) (node (lf 14698504331) (lf 9371927891819419615318) (lf 14698504331) (lf 14698504331)) (node (lf 7584194637) (lf 124809335259198) (lf 7584194637) (lf 7584194637))) (node (node (lf 810731505810817156) (lf 94564711235589) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101716973740197) (lf 98962758025268) (lf 101716973740197) (lf 101716973740197)) (node (lf 48933972369477) (lf 1022431474018287628) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121131093) (lf 8191327223218675843084) (lf 8121131093) (lf 8121131093))) (node (node (lf 12684796045) (lf 136350985551916) (lf 12684796045) (lf 12684796045)) (node (lf 94905178124558541550665770) (lf 1144014369366769718) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 121510733439131) (lf 1022431474689376278) (lf 121510733439131) (lf 121510733439131)) (node (lf 1974497) (lf 6125039690877872898070) (lf 1974497) (lf 1974497)))) (node (node (node (lf 139271) (lf 3522875) (lf 8191210140623480274976) (lf 139271)) (node (lf 3959791659) (lf 139652607492186) (lf 3959791659) (lf 3959791659)) (node (lf 918844288368394372) (lf 1008923970718318670) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108203214782563297027211302) (lf 846773493613166640) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 95667109314694) (lf 3506539) (lf 7674701321951836094524) (lf 95667109314694)) (node (lf 62125695688749) (lf 9371765740242601426990) (lf 62125695688749) (lf 62125695688749)) (node (lf 121509793800333) (lf 1135030266030194778) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523735143) (lf 1130525565549002822) (lf 8523735143) (lf 8523735143))) (node (node (lf 5972893719) (lf 102261292744711) (lf 5972893719) (lf 5972893719)) (node (lf 34638441930775) (lf 9150566944242804670516) (lf 34638441930775) (lf 34638441930775)) (node (lf 103367511432038939215151126) (lf 1022421578547707918) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523800631) (lf 990888684574605326) (lf 8523800631) (lf 8523800631))) (node (node (lf 1297089471455625232) (lf 12080283700) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 173726931304492) (lf 1080966172667183162) (lf 173726931304492) (lf 173726931304492)) (node (lf 16980386013) (lf 1022420479841370138) (lf 16980386013) (lf 16980386013)) (node (lf 3195149) (lf 7674638250666331865110) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1646725) (lf 3227975) (lf 7010591500505180471332) (lf 1646725)) (node (lf 33538393350181) (lf 139654083887216) (lf 33538393350181) (lf 33538393350181)) (node (lf 963880284776317062) (lf 1080990361923141710) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8121098281) (lf 1022425979412856888) (lf 8121098281) (lf 8121098281))) (node (node (lf 10805715085) (lf 3473785) (lf 990900782826569796) (lf 10805715085)) (node (lf 11879686289) (lf 1080959575597416494) (lf 11879686289) (lf 11879686289)) (node (lf 62127843434569) (lf 1080990361923141732) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175194289) (lf 7674485122781442850828) (lf 16175194289) (lf 16175194289))) (node (node (lf 14564139161) (lf 117656804573268) (lf 14564139161) (lf 14564139161)) (node (lf 135802505322647) (lf 9372026952319524274228) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076798002144061571222) (lf 1130500273425743892) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130745) (lf 7969669061156398088212) (lf 16712130745) (lf 16712130745))) (node (node (lf 88253503491431971867082756) (lf 112162668904506) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12685058221) (lf 1144016568390025274) (lf 12685058221) (lf 12685058221)) (node (lf 1144037465621479638) (lf 1022408385615937568) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3211543) (lf 8191246163922941165590) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1138823) (lf 3162407) (lf 990882088712699936) (lf 1138823)) (node (lf 100617059360931) (lf 14630469710) (lf 100617059360931) (lf 100617059360931)) (node (lf 1564857) (lf 9150548943038434689100) (lf 1564857) (lf 1564857)) (node (lf 123710025179297) (lf 138003474546720) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 13624270987) (lf 3178841) (lf 990896382766727206) (lf 13624270987)) (node (lf 8707709974640019669132) (lf 1080958476085788716) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14564335817) (lf 1117019159478976596) (lf 14564335817) (lf 14564335817)) (node (lf 1941675) (lf 972880880249536572) (lf 1941675) (lf 1941675))) (node (node (lf 12013756563) (lf 15436144742) (lf 12013756563) (lf 12013756563)) (node (lf 12550824083) (lf 8486322028001467220020) (lf 12550824083) (lf 12550824083)) (node (lf 8855446076609772716176) (lf 1022405085738827788) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2023651) (lf 990888684440387596) (lf 2023651) (lf 2023651))) (node (node (lf 10403094669) (lf 131948912345095) (lf 10403094669) (lf 10403094669)) (node (lf 16711622839) (lf 8486466144289054965814) (lf 16711622839) (lf 16711622839)) (node (lf 1117012018962432152) (lf 1130491477466808342) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 17114587327) (lf 7674674278363839266836) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 1220741) (lf 3424565) (lf 990893083829141536) (lf 1220741)) (node (lf 335909) (lf 119861129461846) (lf 335909) (lf 335909)) (node (lf 14161584323) (lf 1135033563625603148) (lf 14161584323) (lf 14161584323)) (node (lf 827491) (lf 1022418281623388198) (lf 827491) (lf 827491))) (node (node (lf 13758734477) (lf 3375461) (lf 7010609525898806263864) (lf 13758734477)) (node (lf 131403519221903) (lf 1135039059036340268) (lf 131403519221903) (lf 131403519221903)) (node (lf 12249124497688531386436) (lf 1080981565830103126) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7315497005) (lf 1022425980218163268) (lf 7315497005) (lf 7315497005))) (node (node (lf 84023517546404981246148614) (lf 1080958476085460999) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103916265447573) (lf 138550545334324) (lf 103916265447573) (lf 103916265447573)) (node (lf 12544308436063486623812) (lf 1022439170599796748) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7852433461) (lf 7305586271203111387150) (lf 7852433461) (lf 7852433461))) (node (node (lf 846764701211852940) (lf 100067235512366) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 94905178124557991190806554) (lf 1135039059707428918) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 120410684874907) (lf 124809334931478) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227907) (lf 7305631311597431685142) (lf 3227907) (lf 3227907)))) (node (node (node (lf 204817) (lf 3277117) (lf 8191237162221244547104) (lf 204817)) (node (lf 11745468587) (lf 16913268832) (lf 11745468587) (lf 11745468587)) (node (lf 1630279) (lf 119853479051342) (lf 1630279) (lf 1630279)) (node (lf 1071983720075411622) (lf 1022425978875985968) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 3288473615) (lf 3441009) (lf 8191291220809935880252) (lf 3288473615)) (node (lf 62125695672337) (lf 8855274920576303972398) (lf 62125695672337) (lf 62125695672337)) (node (lf 8707854109071898132620) (lf 1144034160576069722) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449731119) (lf 138003474939984) (lf 7449731119) (lf 7449731119))) (node (node (lf 3825475609) (lf 963882479503720524) (lf 3825475609) (lf 3825475609)) (node (lf 65425170161703) (lf 8855446060660679245876) (lf 65425170161703) (lf 65425170161703)) (node (lf 122610110881991) (lf 1130517865209397262) (lf 122610110881991) (lf 122610110881991)) (node (lf 16712130775) (lf 7674692289463813898254) (lf 16712130775) (lf 16712130775))) (node (node (lf 2617548835) (lf 136351522422836) (lf 2617548835) (lf 2617548835)) (node (lf 1548475) (lf 8855401027962940342330) (lf 1548475) (lf 1548475)) (node (lf 53332690034775) (lf 1022425977399590938) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326221) (lf 7674674279463350894614) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1384601) (lf 3375437) (lf 7010609514903689986084) (lf 1384601)) (node (lf 90673421238059478307651620) (lf 1135002775152082988) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1646665) (lf 1144050653250650190) (lf 1646665) (lf 1646665)) (node (lf 909421) (lf 1022435875017654328) (lf 909421) (lf 909421))) (node (node (lf 14027071633) (lf 3359103) (lf 8191327254005001420868) (lf 14027071633)) (node (lf 8855234388183685070992) (lf 981880382990008366) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 62128917192781) (lf 1117024657037197412) (lf 62128917192781) (lf 62128917192781)) (node (lf 16174948529) (lf 8191020978444014092300) (lf 16174948529) (lf 16174948529))) (node (node (lf 1270046982567772170) (lf 136347495596039) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 9076626847213796245654) (lf 8043618185729653817398) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777753) (lf 1130506870495608852) (lf 1777753) (lf 1777753)) (node (lf 1121531563521802424) (lf 6789122476433113088020) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 99517413499043) (lf 126456320278586) (lf 99517413499043) (lf 99517413499043)) (node (lf 1564735) (lf 9372062984415078187066) (lf 1564735) (lf 1564735)) (node (lf 139653010940118) (lf 1022418281220735008) (lf 139653010940118) (lf 139653010940118)) (node (lf 3326231) (lf 6936696432321592819738) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1204363) (lf 3309863) (lf 7305658338692754096160) (lf 1204363)) (node (lf 6715398561535624495238) (lf 16107044942) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1548473) (lf 9150566957436944203852) (lf 1548473) (lf 1548473)) (node (lf 123709890961617) (lf 1022413883442593828) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1155085) (lf 3293529) (lf 7010609521500759752752) (lf 1155085)) (node (lf 26941189349391) (lf 9150548925446248644652) (lf 26941189349391) (lf 26941189349391)) (node (lf 5167996939) (lf 138554572144724) (lf 5167996939) (lf 5167996939)) (node (lf 1958059) (lf 138003474776124) (lf 1958059) (lf 1958059))) (node (node (lf 46732801122323) (lf 16644087928) (lf 46732801122323) (lf 46732801122323)) (node (lf 33538930286629) (lf 8855274923874838855732) (lf 33538930286629) (lf 33538930286629)) (node (lf 5704933443) (lf 1022413881831981068) (lf 5704933443) (lf 5704933443)) (node (lf 2056403) (lf 7010609501709550452748) (lf 2056403) (lf 2056403))) (node (node (lf 14832328845) (lf 16912252933) (lf 14832328845) (lf 14832328845)) (node (lf 16711622837) (lf 8855419040162426601526) (lf 16711622837) (lf 16711622837)) (node (lf 50033349713947) (lf 1130500273559961622) (lf 50033349713947) (lf 50033349713947)) (node (lf 17114734817) (lf 7674692292762348781588) (lf 17114734817) (lf 17114734817)))) (node (node (node (lf 122887) (lf 3227961) (lf 7969840204539308245024) (lf 122887)) (node (lf 11342766245) (lf 136353804124246) (lf 11342766245) (lf 11342766245)) (node (lf 1613893) (lf 1135043459230400588) (lf 1613893) (lf 1613893)) (node (lf 1892579) (lf 1022424878693253158) (lf 1892579) (lf 1892579))) (node (node (lf 9961448974183116652550) (lf 3424615) (lf 7674701319752812838968) (lf 9961448974183116652550)) (node (lf 7010555477762724118670) (lf 810743597149618222) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12249124497688531337228) (lf 8855473100950141190230) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16980484269) (lf 124809335308356) (lf 16980484269) (lf 16980484269))) (node (node (lf 963853893275631750) (lf 819754097288069172) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9002857885867424759972) (lf 1080962874132299828) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 1022405085873045518) (lf 1761367) (lf 1761367)) (node (lf 138555110105268) (lf 7674566188674247294990) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 990895282450497676) (lf 119858445107246) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 9224227824150620029082) (lf 918836585276473402) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224362949183415074970) (lf 1022405086678351898) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3383707) (lf 8191075027137100775446) (lf 3383707) (lf 3383707)))) (node (node (node (lf 598041) (lf 3547567) (lf 8191291205416773091360) (lf 598041)) (node (lf 11745452195) (lf 16643981412) (lf 11745452195) (lf 11745452195)) (node (lf 98531217785703672605851654) (lf 1144034160575987790) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121016421) (lf 1022435874480783408) (lf 8121016421) (lf 8121016421))) (node (node (lf 5435957261) (lf 3391859) (lf 7674728344649111994430) (lf 5435957261)) (node (lf 11216124826914660876304) (lf 1135019267960963118) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 44535523106831) (lf 9372026973210245202010) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114718439) (lf 138003475005528) (lf 17114718439) (lf 17114718439))) (node (node (lf 10805780631) (lf 138552156397644) (lf 10805780631) (lf 10805780631)) (node (lf 101717107957911) (lf 1080962874132430900) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415255) (lf 1022399588717477908) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577781975) (lf 8191210130727875624974) (lf 16577781975) (lf 16577781975))) (node (node (lf 11476967587) (lf 112162400469046) (lf 11476967587) (lf 11476967587)) (node (lf 12685107373) (lf 8855419042361449857082) (lf 12685107373) (lf 12685107373)) (node (lf 69825498701911) (lf 1022435873004388378) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260687) (lf 7010609507207108591638) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1138699) (lf 3178833) (lf 7674701308757696561188) (lf 1138699)) (node (lf 103915728511141) (lf 8855247897879028072492) (lf 103915728511141) (lf 103915728511141)) (node (lf 598087) (lf 138552827101268) (lf 598087) (lf 598087)) (node (lf 909411) (lf 1022439173552586808) (lf 909411) (lf 909411))) (node (node (lf 1543675923) (lf 3473791) (lf 990910679236673616) (lf 1543675923)) (node (lf 3557187619) (lf 9371954891426951331886) (lf 3557187619) (lf 3557187619)) (node (lf 101553901283135817486237712) (lf 139654889193572) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974947) (lf 6051252709085342334988) (lf 974947) (lf 974947))) (node (node (lf 12550627475) (lf 1035945571099918422) (lf 12550627475) (lf 12550627475)) (node (lf 31339772813353) (lf 8043699250522946633782) (lf 31339772813353) (lf 31339772813353)) (node (lf 66526963769429) (lf 1022425976996937748) (lf 66526963769429) (lf 66526963769429)) (node (lf 2072827) (lf 7969714097152671875092) (lf 2072827) (lf 2072827))) (node (node (lf 810740302977712260) (lf 139650460008506) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 69823216672815) (lf 112156897558604) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332690018337) (lf 1130506871300915232) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277083) (lf 8191093043734633545754) (lf 3277083) (lf 3277083)))))))
set_option maxRecDepth 524288 in
private def p30893 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x114601d845088ab00ec22a43bd8f0a0ef21dfc785077d0f063c283c087871e141e147898efe1e22915c0472455006e01c801aa37f1e0c8df51a78096469a3d9c7b3002548e60648095246f025c355523580c2048c3f187c2887711cc320843b0e5148ce351826704ca1ca4918c5270a5200aa917c6a3245d47f60aa803323f948be350809d233948b60e081bb011a02e2915c0ed245110e621c8470a453025c0655227808e012c16152178c7e087490b5225944617a452052238d6a07b413b4cc38e961d346615085a10a191c87c4c6398c6333e2f085db18b9318e63185e7199d488624884950879438680c8f83064640e200dc067003607fa7afcf5f21ce137c870521f85e20a6290ec15322e9486e41c882791b6209a90cc4a1221d485e3aa920c90fb236c43e50cd8c8e433290ac5e50f1947f629a91fca4270c6439452118efa09441fc83ae917722ec46d8838909720a442548e191da146447051f9a3f20182907c06123f202aa906c6d90ca9228e45188f9115e1812905c877096d482646d88ba8fb300fc47887d90181481e40381cc8f8b23943e28060a3b7476c03051dd80c247740f7520582c201f2158c2b10441480e44b87ed91e21fb23e7c7830f021f3a46fc8f511be1c22900c5350f8f1f1c03051ff838e47ae8f587f0a3fb162409288990fc723cc3f147cf8bde47f22b2c7cf0aca0b7a8fecc4f1d9d16262418588a3f347a43e14c65900a073a629c0ff0269313e3c091f90bc7178c2eb85d90bb6314a2f1cc4f18ca178c6594c4f8bca179c62751f98f061e048fc8cd123f731542f48ca6a3f31e0c3c08c4d18bf32bc2ee8c5e989b177c2f08c4ca3ef058c09e51f5838a45ae8b587ce8a17142c03e483b91da20ea8f9c73523e323b4470c8e10e1147be40091ed91e21f6244dc1c7113647ae4728804910322048f4c8f30f9d479e1a99174a3cb05b407a807ca3c703dc03e51e18f9e23cc3f751df8bb632a28eec80f0f851f1e3e3812511a21f9a8edc7c511ca220a408c8e510214766076807ca3af05bc03e51d585ea0bcc03e51d385ca474636e82c4a39f05340ad854ea39b46fc2df86ab0a5a14ac12e82590055472e0c981a12099129e18b8315094d47263be83fb11651eee3dd88a2912723b4449485f81f201f2427c85f109d230646d88c0a30b1df41fd9184a38f148c2eb85a0a38b467435551b587ae061c8da51c387ae46d28e0c74b0d9e1e328dfc6a10e4616fa8d1c0eb01950dee2b3837aa21b1e1488583c3221a0c5418b91a282ef05dc40087f991e21fe28dec80722e345c4030510b8f0a1aa41328267221546ee402883f91ca20fa421c8ad108546e6291854ea36f1b243c648cd919a1a328d0c7850e4e0c5418b91a10b8146d63c28261080a0f028d9c2610d5546be36091aea363096c1ef91af816e0a528d6c8f911451e4e3bc8792a3571b4c3c948b38e9e1e423dec7bd116545ce0309173071546a608881448f7f1b243a7878c8b2b174426b45918b2201e42ca457391461efc46986ea8adb15cc38c856c8f1f1b543bc874f07fe1e3a327c6390c9d469e31f864304414446888878c91571ef445551a591ea22928d1c4af234312b401544a78956129c015519f8f1a144e28988a4917f22fc47e519d8c82190c015519b8e9a17a43c6487991b621e28ccc23d046e41ba8cbc8f711a5465636491938ef21e3a8c8c2cf0dd5463e1ba87270ae922fe47688bea31b093416782a89197232c346517f8f2a45fc154518b8d1a22a446d88cca3130bc41485187816e0a5a8c2c303075d0a7e33e868b0dd60a7c273518384a20c0c1db51818a3615323c6c7790f1921de45188f910ed20a646d8828a2ff20a446d88fea2fb087c3708222a2f7042409751798096087c3709140a2ef1d641cb8776a2eb0e240309173908245c646887c6a2df10d42384347807208fc0ee81fe867b0cf43898346a2db1f8c8b5c8f3100505f629285ba82f705f4004817aa2d3036c0e2410d821e0434394516786120ef28b2c13d0ec604fa8b1c30706e9441e3b09106a2c3123c288515f8e361c9c2b5515d8aa21564394515b847608f481151598c7e1944355515783ba07f2823c47f208d45468a886ab0f0606328aac241047e0a42828c47f090a41428a9c48d091e13428a8c78504b61aaa8a7c04b048601f28a6c239070d452e2da86aaa29312a4355456591e620b22b0c5650ac21ca28a3c48f0a2945160c781930689450e0d181a90689203e479880ea28308fc02581dd044544fe158913d809609041124001801a000c000806108ba1f04435c8f110d544ee1d183a500f944e643d868d0f7a233a89bc51b0af2153289ac7570b1a15aa899c5250f0617042568470908b23e442251318ef20c0c3a783b722361e3a897d11d0c091eee47c88ae8a271eec47d450d8a1a01d4289512d89d6126c25d5109a2121702895c4eb0c1144a63c2825b07aa0f021f5c6bf07d60a5288cc6370e6a1ad488c512786120d12892c783095216fa891c7790da612843c687010b4144863bf86bd09521e2438885bea23f0e7c1a0511d91ee22ba88dc8fb108f23d4423511983da192288bc4eb0c0944562bf83810ed5444e3ec88f110fd444634688fb119723d4465510f8ef614742d048f791f223da886c5bf0e4e0f0a885c5bf221314ac296802aa20f18fc370821d0cb5) (ReplayFast.packedGroup 6 0x1de467052ff9d4a17f474a52fd820a04ca97dc0d701aa40a297cc08701814bde07180d91e793e1e017803300623e1a723cec90c9a391a33ac7c310b619d297ac8ad11f94bce0eb81eea5e30a040fe51df88a21342658ccbd23be32c2977c03b006a1352976c793223a1822975c25b07814ba638983c2a5a30c3c96852e782be050a972c0e901994b8e09192e18fc61fba96fc2cb013e0a5296ec6d50f294b6e11b9170a5b30f6496bc30f08060efa96ac6b325694b4e3e987e6a5a3102c13083c4897b127425e52cda2e24b32967c7430f214b3644e85849103037c2818881014d4b2e088813e91db1b5447652c9861e100c1de52c787aa4a12962c74523e14b0e1888220a5830c1c1c8833ea57f095c14a52bd84ae0b1295dc0db01554ae60f68328a56f14742d152b5888e1922959cb2909d62cca958c3db25494abe184923322cd0ee61dc8728905f20bc41f838aa55b48cc1e152ab8d0e1682954c08b00552c1e36a8b06a4eb101493a454f8af6153a953c15d02794a9618483bea547099c1e0527584c249d2950c381115a1daa94fc0b70d824a7612b82e105294a6e42a87e5024546f68de81c4a53301ec03b859aa23f1cec88f52978d520a521d8c30307614a560b18142a38b062c0c483bb23894a4e1848340a4930f7c924529188321e62947c15f0279496628d9258a51b1f8c3e0528b80e2166a944c4a924e14a1e35f83f50f114a1612d83bca50712a42e485bea503222c45691f10a720c743b5527f891208f48edd1db09fd49f62e88788a4f70254067527984b649d293bc1f70521170e25485c2a4eb0f4c8b35273880a4912938c6c1016e135a937c73723e1220e4378882a4db23dc2d086830f1949ae22b8652a4d322ac2d1526783c207ea932c18707ae4432931c43508dd49860889164a4bf46942d0525d8892496e42e8060a4b315ec2a6525791be23ea92ac8ab0e11494e2239130a4a3024c064524f822249360b0813ca49705bc2cd524984b60f0a923c2c5058e097c111524584c20ef2921c093019d49063e1883305b944c689888f2a47f23ec8d288f2a47b1ed43ed5239826e1fb43dc521f8126468a907c09301950ba617482e700f9233e24e88cea39b0bf41db51c78a6e463644788bca30f03b406651838afe18128bfc49d0b41170e2e185b8a2eb12842d0513385de0bb403e51318a6e448e44588a6a21f044409e51098f8620cc16f4c538bd614942dc48f984a20eda47ac15722e923ce24e910e91e300b490746d78f06473214fc6d7053d23b63bc917e91d7011c91c48e58f064422471c04d226523762f3912291b70fec89848d98082314a468c6bb243d0ac602582b0919f1dec8e348cd8d9a4632464c6c1230d23161fc918291671de445943b38efa0eca091c02f024507c601881f083e700c40f941ef806207ba225c033089511260198448889b00cc22640a7805a029a054c02d0151028e01680a2814b00b405240ab805a02aa09bc041026d04d602081348273010409c4133808204ca093c02f024d02fe01f80be818700fc06140c1807e0302062c03f01890836021820c841f010c107420b8086082a109c043042504a601781288423010c1084125805e049222fc04508bd1186022846088bb011422e4465808a1192231c04508c51e463bc8790911323d444447c991f21f220edc8f903b5224647c8890903b234440e481391a2204a3e9c8d10fa522d646888c49063234441847df91a21f7a438c8d110e11ede47287b690cb2394432481b91ca206a3f8c8e50fe11f9647287e490df23944374895916a2252447c8b5111d21ee45a887a918f236c46648b991b62362456c8ed11d520de4768836911723b4445486991da22e242ec85d10d1228642e88c8910b2174450487590ba2212431c85d10e9216e45688c690b322b442d4853915a2162419c8ad1065207e456881e902b22b440a47b591e61ed240bc8f310c5202e47988528ff723cc3fd47b391e21eca3e5c8f1102d1c2647187088f932374384468d919e1a320edc80b03b501863e580608f871f2403047c18f8601823dcc7c100c1004e3dc80128f6f1edc00947b58f6a004a91dc4470d661ccc25e809f052e07ac32448a591f623d445285a6a3571de48d543af8efa0eba1dbc77d076d0ec63be83b0876b1df41da47958ef21e522d3c77b0b4d16863bd85a08b471dec2d145a58ef61692324c6370c9110e60268438a453011c91452218c8248828fbc04923ed468e02391a2a41b18fc90651b18d8246c28e9c25723a545960249164a2f308fc8bc517d809645f28bdc03722f545be026916ea35301248d4519b8da6466a0bec78302f9459e3c29166a2af08fc8ab421f8096087a110c04b0441088e0258222844f012c1134473809a11ca23ac04d08e911c6026847088df013423747998f021e62112c04b044907f601c81fc8b7b1e0c2de45bb8f0616ea1e2c785078917063c185c08b731e0c2dc45bf8f0616fa890c5c7224107a632181e8887b190421e40cf808e033a32dc63f0cb504fe024813e828301240a04145809205120a1c0490285033602380cc8193011c06440cb808e032a05cc035017104be01b812e827b012409e46598c7e196232bc63f0cad195631f86548ca718fc32941fb807207ea101c039040507fe01c81fe840300e4100444f8076113a229c03b08a5)) (q (ReplayFast.packedGroup 6 0x214c1e854538d46518c39187250c7e190c387804b22aa088c1a3919d06820d9408d4da5a87218fc3218e511cce373c6ba8e89047603841238ce902a20404242831b02461f9c8b88043008238ec6d2944d86ca088a9abd4390e4a190c387837d02ae0d040ff801b068e01ec03b8229233a166c07e93571ca235d47448e3b1d3248060708485008648029abc15706fa50e4a338321289a4d5c6b680430916038488486e52896514aa33c3d110aa20fc3f2838b02461da46c3546581ce50caa31c039006a0a5aa30c151289e4a6e94d83d0a8bf45c43b488410715517606d945b8106028aa2cc6432621515e0b4859aa8ab039406b8d54a8a750e40ad944d0086514c6c18d6d091203943749108a8a70c8474487690a6a507a9abce771d320c846c34cc58c7e33149ab8cb8a8a30c9c59e544fa89e35d418f8d68a89f0c841918e24a89b38ec1908d6aa89718949b254499d26180c74c5447846e08c470e54458912121475c51dd83ae4772a21c7e510a950fea1f87c0a883036c0718d2ea6771f8c99d543f8fc604a2a1ec4cf08a550ee65f8cb90cc232daa1cc02f006635f2637cc6f1b1d50de19c8ce8a86b010c01f8d42a867022c06453f98dd24fe2a18c23b046238d29fdc49127f550bea168e111c3217f4706542da85a3b442ff8ed8a85b180c3008ee0a857361c3018d82a85305bc248859a98df18fc6c18d6d1ad61ba46bf84dd0c9a31baa13c10123f950969fb8802a8473b543748e60997f18fc65a8cc10cca32faa10cd790a6a3a9aa0fc63f193a3036647865d192d302e6088c0d0cbe302a901c1352406160aa0ec65f16cd506e8f680bea833036c04180a3282f45ac0e353e7a6e62002674c64327cd339673d87691db9338e6728ce30cca33a2672c65f0cc23392a0ac8451069504e6e48dc306463582a08c6471c09503e0a58134a81b01140208daca81703848844c7d8c7e31f432f8c7aa8131c5c391863f0c8211c42b854079c2a501676a86031db9500e70285351c2150062eb85a38a46168a9ffc64108a14ff642d87c2a7f718fc320855708e54fe615182daa7ef47a405153f5898a124c22753f386a636529f1c03727c54fc62498450a7df124c07984c90a2d263e71086471cd9263631f8989131a19744c7536581e64d929f6c3470581489e913919ca7d703cc28753e98bd228629f3c24703fd47ee3c585e323f54f966fb8deb06463592766cecd1dc215246dd53e3821602348ce53e181f214529efc185030200aa9eec6c90e86464a9edc68f0d2e0b129ecc1e506314f5e0b1855d0922165a9eac0f70a1d266e3b4864713354f4e0e6880327a31f8c09153cf907e31929e6c24304450dae8b2836b027945ee0ae917aa79707740fd4315862a09941de507d8d820a5a0c5c18b25453c8e791907d04e2428a9e4c76f0ee61ca29e3c6f7085d44360c385c92219468639391a0a78b1aa4132826711c94f0e3a79192a78312a42dc53bf848e080a9dec02503fd4eee3ef87fea773239c3b553b782be04fa885c7270b5216cc88583c4a76b228c8ba53b38f76460a9d8c5ed0f314ebe0b08142a343170425791a0a75b14942b552158e9a48529d5c5b322194ea63e28c64a74f0f6496453a5909e240c8c953a387c60cfa0bec5eb02f9170e2f585c2a743037416c80a323d220b29cfd1930d0a0eba298c837115a47c419585310ed54e763af8652a5eb4bd48c9539ba41222a29ccc87b11794e5e22d919b0bd223fc43e84e4a72b0c1c3945393849e0eba9c8c1dd043d4e3e38d833ea71b0c340958340a7170a6414a81f704ba00aa9c4c7190eed4e1e3ac839122c5465e8cb878ca70b061c9c1c52525054abe3c292aea70303540e24113822a044c394537f8dc20b029bed3730f714ce60b19338a6f714d407f812689b7136c34a84d2a6f30c5413283c2a6ef048c1c3935990861fa2224c479086604949ac8448a6eb05841218365074d4dce3f68132a6e300b406f87b8a6df1a5c35484d6a6db0ce4097536b90c61fda7f7c04500823fba419c6df0f310b6e3e1883305b54da6224885d0fad4d9e07c8516a6cb132c28b536381e614529b0c133001e082a9afd35902494d762e49288a6b71a3c34e84d6953f2a7c2bf857d15252a7e54c8579153d4d6642e87eaa6af1974660535580f601cc28a47d9810e1f629a9c47f0f894d46183930aa69f1d84370821d0ca94d3634a86a905214d2e1cd842ea6931afc9a3c73d0f110de626184cd0d550dc61bc871b06e14d160aa80ff0a9204da984c0e72611045e08b8728a68703fc092534183c207fa99fc61f0b254cf6097802708a14cee091800901454ce62ae813ea66f18ac2cd5335863604ba1afc36706be1ca21b5c36b0e514cce40a87d4a66320443e880a2a65f0404092532d8fde4cae3f18124a65303fc993c1250fc21fb446c532583e64c8e10787cb10194c8640a87e8a63f0d4c0eb820ea637020498d52e182464b8409a5047886a113a822c485208a11dc98e9046a637030498d87da8ffb04140bc81350fe21ff298ec43508a14c6e8f480a4a633022c07380caa62f1c9438b8376a62b1bfc3829313a326446c1d75311848a07fa987c341068a4c3612381fca6171d641b95309811602e2983c5250add4c1639987350e5a2d02869c5230a36322281fd0db21a6180481f53038bbe179466553018ef6) (ReplayFast.packedGroup 6 0x4e8e18393a2858f123c23842bf858e1a7c15f54f5a58e1afc3898788a9e7459c39e86970f1153963ac94e4a9e3240c3c954ef8b7a16fc29285f6a9db0c3c20192c689a74c7426954eb861e4912a74c0e9241d539e21686f8a9cb0e5c1ba50fb84a2236a7b3cf672202137c87d4d5f81fe357aa71c48108661374a4c534382924d0aa70d165022a1ca2a6fc567027d53760b083630279536e8b8889d0b0d536607193a8a9af47a4a5153fd8cbe0e2a08cd3fd0ce5045e08c8116a9ab020406980a484fb09f435554a188665282a69c4dd29415346019848122e1505ea0b80a4a99f124403e548d810e5232a66c02d01c652560a59494a99712c4a5154c9808a4ea2a63c86300c1531625880a4a98703b406554c18f2e17d2a5fc7710eda044aa5ec083294952ee3f48843071552e6311829982da166a147c28f0d2e0a62221c08100b647a43f180a508860492a5bc137296b4dac230532b8b0a4cac44c54b383620a529f3d3e7038952c6a4e8122a95f03a406554ad886a123422754ab8992143aa54c4950b25529e3fc8178a94b037c25980a4a947020c05254a188f611728ffc14b23fe04d2996c14d047a04cc1c488430fe9357e0a4932d1abd527e089813ea37707148dd8388a93b1f8c40181c4a937200c0e754998a961172496c109027d24ae496892b00f94d4e0229352a92f0374a4b4017802a005c03e533ba3d24ceaa4bc153047209cc190838926ee20f400493f6a6b34d640945495808246f29eac49727a94976267844e86770114219925c865f0cbc0ff4331825e0cc419d8728a927132422a409182a24cba047c08f01221aaaa48c49702c6156c2c9548f89c203029e5c23f2795523626f80c08f8f00bc3e340a7810212cc053534982c64b2a3ffc7ff0fa602921f8c3f126910ade21b8452855f0abc15b86aaa667152409a44c381e6130c04880b8815302a499992f2a91704041918122a91309c4053548782c6156c09f54858f86520e4218386a903207c107547f805207fa2b1c14b020a47fc09941158ac6045409f547d822247daa3dc22b03ae07ca994c149265151e628a850f0d721362a3bc1c722da0492931c48d24c551d63ba8590a8e70acc1108021019151c6019848322e151be04380bea2ab45541588375044551b669786031a6551ae75686031d51518e049919ca8c3377c3018dda90af1a8c42b544f872233a2a25c04900964c5a9dac51d2769479e6948e691c7a36a411e802d01b6055c8f354398c0639daa0fd44f1c42399c1938d70a6af03546aa4b1588ee512ca224857852e516414a45338dd2383225acd6502aa38421e7c7a50d7e1c3c1fa87890d46190413585d10b9e114c29983cf162a381425a81b1052a345c67b8e0d0dee143225ac53307ea2c546fe83cf0d7e1c3c3c485cf0b9617446b284b510ae0c6c19383211bd633a46fb44b58c82114c70286a30c7e09ac0b8819f052a345c1658cf71c1a1bdc9b38c3b096a125ca018c8d1c7719846454cf78966037c0554857962a0fd40db80ad0a6635946df81010d7e1c3c3c485d10c82114c7028dfd0e4a09ac3d383d11876215442b8e850fca20c41a2834102460a04a29841700ba015c6f98def1c020a8416c4b158d7e1c3c1fa87890d4606ac2168294879f14cc35f870f07ea1e24351826b0faa214c1e78cf7052e0a54a2c842d06362c5267bc19f035636fa1e7c7d10fca14cc35f870f07ea1e2467b81ab036237f46b28101079e37dc6e2c32102a6048a1e7cdfd0faa214c1358417079e0eb47004cf79b8a1f5442985331a2e10ac67b4dc58faa214c35f83f50d46027c14a842919ed35ae0a48d5f81fe04ca67bc6bf0d460fd414a829728b20c6c38787250a661e241358341034e2c561e88dfc8a671afc38783f50f12174432084530d46518c31f864304d6357c58a8297048a5164299819b067204ac67b8dcf1d1234947338033090a036ca2e8157047a1f443e28043007a38ec91782b3044133de35f83f50d462c5414b8d5f28b21c3c3c482450a660ce40cd831b0c7e190c13582e108320f44110885510ae20fc3e98d6b28ba37246e98cf71b8935ae6908d291a3a33de0ab8573847a0d341c345338e4a1c3c2148340896b30ec31f941f19e2334c6168cf70a661b1c24e85a5096612d42b94c3b8c7e35aca0f844718764a6e32e8c349ad7199432f8c33088e325258ac6bf0e1e0fd46af87890ba219042298725033e06c414092491ad62c52742c63f16ba2d843308b5e9ad71c3c39283450c7e190c135842905c20bb420c8221288e35ac7338dc91c42263c7348327075a2c726b5c151289e4a6c6b58e251d0a370a94dce3b1b8a3a1608094609ad74bcc4078811107a21541c383d1069a3a1258ac70f0e4a0d1431f864108a61c5c3218d691afa191c21482e105da10646b8822106e635e4a278d6b069a2c52900c11b2339369619392f29abf1afc38783f50f12174432084530b9e1a8ca31826b052a0a440cf80ad0362514c6af4d9382b205446c34d5fa6ae3694a188d930d32051c0ac814b02a2361c6af859b0b224f5c24b855b0df231ba6c9d4391b2635c46be8d6b1ada33a4242804301c20c6c3e2885507a1364ea1c8d9300f6019c03b8247233a166c7258e6d1c6e03f49008e769b27190c0ff831b28d64a6c08080ff1b2551ae024919d01fa4a6aa34c7e928cf))) (q (q (ReplayFast.packedGroup 6 0x1682af9d15706e157c6183838d06e557be47d8847272557b68f58138abd71a7c14a55e98b924f0210bc21706e5579e0c284af0b81575617886bb23a6095caea464f8d9e193aaf2c3e905c210ba96bc1870af70f5c96b454d8e8e15ec28d889324d61532af1c5c92a5d578612b82e126fd577e35688c6abbb06ec0e0808d031951ce1209472abb7090417b55d98e1e455c19f4b2d965a2c9aabcc3112af1575e98c82c2abab4c6414a55d388aa124c37c55d18d6657325abc5cb07e12cb65ab84ed1659573e2dc81a10b8117b629285ed0b814ec635485be8ebb1d749d855cd86fa111c397886911164ad40f58769067a047429e55cba47e1e42ae4c75f2559467e8cf88f2ab8f111c5aa55738d6655cc95a55c5915623caae1c5e7243157062e38788ab7f47c4955d1a5255556f636a9192ab7708fc11053e9a7d228e2adcd17b06e956de1a3828ea8f3144c8ba539f909223f49cf53158d124c52522ca59148a179c50c507d8dba41f2977c4950b3514b60c392b087b70f6c886425f8952172494191bf0a5614b412f86aa80df01bc01d803500d651e497755b589261152971c0ff02924b8aaa5d54b0ca54a161f09284a76713c42ec93b32b5d56ceab384d8871f0c1c096838f06811b7e36f8652a27344e4a7b55b1a2ba16423ddc7bb11e556be2ec9218ab5b0a3c0d8833ca4a71474929556d80c600aa81dc51b2ad93c0e781903d096640ea2a7c51b0a9d56ae25484d6ab53059c09755a790f212daad2c13b0a52046a962c6392589568e3b19232a8e351c440355a18d421ca2acfc30d0e5156763448705075d566e2c58757260d07a618881e9042e077c34e953cab33191c225559789124ea29c4c7112711565624487c4a843508475655938eaa194a25ec44709792076389871b0eed082e105881d0fe5564603d82208a631d24298558f893a12ea298c2fb0a61563653382091199562e2e2818702f95626019802d097d47be8f781c6a82f020c06d9416a5c74b8c09955878202048a9e9c10102a24f4aac2c02f006614eaac1c31103d1484e01380292425097e131825f005546368c68648897b14ec25e811d2b03027c0db46e7888e18dc24e86af10f2231c37384b6a5831cec960557f823a14e29b7c0b726de46baabed39909791c264478708aaf714943945579862600aaabbc7610cb1553e397954eaaeb08741b954918d7a524242cc8590fe955ce8c6853a826304c42ba55718cc233caab7c815002555b62bd8538aad7042c0975569a63245ec0dc45318e5e14c2ab3c6950d520a5aab2c18d021607022a7c7470a9d558e10c920ca2931ae48a4520d8ebe4832ab0c0f10171557635b88c6a78b07dc14b51a184c20f02680d3c523420f0a67cccf90cbe3402aacc733088e556428e955caabf482443c923aaabb12742d2555b8f9222daaacd39b0c91555e24a8450aaab1d5432a5553838203c491654eb881653aaaa8c5c502f9553e3a3857b0ed504662448118aa9b05a4097554b809a11b4015554984860882aa3d18b0b49551632e8d06aa87483c15f554182c604fa9bfc21d26fd54fe3308cf4aa7b0b048d182c8a2bf457c8fb8574aa774f148d083c4a4bf485429185e524be23ea9c7c70b271d49de12c9276aa731b8432a41e984be085c0f45537895216f2a9ac5c52a6754c49ef85bb0b7a14b4257802aaa6314ac25685b8aa5f12a405b86c109b154b61849248aa5712b425793df005604ac0dd5529867a549e9a6828f032e16faa92c25b05214c4636e825705ca1aec1608347052141f612b86bb0d55170e29285c28a171b0483e931105291426284850aa7270bf41e49392aa470b841788aee9c77199471d52ad8f0a4ab28e2c7852389546e24b949288870544221532b82aa4caa19dc479067502a611580a88663059c19854538d22514aa3bc15128ed4dde0a99376a4671e14919443b809a10ea9d2c74f274954462459510a3ff04148ff538182ae4e029cbc6d3272d4eae2d493aaa62b19fc98a51318a3a44c2929c73324a54f0e36493c2a3c701248f153a3871a4e8aa7ac3f529e9522e0a9948aa91b0364a46548981ba5222999c14f2665029e06c80a69b4b08ac6d2547381d651caa7ec15102494c6e069931aa6f7053c9bd41db8c7a076aa79c1632a3552461f994fca8370f74a79432f848e0cba496c15d12594f563099490a4bb125492e536d8c5a4f52979c22b25e5215e3488856a6a3059c9b652fb87224d42978c24525e14bde06c92faa53f039497b48d987d24a7a462c14911b10ac612082b090571df446242dd81ae0b74a0d882aa72308fc9c8531d891a4c72a82c49527fd20ce3ad88328873123c21c517983ba45e28b7c48d22dd455e01c9156a74b0fec9d29184861b0c34a825521895217242de551f8ec2196a1bdd107043a0dea8ebc24923ad547612281faaa37157c0a05519890e03943dc551780f601d414092f1004202e2a8ac041029e1f12061c1d703e1003600680c2a46f098c15e9236aa2703b49075511847a056c3e2548f8d761be2889c0eb24a11386069808109c21804a47911309f9543e8b59168aa1b1a3c34f8290906320c4403550b8eae15d2a84c09b01321aaaa83c4b129595416185802aaa0710d49fa550181da143aa7fc6b90d55478e0af91e2a9fb17449a354fb830605fc8ce54f981d623aaa7bc49b096d) (ReplayFast.packedGroup 6 0x14f44a186b30c6e14f40ec832b07f61d24181877d11fa20ec45691f106b62d4442a8c8886b71d241c0835b06b21dac32f8541040a336cab78cac9287333c8e4492f925e2bf447f882b09363172468c74903b214f446c892f11fa02dc19583030efa0d2449a8cd50c6e197c33291f119b6337486988d1195a4e4490649358a7a21260ec8849146524be8e495ef0bb62bf228fc7490ed61da4303860501c6122428f4855915a2152477c14f240523a6021804106b920ae31b86b3105523869ce846b27d522261fd8ae723251a2653685bd8f5e29422cfc4992bed14f6b0a81d983b21a24424852103b20cac1fd874906061a242ed91c911fa20ec2de88490a7a1e9c60786bd24fa1744a48870b167e0e042cf83590cbe2a5c1028a65016e196432a931d0d3a1362424c7490e5e094a2dec1d90d12176c8e488fb234a23fc43c83fb0e921274ae5917f0e0614f435985bd0f4e2a5c4158aef2a46095c1f58c47013e44b2415c77d0daa094446345bd83b2176c1fd87492b9651e43d38c468b3f1cb4181838103da4e4c1e49609109114f63d38c8c83b30764344859f0a7916ceb128bfa8b3f0fec9ee88fd115a167c3328749190616cc39791148b672d2ca488c1a8b3f4f7448087bd09ee1994641857f0b66181229ec68903b21d24415872d0b7a15fc29e892f07021dac47388f70f4e167a2dec1d90b7914f6359868903b20cac3a4857f0a621e9c47088fd0b3d14c622386b30e5a1d241c085310ed623bc474920911124ad4193853c925f1e9c5a6949118392386456872d190a2d3442ac57f2b9a1daa415c1d9148d1a263d48a508b7b1e9c64245b38bc2315a2cfc3fb18b1147e1c2838323790ec6381859f0efa093c35888c684a70c0c3be85db0a3a57ea0ecc32b0e921ea42e581d90b8e448425485b302e257dc128824f076229441298a9511b2199457643b1865607642e385d5239223f445687490b9644842d984a92bee093c12895c10e5652443d387a914a2236c2bf876b070229fc46c8ac083b31ea40ec8a51076205c428f85218cca28b228fc5cb237e0fec9ee88fd115a29443bf832b0e921d94181877d06921cbc2bf86650ed60df41c089d30e7a2d5c1f9938d0d2a16fc2de85190e4e14948f895b1067e05146d9915706a639121d8c3fb27ba23ec42388fd1076172c195874906060edc415824f04a62a5435f8b570cca1e24b138aed0e160e041ac8e3b040a54e2129c30307f64f7447d8847076e093c12982550d120ec441588fd115a20ec3a4877d0e5e15fc33291f10ed6148428f866f0cc20e041e88855103608341ae80410f6e24bc5ab894283b31e9c0ec8a2e91b71e9c51741d98f521e9c52885cb0efe0cac1fd87490eca0c0c3be872f0afe07640b891bf11b61a542df85bd0e22146439385d52b62472447e962923e20474755841b0375236e2bf872f0b960cac1fd874907e61e2438885bb0baa472447e88ad0ed60e0459941d98afe1cbc2e583fb0e920c0c3be8b290d2a1afc46d8685049e464c49b8a87155a24d447e92a103b1236e1fd83030efa0edc46d95f7109219fc4704b298afe1cbc2e5832b07f61d241f9961104961a14345824f232623fc47e920910f222b43b5838116be2ca491d8a7eac230fec18183b7109e240cb08562991161cbc2bf8538ac4f199459e561187f658448c9562389e213dc5ff4b2589ee2c92599d62316522cccb148900952b199454a54798da65884a3c962711fd48fe91f8794a8f358842f39478ac572a3c9c98b36ac4f1c0cafc53a586060edc415824f14ed4e7e12b829086574e941e383fb06061d249cf883b106e4c4c1f696272c5e0e04398832b06520d6c1ac82312c561fa49a1562b83ae58aab19c57d0c094e961e383ed2c4e4e92b18c48b0f8958be1f283e915054e9612793a50da6312a093d28d024d58b62ed917eac57207c40a820d0cbe07c2b14c7bd222f178488b562787ca0fb41e3853107d20f1c541824f274a1b4c59b56258bc213c43025623a7ba464c3698b32ac3f093cb0f56218da6179c3ca4ae78daa2b9ab0fc6c9274955be3af953883b318dc39788ff11fa23ec90491f1108e4b54290851f076e19b40ec81ef04aa55ba573c6d315cd5876085954cac371d7c36c846b0ca531668c986d318b158660b890faac2b5854528561788520a42b0ac7af2c2729b43328a60ac231b4c50f50fb8daa43eab07c0af0956135ab06c15d0281111622293a8ac1716d48e2539d8dc24e72b02c303076d56b625485c929dd006600c9604aa5356b4a945609906e0ca2037c6b900dd581e2e59264a0771cbc81d535b8d1e4d6c26c84930a295816032812ea4fb1af493e560380e20bda0c4c31703120efab00c34f219557be1ff95bca763061c9d883c0a62b57bc9ee45c78952171cae087110b7114c61c083fb06061d0c3be939f262a14c2afbc3fb060616e42df85d502e257dc3c855ff849e4e92653c51d0a36329aafec49b24d613920e5c3e5068107260e48057039557ee8e495bf11fa19fc8f855f98efa093caaec49b2ab957de88d83b6abeb1d0c8db52af8e7a0f7495752158d924852adfc77b0f1a23f4adf88faab831af4ae0541585fa093c0f683b5282a0cb29a3c6d90ec21532989c3fd0daa09449894a51abea199452843f387e64d1aafaca570f4e294a453d1f1114e1682891c5392246)) (q (ReplayFast.packedGroup 6 0x1bc3a1873d23821e3436a8a6913d62d8c4e34c478bc2288261ec3fd0f252b6656683fb15b1167e22386b30b3d308628e84470a75307686690768b3f13ac2cf435d888e55f4468413186ba115c0984c198cba299a609c579198d23ce3568447093a23cc27b920a84a71d3c1294c0f8d921e4a606c101180b0544a5844bd8a3a12f2474c6dd11d12d8e1c684070e261c2caba4b5f8c0e18140ab80e329092d462ad859096671b4c2f3878c96571cf45304b29938e0b3c4d8473b8e761cf45384ae98d961b345744b0d991a327432f8c94960738ec6064afd8cc2197467d4af587da49f2578d5f509ee44ba577c8f327362342576c49108e52b7e3ab87768f2322c445791a511ee58b4380879095871e842fa4ac1847a4ea255bc5df0e9a46da557c23d02ae46f2556c7430f19237e17d873711bd2a863a78a9b8bb6467a54ac23b23792a3e11591dc95131fc440d9360950f020405f4a83828604f43ab811294ff125401d804701d6475a093c1550202049a4cfc77b119e148c92a4961825e06da4afd1f928b9250e24e88c6926b1c94aec492f890a5662474c7832291238620395e091a31ccc96a464f8e96193a444c5eb2b350cbe0f0832e90ab010c9be48518e624a02424c0730a2d1fe6170939e8eb705443e345318d6614c237ec4970a1d1b7e3ad86de8d6f0f2455d4679882e0cfa29ec0790a7919de28e851b195d15061fc89c2875f0ebc3cd87a12c2514c62238540875f14c41d7407180e2143a298c7a70a61182e03a928a8b3f126c89c454189d653da298c06f0a621994531453d80e21442298c06f14dd147e1fc8ac2893f021c3fe446b94d219845364437a35a56bc63c43d1860648421d7c06f14e90e163328cd6870719945b2435981fe4b82195c251075d0b9617286f883b315f463f406f8a7a212403781d91499041e381917e80df07643a4806f11120e0c1ac86b5049e0fec0ec810700de23ec42393a502e21df418188fd0e5a1d2431b91f10a324a0c47f853d06560e141e88a10870b147c602435987f60764083806f11f6211c9d281710efa0c0c47e83830e5a1d2431b91f10a324a0c21b426389e2464210ac4f10dd5031e27b86af0dd501be0ec83fb0e92250c3be830311fa0e0c31b87490e5a47c428c88ff0f0614f42fd83850dba0bac06385c909524a0cafb806f030a060412592272291031e47f83030e920fec47e883b07061df431b872d23e20e1445681070a7a076419580c70cfa093c54482151506215454d42158e5a1d241c083590ed6197c102857d156a483455040c791fe23ec42383830efa0c0c47e86370e921cb48f884370d6a0fec9c983b702e20e1436e88ad020e14f40ec832b0cbe14c44af8961182630dc595857f0a361dac60c837d273a558cab7875f180a11ac8ab82150da60cf4463849f025604b40d884992a9601f413180c7013914c61c186b507f623ec423877d11fa18dc3a488ff020e14f40ec832b07a2147e396962b10aa312a21bc7490e5a041c29e81d906562a243598a9b0afe21542988a82870b146408381d90e920e142e484a92bee093c3328ab6870b041c0ec877d0cca2adc1278436870723ec42381070a7a17ec0ec83fb0f160c0c1c185c9095253bc0b8851f076d0e0e0ec8541070a0e0c617438591fa22b4445853d03b20cac3a487110a321c9c648872f0afe14e43b5811d06fa0e041a089d887070cac29e830307f623ec42383b702e207643a483830ff224043de88fd111623fc43c877d0b3e3244397857f23e214e43058679023a070cac084ba87070c0c1fd88fb108e0edc0b8874911fa20ec47489010f7a22b447f8879020e14f40ec877d0dfa1fe42cf86b70cee562425d84b7090a32442bf876b0c160e141c180db23791fe62758c6c8d6f1c0c48087bd11fe167c46386b7153615fc30285e1151d167e24c849b0b821754302857f1895150608381d90a3f093c557449f8efa1464381859f118d10de3818ab7187a31cc1e8c6d32ab90d6e2f0912a820f0764468835b0f0614f42fd832b0e92041c2e480b70d8212a4a97928909264ffc22884372bee092c8d786ab05e20bbc9ad41078e92076429e835b11c2222447f88fd115a24043de830307f620ec4748541125e1674135832b0efa0d2449a931321f60f44428851f0c6e197c8f88519020e15fc332851b0ed60df4ae88c37187a3064178920d272254a2083c1070ff2304c415849f02f1147e4cf8c910afe147c2f08c6c926b2c0c5788adf0d6621522cfc68b0b3d15063a481d90a7a222447e88ad10760fec181838106b21dac102857f0afa15041048c99192231fc9068665193d15065818af50cca197c2a0492f83b22762470c1d907f61d244a188e1070214f40ec83fb0e920c0c47e883b115a0d643b582050afe15f4648865f18fe55bc64c48e183b20fec3a4892f126a23844a1d1930da6288a470c63705c223641ad853d03b20cac3a483030efa23fc47e887923e22384359866510aa1acc17082570f06327c35d86dd052a027c32f948f193213a431f907d093212ea470c2570bf6304c332851b187a306432f86bb0dba523c61b88e1052924d60ec8a60925f0b8412b81d906562d8c3328b6d0d761b741488295068e575a1adc1d906b62346396872f19211506586920d16150d6e468853d03b21d2449a8cd5184224bc0ec88d11842) (ReplayFast.packedGroup 6 0x90c8d387df01ca036472982b31aa11f7e3ef93c106ca36ac0a4957b069200bc8b887f31ad51f7e12191a70536190c90087f30fbe08ec72982b31aa22a1c69592f1046e389a09bc7ef026e4806ac093c0826f00bc71f80432b3236ac0a482312b421f0409b95b11d7104de71f95991b560524118802f008656843e080ff2b6604dc69580dd01b64802ad9c7ef092e123c75e93331d6d56c607280e32403394c20ac4271c0904de01a8e3f2b3236ac0a48231005e010c3f795a10f82047438b87230e4a1c7431f870f026e3af4a04843b1d6e4d141aa8ea70826394c07080d71c0a3544023808b0322480209bce3f2b3236ac0a48231005e010c3f795a10f8205bc09b853f2b123b043098592826f03fc0a4813706aa3a9c20984151ca5568631f864108ee11fcacfc4711d6d566e0698a86882b038420a8e04ab3338fc2148e53045a010c017956d2b361f040709598ab370544accc42b1c09562629f863f0c82151c2a58ebd15da3adaac0c365069235ac6d5557d808608c43e0557b8086010471f83651b5555b623b93dd08fe558e2398eb6aabb1c94387827f0682516291ac0ff246955160d48e88a4071a843489203261154fe0a88122aa734df413580a29a0703540708d4495fb18fc5358afd1a0554be1cb93c0aa53197c32e8a6aaa4700bc8de551f81c20712a7bc6990d46011c02582c8a99f09c49d0546ba8d63802a47c63f0c86090411153f3a7e637daa42c0370c861904049810b0055520e04193a0a3930f94100514981aa39a673480be98e71c94321870f18e60cfc1a092f1239139a68f6880103891ade5fc86b716e538f63928c730e1e45226d4ce691c7a0d4c6d453f3a7e637baa3cd4111d89500ea018e08a8c7122c2448ed0a7eb19049fa54118c9a390aa01c64d1bdd4f76242848b1d794f0e713947b1c7d4f0631f864327994ee631f864108e14e9613982751c3d4e7e3238e2d0a6a35a29cdcd2b1a6614d46885281a8063592937c6471c5948469088e5e96471a8c39292808a3f147c5914b85970a31041d78bc29a0b34143d3926e8b2b1a843488594a6fb190c8c853619c56346c2598e26a6b737cc1378dfca3131a8c3489188a5d31a6434886f8a5c3349474484b31d254b5632093ff08a617348bf52b59a2e37cc1388dea80d7190c320806b2ad94a9e0fe833505294a8e1518deea54309048d3528b846a08e470f52898992113a239c63f0c82157423952839c3a191c71f5281a9f60f0a937cd0519fe18fc683865f0f56342a158c7170e4a18fc321837505624c5a936d4111bd54966a248dfc9a0b18fc5378d050f4a551467f525586464dda0e5c7250e1e072a25fc6a10d2212fa8dfc6430c8246fa91ec3231c5948ee1f181fca44f3b1475b84b31a5948466b685351ca5482e348870f035206ac3c4520383561342682c63f1a0946fe9ef91bea3bb175c66b4d05a3ba199432e8d04a3bb18fca9f8cfca3b31c5c39282b505660dca8e4c109245d09fe321827f232309140fe45338a6637ca8c2ce2f0c8e3afa8bfc6a10d221904249915f89ae114a4afce051a56375406d815112bd45269c680ad2339451e71486471d6d44e60889462a2570c84191907aa22b182c886c4970a2943f606d90fb82a20712528c4970a12166a45fc49723b1193e8e088bf0c9d086e5288a54805300a410d8470a1a71d0c2ed872f0b7a26f49dc50cd8b7a1daa755d1031ed2137c87e4e458a4a4f0271dc06500d2164a556c6d3155936ce03280690b2d33ae024804d0ae9337638d915e918348f4060483b8ec60c4439441318e9608243c783ff11fe23f4460883b0262193a66dc5fd2091335608492a6999f0134a674cc993d20ffc4e24cc79496176c5394cad87ae443264fc6bf0f11209e47d884711fa20dc47f882724121ad412782fd07921cd40f6918504ee0ca45af832d0c92121411d921c801b01843e288630fba003422f42a98da20aa21f0c6bf07c2096c9748788993b032492892a29933123c2394c9587b61e0c35084af2b3d17063c195a10b8132463a58794991b086ca8f484b8a3a49ba33dc6372bbd12fe05784d8897312fc33d84b887a30fec9e142a987f20f44104884b055132261ed9391043e090c19f467987b619e2642c08d0055320e3c1957a98f316f46758579199131ce1ed8039006e0d0a62fc5e318bd2fc630090e28e77199436f8cf88b3f18dc2cf43db8e760f6a595c3af13d52a3e5db83af17e11cee39d866516551cf60218a8e87b70f6c39e87a114d9317636095b298b303cc8a343db87b61cf453a4c5383be09a2625c4d1036a13523a3c74724b12f162e28c5288131024419468993fa0ff44e343db87b61cec595873d189617843328688970f2e1c0378bc498971cf45114b638bb62f125afc27901ba09da3fad4830fe926f68d6926c91db56bc289c513166519b61fe866c8b7b15fc52843db8e7a2cac39d83db0cca29b21edc73b07b616f2336c25111d90f6e39d874307b619b45af873b0e861cf43c686d516c50f6e5af873b0e860f6c3c6878f0da626f493a89f096c727f493a89c687b72d7c39d874316561cf439588fd11f622b48d28a330afe1dac492892913fa0f4cae88a11144656bc1ed8a4c96bf1cec3a1806f16c619b647e89010f7a22b439d8b2b0e7a0c6c3958a331246249c2bf876b0cd619b45af4b638e76)))) (q (q (q (ReplayFast.packedGroup 6 0x389caae83470402394c71f93170df20f3c1a986e9176d103e02080c11cda054c01787e7288a45c2036c3611d7203047368153005e012420784150fce257c0368d51007e1f044078a7b1c4e0c8ca4581231baa03f400781ef150e34ac13a95b11d112a1e3218641006a321253dc3611d72257c20780c11cda054c0368d51082a1f9c08e87250e1e29ec18d834102460404ad88dd494f7030408e955d1ca600fc7368153005e190c1a382011c7e09ac9fc406d86c23ae44af84150fce103c02480c11cda054c017864300da394c53d8e27007244e46ea810102460c6c190834704023a2471f826b051655f469591e90cd529ee20a87e700da394c1b08eb912be103c02480c11cda054c01783232916048c6ea8005001e44e43e08035101e34ac13881ee80db01240608e6d02a60474aae8e270646522c0918dd501fa44e4036911323b204f24afc0e501c6394c2168e04882b0d8475c8813082a039406c92011ca6354471f87df84821f4e15991a6882b0d8475c840f018239b40a9802f0e2e1a64348870f22e20114021803f1d6e38fc6a8841500f612448d38ebd0eee0acc3b48e530df21ba45354415805e0d8475c840f018239b40a99171008a4ee475b440f88ee121c23d95631d790d861b08dd5020203047368153082a0c6c09187e910860474392870f06860d0411e863f26ee0d248a08e3f0ae63a9c3e9840f1c091f4e1b08dd502020304736841506360474392870f0686054c09187e3100655744af441586c2375408080c11cda054c20a81230fc6200c3e98e050fbe257ea8f8e528fbf030408e955d06c237540808e6d02a6105409187e910861f9c409823d0c7e4ddc1c58349291e4f0c37b866528391f4e21687df1c4e0d846ea8101018239b40a9841502461f9c3e98e5312be34ac138866a92bf394c3ef8e2706c2375408080c11cda054c20a81230fd2210c11e8a8712be09bcaa2495f8c7e29ec4af8a7c950f1f7c351869103520a424afc0c11cda054c9fe47df86c2375408080c11cda054c20a81230fd2210c08e955d068e394c71f914d069a106c753466b81060374051441586c237540608e6d047a054c08e802f0c7e190c32083230642389c744955d03fe08041458e5300f609ac69580dd28b610543e8436186c2480c702436186c203543ef4361818239b40a981c5018239b440281931c4e19ac18d83608cd70304736811d2aba394c11c8153005e18fc321864103fe01ec20ad3532b3d0d860608e6d023a064c713955d1ca608e440288030fc6054c0178123000a03fc3e2956d1b55064e402883f1006203c3f18153005e08d419181230716001400787c50cd607ca060c4151ca6030470281512a3e201420a8e530476030470280e102a2257c01795a10f8904de04080a2818310547298361018204dc8f4819303223a24695827301ba028c04087dfaa26354220ac361026e1f8c32184151a5600d404692f1033a389c7448327032238140a8812301fa03fc8ce80491b55105609b91e9082a1f7c6a88081014609ac9be8a871c4d1f7e20a87df026e566471384271c0a054499d8a8784ea56ca20ac0db08291f7e18d8ce91c4e0c9cad9441d856a49421b0c41d1c0a04dc8f48dd506c234ac3ef84271ca51f7e06e8a8728b510766ea83611a5604dc8f4815128ba3694543841d1d110d866ea810112be04dc3f187df1c0a0544091831b19d2389cad0823706c1257e021957b278238fa3efc7df1ca6257caa28da5820204dc3f1812306360c9c6748e2692bf05ac06080f3006a04dc407815502923af46d58497229e478c71f82471c4e06a4744826f1b491f7e0608035020204dc3f182490fbe048c0aa81491d7a36ac24b91e28fbf190c9788e27064e55121b0cdd5020204dc3f18e0502a2048c18d8ce91c4e0c9c7448361083b107472943619c0a05446ea802f01c21f143ee93191aa251bc15182a51c7e3a9c1b093c0818304dc407802f0fbe38fc02192010182394c11695391c0a0544ac0829b05463544a3292432a721f7c71f80c11ca608b40219445005e34ac543895ea487030472987df1c7e00bc0218137101e480411695391c0a0544ac082a31aa20a6c92155cb8eea166aac0ceb90dd2511492055398182394c09b880f0fbe38fc90091e92a7234ac0d58ebeaa732a1ca2d8dd52407065475f4a878c8609ac138930d1c4d030609b880f0fbe38fc90091e9150e3544ac08d2b0102030470280a304d64df49018e2681832a1c6a895811a56020409b880f0fbe38fc9008043288a3ae48f4802f02a254e471394d504561f1440287dd018213ac0e35581883a190c9788e270fbe38fc09b880f0fc63a241938da504d656040468dd50202048c0a88414ab031a84348956109a2067c0d58dd51c0a54fe080953e950f04dc40787df1c7e48043f180472b32389c5438e0502a2560401a808b233a03f41428e892b830c9c09142858d421a4414281b509a24c22ac0c7df1c7e04dc40792012b32389c69595812b67107474455b183423afaaccc047049204dc8f48643007233a40fe92f1063609ac695933b28b605246ea91391b552a1e09b880f0fbe38fc7138a871a56480e9018e892b0309d46d25203835a3afa543c1a924062a1c74452019d72190c07280d901be038c7298d511a5638140d492f124063a247138a8784d636923efd4451d72) (ReplayFast.packedGroup 6 0x4ad453f8243289929fe6f792f3063645ea42ac5871b7e1f4470a8641287a114c68b84b1010652222cac41d2a0a3844706804700761c5c31f86430c821c3c3ef8def0b2a037c68b808b005604246ca84291bee1ddc158876906a62ec48b794028b2b05ac6f587df1bde1074a828e110b0e383424482370062011c01d86430c82165468b808b005603f40848d95029e21541aa83531c02105c6fb45959bde010c6df8e0d091237ac11b80310c82020c2ca87c123d21f4ea6284528b2b5414708815b085237da20ece0d091235943e98d1701be165420e815302aa37dc53f8e10883b05ac6f587df1bde010c11b8031007619043e091e9083a36fc69594a2883b1f7c6f780eb008e190c3208093227200ac6ca80fd10aa0d5420e8e008b2b38343e98d1701be3594244816b1bd608dc018804700761a6435186910a661be495a8293126e165489c8d950292190469588f08b2b24dc68b8d651b7e516c3e887c502aa1652597ce011bd61f7c6f780fd1aca1c8c3928d9502360d540ce93731bfa1f84ae047d38c82114c2678e148b2b541470843359bee1c5c38785770ed21ddc19a416b82d637dc11e8e3f1c1a122438b86430c821c3ca828e110eee056c3b4833525e24df468b826b08a64c7406f84b11c12011447843358d321a4429986f914d505ae71f8e0d0c8619041238ce9286e07f418d83351aca5414708815502d650f4017826b09121a8c3488d17052a037c99d957d0fa637ba0b5c6a124e235f2006c037001a165401b93ff092601eca82803702d61c5c34c86910e1e10ac3bb94e70c7e190c21281cb03fe507c572ce852a522d9c3328b6895c705241ac4ae186a64dda3ecc5e11489165631f916f1c12137c71f8e0c801b00dc31f800d0b2a45bc7044595806e19042ca8493189a113c2588ce3263634b22cac03715c218fc67185951afa12c40c8920b1bae31b4638848901b219743ec84fe8b2b35f4570848901b21652570c63f128345bc762400d806e36b47138e3f001a05ae0d181a71b49003671f84570d3202ec351863f1b06106c754800d02d6250407a8ae128f2390c16482a715c52b8601d914f291e12541a483651da236bc9a287ef23d2394a4a0cea901761a6435186910c7e1be472d82c5054a2b84571865d15c900367548d83005e11fc34c80bb007e1a8c739823d02a6250472d82c528aa0a9400692410cba2b824a0ce731b0600ec38b87250c7e1c3caae8e2b06860c8c5988b2f1282504432f8241166a1ddc24a91e49ca719042298ed50962133ca6a8d2e9c7f124c9ff4e278c8238342498c4d089e345c258931a9c0b0d949e04dad806e11ec6d68e1509d2541470880d9007e190422984b1099e345c0168081014a1f443eb951110ea37dc27f84290a6536b66d680369bab3b742a48db68a77146c29d4dad89d211ec06c86411b5a114c2cacda5032a06b40d39505096216549ff807b1c0a375498d8d109c0b1a8c392870f10ae46bc21383409bab00bc01f864303fa37546e78d251d32389404380a502aa08dc8fc4dd58e1e1c941a28b37064e4c6c68d4dad8d421c94321870f0356482c0d481a31d3a362c6be9271261e190c1008e2f1b570c9c59b4da58d421a44320915e9afb19042294d2b8962114a671c63f22dd1f663ec887e99330d3c9964c4d8c82124c9444a7b989a47ea4afcecd12be150c2a38dac92bf3b242a58db488e7057c965440f80920444543406d892211ca01bcebf006e01b46be81a71c0a103c0ac86211d79103e0368d7d034e38140d88d2b033637540d9895f1d1100de0368d7d006e32646718ebd14f6057408485671d6e011423e8ebf033606cc0d381b11baa3a247028d2b02b200b406d840f28ba04f43e887c5047a39b4a1b8365288d354638b8723009201342b84ce3993200dc2ad8a7a86c30d8452a4c9980da35f44968a7b9b563afc0368d7d0336069c6ea8a7b1c09321602392a8976f052c08293e694f7052c0368d7d036606c47448d2b12bf036c20791f528b922fe24b8592907f1bdc9b342dd854a0b7220ac49728ad0d8631f8ce2839304248ce40c18212521a01bcebf00da35f401b81b11a5500de0608ec100da35f401b849702d2166c3b281a71c0a036c3ba8e6d047a055c0e28801100a1fb441f8361266a0e2a01bc0371d8201b46be8ebd0bfe072201bc06d1afa00dc75e819b0366069c0d88dd51d12381469581590829161e0239484874318fc3208c98806f03040368d7d0e2e1c8c24b81690b2633ac0e4806d1afa06c46958169092e164c29f819b1baa166c01b87250e1e036c8ff8dab021245ec91781b3117e3a241d08e6d067e055c122941904e6394a060c0c11d723b040368d7d0c020722060c06d1afa03040e4c1a71c09030675c806d1afa038c0608dd50b0e055c73694371c4e06cc0d881c91d1234ac401827523d2516a2c3c0c11baa01b46be81b303623a246958415a832103e135827504e6389c9be8e5286c301b46be80fd021236acac4940e8517160c2de8586818301b40cd8d7c80db01b40608e6d023a08e411a8e532aba389a036c3611d720304736815300da36ac07f84151a560a2c09187e7081e204c07292011ca638fc158948e85170304736864306360c8c1908e271d120a2c100441580da36ac07f83611d7203047368153023a1a64348864301be103c091831b0646)) (q (ReplayFast.packedGroup 6 0x1ba42148e5e8fa700ec4a08ec90156003401b841d27ea3b440718d931b0e00bc9a98cb6815700dc98e82bb06fa2bf4572803b1a66003401b841d27ea3b44071946318e6331425893ff0156377ca6694a31b6a1f443e28d9309fb45ec1c68cd4815700dc20e93f528c600ec57e8d3305760df45728c73198a12c40068ed101c6190c03d819b1b261f048f480ab04d607f471682750342512201dc2bb006e10749fa800d09fa180c01d80e10852396a01dc00d09fa0aec01b841d27ea518c4a08c7302b2190459a802f0f8247a42298037083a4fd44a0800d0c0650b42fd815900761c5c39184b1099e34bc3e994d50b5a355402391390ae217c259ac00d09fa180c15d8037083a4fd4a31894118e605641be8641287a114c5b48ae51a5e12c4560d4d70f8113f601b84fd096235f227ec037083a4fd40068641166a107401b93f528c60aec4a084fd18e600340ac837d19822b045728cbf0f8201848f488752946338c6bf819b1bad338e9fa8ce316d2066c28186e90852371a671cd831ac2140c26f86e91a76487c6b64ac1958200da65fcc73001a05641be8ae500c221d465f4cc1883a00dc9fa946305762504639800d02b200bc3e28cb7900a32da65fc03727ea34bc28186e90852347a65bc1cf001913f6639800d02b20df401b93f5007619049ff845300d2133ca208ae50f8201848f4887509fa3b1469794a31bb60294a6a80011aaa152489c8dae95cb00bc018802d15ca3442639cd2b1c0a503259ad43d28812bf601b841d15831904a1e458582021f1a15dc037083a161415d87170e1e1ddc00693f50c82114c2678d331a5e34843b486030b9a29522c2c7170d461c94348863f0c8608a411d823d046e08c47258e211c6e07fc0fe827f2aba012c3ef9155033631ca15dc037083a4fd42c282bb001a036c0168b3528c6338ca648e6e8b0b0aec00680db005a1c5c3878777166a00dc20e86410b0a2b046c38453263a12c476493530fa22bf25b4cd830336376a560c76914aa00dc32085cd08a5161615d800d013e1c5c3878777166a00dc20e93f528c6338c2c2876925aa29522c2c5851d910aee0068b35006e10749fa9463158250ac15d8e770b0a4c747644585847a003406d802d006e01149a987d1005a1f043f186430c824ffc229807b09620294478800904d6048c0fe923c8577003401b841d27ea50b42fd80db005a1c5c3878777166a518c01d87230c7e180c7398769047a1f4c2d689411d8a01149a980610fa222142c285791ca64ffc6aa806900f644e415d857128f233022c2c5850a7e17c24a0cce3006d1f4e0068037083a4fd406d863f28c22504041802d0c824d4c3e887d29583003406d802d166a00dc20e93f50c82114c98e84b10336518404180a50fa22b049a98ec90c063b12560cac1047a50e257ec0a529aa020c6ac85871bbd2b9668d94371a412b0611e82371ce650dc71548318c7e19943308994839301240e442d9839e20c416c441d806e38fc20e485581c2036c68f473b82b2052c6da441d801a00dca02946315ca2bf442a8b67083a35646a08ac1197d1076006803700761a443218641083a05646c9814b1b6a0424024802b2c1e114a20ec00d006e2b9457e885516ce1074a31940516d21cec11b823b0852387a39dc03715ca2bf439d803f001a50149d4473b80621cec65b81971b8532fe0ac8031197d34ae02280431c8133e66ea8eca998b35f401b4855806e1a84348864108a64c6426b441d806e2b9457e841d10a92bf635086430c8207f4938845290ab00345b38b3528c6501401b88551a92350411e803127522b060228ce31aa5215642a800d16ce2cd4a319405006e1a84348864116d22bf473d8ac11b860c7c6e781af22bd2b06a31800d166a2d9c42a94051cf600fc0cb8cb715812cd60ac8b3182ae39da57ec03f10aa00345b3870f28c6501401b86a10d461a443208b69166a06640cb8789052e2cc426b844f091a32dc57e8cbf846e4ea257ece2b15fa38a265bc031005a346a5b4c03f001a00dc31f8b69038e0a6c400880723da45bc6269171006238aca468e28989b08a48d39446966b00fc6e48dc3047a00c49d44855801a2d9ca0280370d421a443218d7d1b26135c93893ff263a01a403d81fd10aa0a6c6ad8b69189a378c392870f06861a4401b8d7d2c1e00ec8ce80fd0d42135c0068b67033a1e24a4d93d116693136a0f819d28252da68f7946e96cf038c9ab48558d4200dc6be927127fe01ec42a800c966b34ec6bf8d8315fb137c59b48558c8607f48d394470e7650d46c99463280a536476a473b805e00c46b4441d806e4ffc98c917e85771c5c392863f0c86088411182bb06e9003601b863f001a1074215916f2a0a21540d286910e1e1e2438b86990c7e1ddc21681d527fe124c37c87b115fa33e439d957096631c94321870f067e07f4572c07b27fd29fe34c86910df205aa42ad5050e2e1a6435087250d22190c3878d7d27fe01ec249917f24e206a40fe8345085a10ac37c8777066920460458093037d16566628cbf0cc2197c65b441d801a00dc9fa95050e2e1a6434886430e1e069c0d693ff00f610b421581cb0df21ddc0ff8335a83e05ae31f8ae4801b003401b8d3f1c7e05ac6f582370062011c01d863f0c863834244841d2a0a38442ca8df3066a039442a88112a2a3654084919d0116) (ReplayFast.packedGroup 6 0x644905811b00b6075c14c8d590a9209fa14cc53f01b2035c72d8e5f0742152472b41d783ae09fc06b8e6084ff35146a9841328a9075e391871708ae15c473080d71a7600546ac405b806a190c3208c84802b003429a8c7e801f00e402b800d087e1a8c348801501ba075c14c82090742003c72b8df31b3a397c2a48e61034e06b46b69211052a03fc22480a11525003e14c81d704120e8400a80d300720344006843f0c7e10840078349291e109c6ca8d3f1c2237bca018e0906aa15247008cb5056a49b4928827f286e06da007c421002a034c01c800f0fbe109c69f400f88420a640eb8209074200e402b805b00b2003423a84271c2237bca018e090866152423094b710e6003ca404475884200e42138d9488430a640eb8209074200e4158948f084210b438b870f0eee37dc31f8e1128061da45d844218562523c21693f284131c5c39182090ae10a6614c801483af00540eb829981be00e470680dd085a396a0ebc1d701a2125c21085150f560a6221dc00d087e191c941898f06a63662210c49703ae005406e803901a237cc37b851483af005401c81d7084218b430f8e148843037c01c862f1c19075e00a80df00721c5c39181d70ae215bc163861d1c19075e00a803903ae108423a8547087636543138db68a8f38443138edc88eb003421f86a10d22189426c443b8bf60374069803900ae016c006863f0c6234fc6f98e090fbe10cc2a4940308c2305465a886b088e225c2c144218bf6005406980df0072003421f86a10d2213547068daf1aaa3b4476a86111db2016c0688421241e376a210c547001a04144778a3b088e2812209c3a10413123ca0441d78c7e190423a40158072345c0eb80151a5a18fc3208475001a10fc00a8d2d041234dc9fd939b1a22344c29f80ff00ae4c9a1acc7ed0269082600a8d2d1a26016c38b87230c7e19042ea82090ade097e24884708413344407f800d087e1c5c392871d0c7e1c3c21d8491273634cc2a38412802b344c00687170e46115c21982091a2203fc00a85d50a9615d412f83590842343c27188548843034490743598a96175400684330e2e1c8c392870f0b82215451c85d9146d097e2a58d1101fe003421980391a2e10fc42a84dd1a5e18b49cd9328802b082468983591a1e005469780e51a3e1f7c68e8d1101fe00e468b8059084e1084aae8d21283e2b8200acd370072345c1ac8d0f008e082402b805b01a21a6438e86910c36544c06580cd002a15cc25885e9092e14543d0825f0be917a66898d1101fe003421f939b089115ce6898d1101fe115c006843f0e2e1c8c9b6939b1a6615c42a4841398fa4caa1acc2091a26104c69a80391a2e035c68f8d1100ae06b4692835906360c9ca2c8d1a882703646978d370072345c30d853f0a9234cc0b688be841300e468b81d7834e34d201cc05b001a036c06a87d303ae510468787df1a3a0b1c69684330c9a082468995131a2a041401c841308c24daca074413858e34b429f854b0a9234dc6998613092e05a42c9403983ae036c1048d1300b6510406a8d0f0fa61f7c68e82c71a5a193401c800d0866011c06887250c7e1c3c68882850a9234cc24b91d72aba34841a182b11a360c8c1a98b16850b52d4462420981b6075c3e9944101aa343c3ef8d1d058e34b43268039008e44e41044039801a18fc01c8285132508260eb80db0fa6035468787df1a3a51041638d2d0c9a1a8c392863f1a2a082469283c313ee0eb469482b5230d0a163238d1a8413075c06d87d301aa343c3ef8d1d28820b1c696864d001a09fc68d86470c7e296a0ebc0e30bd21f4c006864325e238ac32380e30c861f4c97885e91c562d9c3ef8e43008e00d4045919d01fa003421f82851d26015c351872504123aa41de81d7101a204c3f384131b5e0724ae08d828827015c1aa937283af075c02c80d10e1e51ec0f8826b079202e493e8bec84131f4c20985e901c61f4c5b387df1c86003421f82851d26190c9788e2b00ae0164392863f0e1e39cc19f831f16ba51ec407883d070e15cc1048ea9056a2afa2f4c6430fa64bc406a800d0e2e1c3c4a08d410c8e0b1c2f48d590f3e265470287771a921da452f49959ab2354c38b87231a7a15c42a48a3a8f3f03544a085e9058e354c00687d30c864bc46a086471a8619342148d590e2e18fc38787771a921da467845e981aa25041638d53001a1f4c32192f11a82191c01a80d10c7e125c2f48d3d166a350c326899523ae0ac46a48353175117a624b800d01aa25041638d5308661f4c32192f11a82191c01a805b01a218fc024816323ae01f46a482411a8619346338b6910ce24bc25893eb0a224f543cf88731aba34142f4846096d3075c02d8059103e205442d820f28f60e043394b358096523c8eb82b090ab015c02d885495fb0c9c1ac4ae5801a10fc8a3864d25050b1e31f8641058d250604591a30fa5215642a813488bb10cc22e420b841604ca42ac7f310e211723e9c8552632340a01dc229047608f411b803b1c95140e07081ce883b036c04892d329450aee0809476806f11fc8b8400d806e541401b841d0c8250f400640ab8c8650c49789446801b003411b82bb045208ec214803b8d461a443218e1f254e33a2006c2bb006e10749fa9463001a190401d8ed101c602ac3e9943d08a634cc0cd84b11bbe528c3eb88750a06))) (q (q (ReplayFast.packedGroup 6 0x2df2597c281071a4f2a42fc449092e217a099c14d02652c5e2fd90d290971dec42541f1846607c257ed39f00192ba61f78e3c95c31c9c66e473d80621cf2560c5fb18bd1e462ed8790924b0114492487789da21da3ecc78b0fb120ee321883a957f1ccc610435d8d660d72487c3c9121d2a4e3599558949f0f6c8a241238292048a51dc1011b89117623c845c87bb0f6c1ee4a3981aa51ba513c6c915d10c4e18995a4871f0f6c1c74a0587b64a4a4cbc3db274526561ed938c867f0f6c19f434587b60d121a0c3db06811cfe1ed873e800f0104003491387b6450a487c73528291b9e3bd86e686f71d841bd433b80660cea484cc3b0019048e07f8122920b0d949264789896622fa227c449030e442ca9d40298e721e2200ec90f003a01a448389130052241422784eb1212264e22390f2805300a449449918e161c442b840298052007403484a90d7a477a4c7c41b21cd261e0ac81570ed525b602680490a4a542a014c5f512da00a44c7890692db17d44c8898712da17644c7c04d008e3aaa4aec3690e510d0e1ed83429137156c94a456991360a2a1afc35f0b7a29542bc8a3e86bf28ac513857d146104561ed917a8227058408a835f027a050c2b48112928309cc3354937889244ea04ad22b019a032c28a850f012a1b74a7f49318fb229142ec8a4e83e309c4a44800b03e1249623f8650923f00b456042bb81aa0aea0c9c15301b6064c8b4491b8c8e14d459e491982a60c8c1c34911805a037c3e1490b848e0ce49de935090b300b406987b887330e6498544018266216420048ef86e24b0c1ba483f892e20fa054c275015122fe06d94a2914700bc0168ef0912f1b2c43e84ed2bf921de24d86cb09c9215615282a3212d204e7a78f4905423d72406c4f7119e175c8d688af2c651f4e17092bd057e45e4a86479f88921c8425391b28deb053c0a690c88ca300c496d4631829e04d21eec3dd224d189e35f861d851e0a540ef81fe8c37105c96346118892012490245e9869e35aa2b9c0230956583c9f884d88a8f1a3c34f82968a230c8c80942a984a20aa2263c735257111d629888772b5d116e250918b2b5d112649284490f4a247a224c4490cca2442224c9190f4e2492213c2fd262510863a685df0f19104e1eb92c886f31a5c26a42bd8aba164a15ac26108164dfa14cc04124710a2688b911d15590a1e38091b68507176cafa427f8bc22ab2112c63723e50886139906a83df15e445141d782ae3e62067c45b2301025e3b183db060e320a029c4472231013e02580470d521a741644029920e179c4854007808600fc7e58f390052013c0678efb03ae014c35c91571f8a025c7e98271126e24c400386471fe6131c7f4409781d6576a029cfef00a6025c7f980431f96075c8ab8fc5019e3bec259864712b5025e0218fcb03ae00a404b91571f8a033c77d8fef091e1bd48238fd31fd209c43238930812f00fc79c8fef012e3fcc0769160812f075c0678efb00863f2c7f791571f8a001c4cb895d0c8e025c8238fe883af033c77d80291fde1b0435d81d7091e025c7f9800712b9075e01486bb0d8200fc79c8fef208e3fa40eb8ff301da14420ebc0290d761b040678efb000e12cc4ae40cf809e00fca328f38812f123c2468ff309663fa2027c0431f9600fc79c82b31fa600a434a8fef1b7a36ec027907d0d72455c9848fc51df609c4498864700a752b47f4404f9fde010c7e5803f1e720acc7e9829b00521a5c347800300a636f46dd891b0dd23fcc076848f0a220de43608efb22ae533c7e24029807e3ce40218fcb009e03ac0768ff300520af437c8007123500a601f8f39009e03b47f980e71df603ac7e9807300863f2c7f78029043e08949c881e30ca23f1414986f904e2001c49b4029807e3ce4027807300ea010c7e58fef1b7a00a401f927b1e7100a6014822122b2025c067404f807e3ce40218fcb1fde36f402781d6800f001c3748fd283af03240118021012a025c8ac959108e1013e01f8f3900863f2c6de8dbb246e032a003c0431f9600fc79c8dbb1b7a3fbc0eb86e500863f2c01f8f390566090407582f7000e10a47ee400785123bec01f8f3904d6000c02780532662010c7e58fef000e36f46dd81d704d60a1c1418fe31f8a0c7c0f741d7856651cc32894f880af4c84a4540158dd21224920400f8072003c00a8d95035636da01ace6101ae356a00ac00f007200540d181b11c2900560078039002a06440cf8e14802b005400780350072015c068800d087e1c8c39286430236016c0eb8d651a7e03fc06c80d71c1a37cc24b92f1166a37ac9368def04fe06d46fe832702464c84a3d427f807238520ebc7230e4a046c00a800f00ae190c0b681ab0352075c06c80d71daa18b424b85930a7e39849788d8b1d3a2bf471741d78356016c6ad4015801e075c13f82990356356c392800f03ae09fc14c81a903561c3c32192f12286482c06c8ed51dba190c00792f104120e846c5800d087e14d400a8e8f1c52451ca2840158a92005214cc03900ae00347088d651a7e14d407f80d9024a38343f0820907421fb49998e0884ff190c00792f10072015c06887230e4a016c08d819124a20ad459741d78e461c3c00780390e4a1a440eb8df31c22359406b80e51a7e3834163805b0412382408d8549033e06743c4801483af003c39187250356) (ReplayFast.packedGroup 6 0x55341ed8eff0362385c78890169dff0f6c019800d005a00c468c8f111dfd3c1682a81b11e093c6e1ed8f1186661ca248ac369005e3dfc7c08033005e3de424a8f1b11450da601785fd1e22106c1b48f811f06245403c88a3006600bc7bc8f1b899e115248ac02f29be459409e8f7b06da3dcc32c864d12290da6019800d005a057478d8d191e1a045466a836929c13c6e0ae800d19aa0da40d890651c2e0454a704f11883604240138033005e228c7c0943d1ef13c3e14095609df7010c01f8f3a9de30114021901e9db308ec11e8231210d3b36190832720dd0f2e19083ca9d8b08f4aca42b385663b06120821e90a7561c1d687e910a60f2a3fac149069e1fd42f44ebf8fb2086a687c30f1a1d3af684e86e9218d2c5e28e8b169d730c5c5704eb793be0ffc4dd47dd8a3a1f72544ca6b09ee13c4601495d981e57d4664400b8546002a008c55512b900268fe8535001200445444eab8cfe56fa46ac4930a2d232e1ed863f0ec24e523cfc7250f3d041e3bd84f7093a1bac46a91a5020e232a754c48b047a1da4a6d4ea788f652620fdc1df03f53a3e11e802f02a64d4a744c15502b2056c7bb4e8581e6124ca5544ff891213fa737c4790866137c053845f10c61f5a736c0ff281d397e0b685929caf589488e827e9ca701dcb014e43804a007c1344e418af22adc2ef912e969300845a44aa783ca088a551d0051ee20c8c7ff4a9d9546176c2ef8a9c95472a9c2eb8aa29c7f1d3c3a5874d172d0aa616782a897b72f6c2eb8be29c7b03ac03e4d599dee3c741918f1296b70124025837096a7079c1348b49803e0c62384c8af0c0d0bee17d874f2b7d14ee28d87090a752d163998252968744bc60741e183c208023ecc5fb0fb114c629884471ab12cd6127960495832cd456045e58bca176c2ef8b428bcb2d242f28b44968f2d6c5a985d7168d2d96399873716c90886791822104de09d478c422184423c4a714c23d02ae4f3c1c548bba1a23e8c29a90da898f131c45d91189c4f09d4702c6471355375607f8c989b3301d403d82f6958341e41388f20946f2b042ef85db146d2de6193891a95ff366452c49f393e627bc27b89f8936b272c1ff89b495a700cc018802d1e1d2b1e5638be7174e0fe457f4ac7958e2b4c1ff8b78958f0ff41fd8ac693930fec4e44a7b87fa0fe44f6483da9ae20f250ad3e90bc2177c50a46fd8c3e1bf22f1c5e314f51f663ec85db142d372683a81531f19370e03d80770b2529ee53d8ac119a119d632384850ce90ae615c922b0d5536ee45988ab2c5936d683b90b706463e726d7c30b03f936b611c93a8876709441fe83b2992b12b464a4da587b2100c96c838d1b4a506a10ec7a70f4a1e6c10e461b861254b430d8da5833628126cec72f21991eee3dd91829b33284c27b8a6e94c7331c10d44b78a3a127422388d115de102c45e85fd10f612da205c447238e2342164c77b2a8d08765318a730cca29ba049c6e104c2102c10e92d12a7a024c1644d8387ca447a112c2fd044932460ac91bc96c3052c0e24b07a60a2d8439b8c8e8d9f1b3c3648b0682ef04140a583ad02ee071263ac27128b92af62df810f025d147e28f83fb07fe2af2638c10124a930ee07f8dc4839b0d3c0e691eb02652ec606f94a2930f1d0c2ed878c8513178414448a78b964a1a341c0e30ed6261c93f467f8d0619fc4534a89a94a12cc9b44179820a05e2533c1871a8128f602581dd19b9245e3a1874b0e82299c51e891714d20c3c39c8c3b274d28f63a6874b14791f7645985db24d1082e45985db2b8902fe183833e802b08ec00a400b845a2a243ee80bf0012002c1054b8b82d252a209cc34f02712c261fe92dc91bf098420282c48f2b1d3c45988ab0bb61de428e85a10d061a1c3ca88df11f522ce2ed89010f261b4c2ed8901181e22cc50f4a1d891e5402459c9010bb61e4c50e8bb10f4e24042ed86d311662e2a50ecb090f4e176c4808a1d11662eca584c5db120246ac5d887a70bb6240450e8c71242e2c225d8c7a70bb6240496791ab18e92e2e573921717152c265738792943b1b3c648497b93ee2c24a758bb0881317544bd84090bb228726bec11d06fa0d024d2c08f017125ee2ec85db1449250e3bd894292ab02dcab39270929300b40198f1b0ed23c9a3b6c76d1ac124ee1f483e507ae0fb41e3802d006200bc4aa89491276093c17e89a504f2209441b832d0e6e25ea4d2c6b10f5626926b6c49d24bd14f629e86329ac30434aa64d5d806200cc39a86489ab34e6488c4d558a3a56126a4c32d243609e251cc2a51471112606e822d23f219aa0e4c4490391351622494fa964711245914d43889246fa528c44914a132562248c94999f11246674cad889232b26a0c4492a7534f6224954a9a0311246804d3b8892581a696c4492c1534a622495789a3b1124ae44d1388924aba687c4492b45340e224953499c71124aa94cdd889254ca662c4492a5514262248508998311248f1430d88920c3265fc44923ad32de2249264996b11249ef4c8588924e2a63fc449275531f622492ac98cf112491842e988920ba262fc449238930ee2249232984311249164c15889248ba5d4c44922652df622491e4894f112425346d788921b5a5b3c44923a92d76224919c91cb1124472402b889200aa03ec44900f92cd6139826f1e212b6656c83ff07fa)) (q (ReplayFast.packedGroup 6 0x532a08ac001022a1e0c3c087210bf6383c70d84491c2e0af412480df01ca34646fa819f036206d42148dc11ace37fc1a08df914760c843f087ed05ce14fc2ae88c51b2d0b9e2f28b46857b12440a382e7057a365a173c14d029237e426b8d668493386c1248d970aba313a124c2490922383c173848900820da46b381b10336164c68c8dc10a7e4dc4082835886d3010401787b90fda164c29f88c485cf09240b781691bf2359c173858f189d0b9e3c0869b0d261dfc3d886f90832108c70184ff1bfd0926248870d0b3605bc218413d82c61662000c11506da000470b80118c023b5a000c36d027a1c5438f87830bf61e042f1857502c633ac1b481150002383c763847f00221f3c1738249047a572c73a42e781a2038406d80d500fa39746988d5705ce51923e7c15102ae361473a84d78eea515a124c04523790046017802d1b0a06c46984001827a1c5438f87830bf61e041b685e30aea058c675853f06d204543c286011c16137426b82490f9e0004ae58df902a6359c00881b30336380c6ff8dc1075a2d8c5e447cf82c6166c386c775086308f46fc400189ba11ec02286010bf600043e087b90e1a47a443584f7014a534ca508d190862497470342498e421dfc06880df01ca01f468c8df5049209140d881b51bda0cfc6b38dab1bfd1c3623d80450f061dfc8ed855f8962174a26bc7830f02259c2ed896886db0da409e81150bf6386c76d8ecf01c6011423d8ee706da10a47408157047a46f4231c02f005a36440d88d3886db3b6c731836d1d020dbe3ba924a86db3b3c23d804501c61e0c3bf823902ae174c258836d1b22066c0d88de9123e34e21b6c1570472038ca914369827a1a6c08a87810d261dfc2fd8477092a0da437c87b10b1a1dd43e78c4f008a386c76d8ec31d02038c1b74369827a125423b807b022a1e0438f877f0bf610a41b691350f62108c17882eb08c60da430084d71ce90da634987830e421a943bf85fb1c1e382c70384dd1c2e31b42e9864709aa37b40d8836889af1e0c35286930efe17ec30081571d8e3aec76b8045006608f42e991bd09aa0354a328d5688c7386c76d8ecf1d863a04071804506df00cc557436d8bf61dfc08a813d08521a4c24a847700f61a943c187210f9e313c0228e1b1db63b0c071803308663b9c7408157047a018442e85d30962312c26a892f036202dc71983698682080a09ec1150e3e1c542fd856b189e386c76d86031dc5045608a87830f0217ec2f18115027a17ec1b7836906da3b8c2588ee7032a069c0d581ad1bd2364469c92ff0202037c04180a50fa21f946e2842b1d010dbe77387830d4a1a4c3bf85d3035613521b4c16d295104561b48425022a3a921b6c7830efe17ec2e9855e86d30da40ca818f03220f1c390842b085a0d0426b4369878e0db41b4871f0e2a33ac09e87810e421dfc2fd8463085a0dbc20d842b06821c343d887650faa17f43ec8de11b96358c2ae83211bb2137459b47d98eca1e1443787d91af636241d6855d0fd23602437c7851cd639e41d6855d1ce21fa626e89f08fb30c8451d81530fd2210c1c5822903a601f23eace631d0237a46c88321047228ec0a994ba8e1b10b434d86930df1118e1b6813d038617ec008842d08c5157e77385fd1dbd118e1b4871f0e2a33ac1b78cd508560f1c390871506e6042409781d3067e08fc03e436f8f021c5434d86930e1a1dfc37c87b1085616343bb436d885a118c2fd836d078e06ac0d3871f0e2a15bc2ba83690f061e0439086a70d261e143bf8295083610ac1a0836f0d6e1ec43ec87651d6a36f469c8e631d0236441a7949688c7118c1b6871f0e2a15bc2ba8369083610ac0e98ccf045236e46c68e7d1d6213fe19087f489af0f1c3c187810d4e1a4c3c2877f052a1adc3ec8ee688c70db438f87150ade15d41b4813d0d4a1a4c3c285fb031e068c26b841b06de27cc6f283ad1d610dbe24885fb0f56166a1b6c13d06da109474f436d8e3e1c542ba853f034e06ac0d681951aee369c6938dd1029203fc04181350fde47a4a528bb12a0e3a2a1b4c71f0e2a057c0b6856e82bb0fec1fe8ac4827b3b6c08ac7830f0201b62fd87d912622892008c41b06d2118c3ea846306d2106c0088e150abd00462318369083604540d8806d1a2e0042036c46306d2106c09e855f00da3822008c10906de24b40088cd4827b0da4231811502120dbc0ae836d0966003409e892c86db137422b836908c6106c27f81092a9a04541b7892d0aaa33541b680111196500c60044ff8bf60da423184ff03620454084836f09d224b466a80110faf1a4435084d489ff042408a836f02ba54145c5813d802204f2231c10906d20dbc20d85fb09d21dfc349869b0d4a1e0c70d8e170336174c0d88dc10962346426a808301be2e2c052853f0aba1f443eb8e0b10de21d4329847b09ba118c27f864d0dd237c46fa836d227d0dbe1b794f28fab38642afccd506de157c49644499c3617f47094369883624540d8841906d2106c48a819b02123354a6e836d0faa418c7869021205e3ff481c84870086056c0d9844904e6410a3eac4e9083624540cd85fd20563c247fd81b3207e45ec4a082730636519c3ea4915a0c217f4832436988360da22afd17b07b600421b4c369005a00cc2fd89151e0a157c78481b120c1157e0848033001a00c45c5855f0aaa) (ReplayFast.packedGroup 6 0x3f6a0e6c6e9214e426c8008fd102ae0732693c4d71ed242d479890cb20ca055c6934e4d81aa036c7764d678dd240026a3cfa11f360c7c7c54d1982a23e6a47ace591a8e39547268df51a32011406a803311e92ff65c5921d168d13d68ad8b8b1cf200bc6b384f517f9383e70786e91be939e682c9033171611fc73ac02f243939c68cb86ea9cdf1ab435889aa9cdb4a6c6164e6b87ca358215cc2b911d538f626e8ea68f9f13140e044d789ae1f3a70cc61f0a1922fe8b588be8fab4a8c69f44d781c2135a07dc0fb126d1c7e3ea871e8b3301a4032859890ab08e48de481390aa204c71e90a684ef093c13b400b829a002a046c08d017135de2d685d2914739740d887d68f031ff43378b8b22b6228c6bb8b471c321fd482245118dd22e2c6bb8b470a221e048134e638dd21442255c4ab013926a64d482cf136d397634886a109a136be34886a109b1129e6d7834086f30efc2538379078136be6d7833c9c7b0a9c8444d898e4a1c8c6c44a1982125832504c875141213b450c400b86a6002a70ccb8b1aee010491a4e09a3ce38025cbc63f1c3237dc7048d951bde500c2a58353172d145e02085169c670c2c1a14e1f808a01047db4e1b82c60da2709c23d047608dc8344d67a2b62d1c6bb8041243913e66b3905c89df13bc27c8a189aff00346bf8d7102ae0cea42ac8551025382e0ab91729c0f1a4435182969c0b588c630962309da3092701c6910d460a526ffc695252d30a634795ea8fcb19943308c288cdf1f943374d2f801a500c69f8e0d1c1239bc68b47e98c6e18e467a46df8fd21b7a419ce2b1c4e34ba3f4c55710650a363f48fce84fb0a3413e4df982a246f25b1c15116c537c65c590151ff231c48194b6382ae2d8a6f6c15102ae3e5a6f2d0fb22da02426eecde51bba3e7c19190789bd30fa45d4842e8a233dd428890229bcb3774190831f1f1116160a885849bc3055c8dd4ddda0e23e5c19390b899e30fa46784dd985da37461f4842e9b7b00bc019802d1de931d60ff934118e91ff63fe8dbc8a2f011428b4d319efa412481990151f723fe411c8d308cdf19bc7b5814d1eed372e0e28d39100647a42f24dc586924f641aa4a0990ea28226e0c04500823faa592c6e5165a13c45924ab38cca2aca6c6cd8d0296055c3748fcc8ffb03843fe4dbd8ffa039406e8f069b7300bc018802d1de536ae93692b513553066006828f1a3e39447138e1e94b7306452f866114b52b8e11e8ae286ab0d5485f8fe506a642521aac3551fae0d347e34355869e0d548464da7869e0d548474d97869e0d5480d4d91869e2eda60cc665183136360a581571fad362608d8b5c9b0319049094d7b81c601040a594d1240d35de3748fb09acf1ba48164b3780822cda6b1c0e32b2d1f5607087d497172e2c7be4d57869a3eba38fc71f0fa90b6607082d88fcb05443f24d39829657b40e24bfd89f213bc5fe4d31869e31c238fc0e50e3d349e04091691cd2200c16793f69a33121423f90aa99e307841008c758c861ca2627c3471db1300613789aa976300cc8de4b8b8dd23dd25b1c6e91f1d2d1e3749022966f010c01f8f3295c708dc8394acf8096090403e4ac5807e47e2544c53f24c528065448a548493035412449f3846e08c48334969805e50fa4b3c23d06b1075e74481d6839b04140e6466f82a605440a48fb28cc719bc334866319e124c60238e3c802f005c05c492f83a6145248ac9c9159d21be0fc839b06791ff63fe80db01c63c523fecf0101be40a23e7c7cf1e7a034c78047f18fe221bc3fe487589ee13c4500486f81be036477447fd9e0e034c79f47f181b6038c06a8eee8fd342641a790a48fcb055c0a58f6c8fc342d430090ae8fb3011c073807c8fab4bdc94f8f4c8f9f036c06a8eea8f030d3c971472184721c82218c15108611c860a9935907151c7e06b8f3e8e2b0eb44f9470d900643ea2f2cef91f8631d47d5455f84e226aa28bc03f1e6d13fe1388e0489af035c06e8ee888c70b448de4449873e1ec2218c15502923eea1b6c14b02b23dba01bc045006d0da6088814086b3122ca2f4325a3d2000c05142bd81e6145a124c151293a04a208ac80321f900462b3814480031e0c3bf85fb0002045412482bd0bfe18040088ed31b0a06c40cd849102d2174c2c98d311bba12c429f855d117e36c43e881050fe2503a15ec249022a00043c1877f0bf63b6c6c880e30c063b8c773849102d2066c23181b128ae37a42e985931a721dd4258855d1d0222fc00381571d8a1f42124c115000217ec12483251db6180c15e8ee2864b17ec2ff86011da60af6248836e849304541248e810c0239d2124c1150bf6092415e860100220d640da81a106490d6608e87830f021c8474a834106420b9a192c6011a62036c3c185fb00221dfc6ee83250abe528a192c15123e90af6124811502a200bc00085fb1db6038c3018ee31dce124415e81b5034234e46f483250fa2164c0b180071d890c963c48bb12a0e3b0a15ec0e302a200bc7528321038a52c440280051d89092608a8151000214fc1248edb01c6180c7718ee70aba36f407f82bd1d4a0c84a5842bd81fe05440da81a11a7237a404181350ffa2b8c3f7832523d21f8c3c48bb122620492124c53f0f061dfc2fd85ff0c020044769855d1b6239b457187ef064247a474a81b5034234c46ee85d301b6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15d628e91228aa727e41fe89c28a231de43a5925723810fe647b88dc878b26f4457406b8f4a1eac0358a6c839b176c524419d941a13ac50f41398da6167a098c5252b9d01ae2118139034204c403584250e1e1a4409c95050a6600e4a22841f001a00cc38b86a10e461c940ce855b0aae50346c683e5189e46f20cec7870b82312c2e9406b82720684035411b87f20ffc4dc406b833a04c439286e502721c8c0d9811b00d5067609884110dca04e420f8787078e156c1f4819d1d9e1a6435182c526aa469a0cec6990e2e1e6439286a3078a0dcc0e6406b892e1a8c28a819d00d513e623d828489af1a4c35284d489830fb42e944ab886611e4230446b8c02071a1dcc86b08c10dae8ab83ef068d0aa62ec93b482631b9409881390f0e1ec420886df0dca0a362358a70826304e40d6879d026107c6082940e826304e4098878703e20a340008a56851b07c409c8131036a1ff40d987710eea163c3b2828d0aaa157454194bf06d60d2449d8ed905520ee4778848917f90ee65b18de11d7a18044868d6285533b641548ef11cf10aa66f681c51bc220149a990c2851b07c409c878707ae0fa420883e5026206d43fe81a103661dc43ba87570eca14fc33782a90aa61ca46788edb189e0a3428881c5100e3a9c3008a56851b19bc3fe828d1be2372c69c42a98eae15d43938375078e07320f8c139026206d43fe81b30a7e156c0f88d6f1c1e3aec15441f18eea04e40d9855b0aae15441eb841107ca04c40da81a10ee21d5c3b2853f22ba33c42fa85c903e2282414642a99b621ba46cf428d8ffa371414680fd0bc907c633787fd124a456c6f88e630f0104c609c81ad0f3a04e40d081b30f0e0f1c1f2841107d20f5c09841cd93d629d44fe961f136104c6372858d26ca1dc43ba858f0eca386428a93551d9e12c426084c50b92018c0688dbd189e080c0e681f10aaa1574098834902760aa41b588f50bea01b441e89b0855317d403689b1107a2fb2098c5f50eae2a0c34d8653026107c62fa866f13b201b45518d590fea22fc8b441cd89621dc43ba858f0eca0afc0e685550aba10f49ce81f10276560c1b5802b0d4e12aa0f8ca830d36491a0e6c5f51b7a19bc03680071cb21fd48de81c5090a200c3338f29210247a440781f082630ee40e682a902620c0c26b42a997f22aec1548d0682631d5c3b281310f1e2ad45b589f71346209c67943b9975a19745d941cd96162b6c5898a770d8e57fa0dcc5252249067676793630956143209cc4250372104430581cd043604e40cc819d241e107c1f687fd09f2288c76384f1100243948578f651e5647b4152959a827310440e6813883c334a41ba41398372086c1f2853f083e0fb427c8a231ace3bb427890c521ca42bc0ab81c5100247b43f68a3902723d94ab48ff0839b06e4372911483730ee4a1183b90f3a007420884250ee21dd43ab85e90f06320c73583b909f23bb429287651d8e200440287ed037206742dd855b039906e61f28cb70b1e16346f485250f060ee43ab81b9030207822f4c3b918e107366b38eed0a7e32640e68e950bd223142ab8fdb1d1e3fb22b9c0af0ae5075e0a881d6907f0c3c75c43f987f2272209cc14b02711a7601f88588b7308d448c44f584564c7a1f1c3e310dd0db60a8836c818708ac06144ef8c5620fa25ec6b30979049e017812689b7036c48f401581ca0052269c75f1a79078626985570ab633c433787fd0eca14fc0f08a091b82371449284f489a714943c185b919ba54c434e883b03ca384c57041e18ffa14943c187570b1a1d9429f84a91c8a136c269855b1dd6078433783491b7224945a38b8b22b6387c90e84ef1cf131c63ce85f500da34c21dcc58d0dca0ee428693631dc52fb68018f93213a422c8548e9f20d520f65f6883d1dfa09c47ff4bed9f1a09c477b483d907a09c46388f1c907b372483a8f13107a0e22522c7ed11890ee62c686e50a1a3b3c9b18ed3148a0ee477744d793ee19745f643b98aae156c3c187570a4a44940cc84b10b1a14fc3ba84110ee20ee41f28cf115c636e4337851709ae1d947618dd51cda46f41a4848508fe3bac8774a458dca3b4c2c693631d9e1e742fa87751a4e01b60368a449ddf39142864eed81c2038c8574eeb9b021142774c4110f313b8ea828dae99333fc487290c5020a326276dd557263a149c2ba4ed3892e24ba698d1030dd242d22f2c66f1a62071440088030fda47a4a0785e49d9f03b48864e138caa11c2627cc4f1c250ee63c283b89d8f43ec0e281571f3534e669c8de11f9924964928ec5847a3782736ce6d124b071469c88071faa24947e04ec39e2e3f447a78f9129aa47844624ebb918a1fb440090fa82f3021c0bc434d869e0d347e445e99d7618048628fa51fe217a48724ebb9f52432c7fa85e921d937560cc8f811f7a472c6ea90369cdb08e46f04e599cb242726f6cb631bd91fd681790391f06413c7df90e104721fd25ddcad91cda2fdc1fc8bba9cdb2b645884cb199624c0c8ee8ce68fcb1f947364eb580de2e6a758d0e70dd242a2753c0071b1a534437490ac9acf359c8074ea5a05e1ba482f4e9f869a31c26c2cd8501c603848584d85a05e039482f4b47968e40ca6b7cd6f0dd2361274ac6e91f213a2e07080d51ea13a067c986e91f4d39f685186e921ad39667e990a91baa3e4a72ac1570296) (ReplayFast.packedGroup 6 0xc867d290c5064243520cec8750339159645f89c484af095c9f6455f8e1e1c5c3bb4505983a41dc2af8f1e83bf077c8c842dd810e0b72266c2730aca2502264c2af13b1130e83f90cf1e4a389c86f44538eb204fa156c3070681078e0f182ad04d10a8e8518f590546424a200c043007e3d2a1b4c2eb22250a0634b869f0df100867878281004254721a7c57d0af23042161c0d302f24eec97c42af93620f244fe41378072161c9f18d5b026e34d2003c007055e178c2f98ee4855f350c003c00703ea001c52b4249942a29620fac7a50435060e1c695f3017d05de21783970f61043e5ac8aa907922f92038c45508a601eca3f400780e2001c48c87a5146e043a06ac14f02b63eca04cc15702963f62003c007013224b40dd40b59c2e02d476b4007813201c40de891912b2001c20c84290b6e28dc37a901120ca3fd486583ad020a0d3c2008bb705360354a328f68800f02640de9319013224644ac8071146e001c2db901120ca3da47fa80871d1605da003c007037a249420b8e8520ca44147b489b70dea432c87c93811d1608eca38416181c62eda05ac6031dbd026e37b93e0813301c4486809912322564492809b146e24b40e08183016a130c26484cd05861ec40b0842f03ea3ea483291051dce432c87c82af064214d41248f6882c305841cb8368813724944ac84b10a0a065c04d87190b6e1c8437b84290f62178c3b290651fea432c06d834f1d891c864ac84b1136e09cc2f19065220a05644b347198136105c20c86f5136e09cc54e896720c9141649281c1099214142db85e31f5243e400391051fea120c29a875b1abe10a4b004505924a07042648959082e10642f188cb0e410b0e9e3850502c20e4c1b441f59ca61c641b44183a352044420195dc81332434038891912b22494161809b0132060c51b94c320ca44140ac80db124a3da448f808104e639a44db829b0dee07d24dbd0b5216617fc81640999232243449282c30382042c0388098923f2a7483291051ed2036c0ac8081122b50940e2409b9e623cb42ff8f0a8133249451b818d1dce026c04c87810a192436038890d00e2245405b81c1123e246420c810b016e12c41358a37136e04bc0a3906512ce3cc24dbc6c124f215cc0c64967aa1e4aea48fc0b70382042c8d891af04ba063248ac9150a191d6e85a9065220a3ea487c8ff501c214d411d80ff0eb51c8685a910521963ea487c83210a6a1c8248cc0710bdd245603885f30f56178c08748f987fa23e2486c5ef1249232e8658769220916de2db90ec8a2f145c537471981f20bdc40e824107311b5e254850c8bbb38fc3c6407180e22a8a101c20314dd145e4f383fb13f111262a98a6e827f0f6c9ca40718e3201c42fb952080e30614a61813f085201c2101c90d14d501c638c80710bee171caf493890f6104fe0c0871900e204fc0e085f70b8e57a43d8938902ce1124097413f8e32232c03893ef016a065c26685f70b8e57a43d887271b0604fc9aa8202827f57a439385c70f62360c4ac818109523e1c48a807908ee454c09f85dd0a2e441436b8e8b02b22a5485a49158b8e57a43d889372711232e8d782590bee337238cc0710a191b5e80c8f8316f2415a2dbd0e90bfe413228fc91513710e564da851f16350d7e0ad8966858703cc0464221829a3eea0facd9926cd01c665b8070821f0d7c882407195461eac038850509521e9c3c185f72a623374af4846f0dda1e040f187190cb629c41108a6880e301c4551408f8d56023c629407183ea06f43c1891900e21aec17886ed0dae043c93b8cc4821f06ec097810f123d07d63d581f51545088632f8a6083eb07d40c08783058617dc2ee89590dee1bc4376891903824d441108a9f2ba63cbc87b8e2721050b0e0fa818503021e9c3c193c70bee01c42ee953119ba1bdc3768919038204bc186833f147a077c3c084990b6e48ac161840d11960e520facaa303ea0bc435d818503021e9c2fb80710bba337420b86ed24ee0964aea915105220a5424c824727d60e9c2478c8d072b290c4db8a3887270e541c9807c83eb2a8c17886ed09d210bc35d818503021e9c3c185f70bba337493b825922a20a4424c85b7245628f40fa93410e7e0b0c394840d0ec2290c4db89c8954717dc4924a79a1d24394301904c94ef1a5c1614a73960a2b2456a806f1601216642c8a709487342c67f865f1a0d26de6618ae70f1a26dc47f4a3998da30bc27589c8936f26dc4fb865f17e927266368cbb272e33ca4dbc9b7187e197c61b49b790562c3c32f8b0a934718dc3be82fd2ab64462112c77d0449262e17e87430fe925c627b8e40851315fc144496d98f232042be857919451bd672a86f51f79256686c90410bfe4372492c959124a17fc30090fe92b3418483285fd20b9141e283850500f901c603c807092331bb448c4675846e19d249dc2590055249688186032209177650a8a430bba289248fc5f70b75246637880f31349229625088a52c411e063768780921b27e403789e691eb29cc4ff83af13d922fe4db83af137121be30090ec90b327f403789ea907b0c8c1388a788ffb003421f80b71b5d1fd62ed851d1d55025607680948f031bc435546df892e1be2363c0e101b63c6234dc16925dd1a4e24b95008cdf1214006465392e2262c22389588bd316b44b645e58b92350a2ecc84f29e1)) (q (ReplayFast.packedGroup 6 0xe449e683371cba501c0cb8653005601fc76a8e2f1a6a3a7472484b301510cde004819b04fb00244c4827d280e06f419b917b029e003470a8ed51bc634d4259941684fb26240049437001a09f44a781b324b2381c5928e27164109f63d28009286e26243d681b3164a00e470386a30e4a0f0ca31839f2a5e1eac214810f131a2cc413e4b259c0e2c94006498993122d1c70a4989a8c60024a1b87ad001a00cc01c8b47280e3b747178159046e191c4c493a8968f06c40044b219c5a180c7154009968e38545a3841f03822d1c25a8009164200e400680330e2e1c8c38e863f0c861c3c2078209074231cc06a8b8d048e31d4a2792f106364f34a1887c10fc62e2a5c6c009164212d42078209074203546398039001a00cca97944723792e2e0068edd1b164dec6db4b4788522d1c590819f001a10fc351869103420a545b18daa89ff003469284ff1c492d1e21484b500122c8401c81a1033e003401986a30d220a545b18c1904760e94a978397221e08244f88b46970f3a642ff8ea2968f0e8406a91bc96432c8420f81ba964300243d6841f036e1eac573441d801a363c7708de7083a34da543c0391be6037468b4a3da88e0034019843f1b56162601c91bc883b14d420e40098f5a003421f946300123974a038589168e00343298765150e03f45908edc8b1300243b28a3c80131eb42c487a5001250bc5bdcd77033e1d6a004c39f0f4a003421f86a10d2206840cf84d50012215c3298d45021d162621485888acf159c0a14afd801a516c67b8dda929f51b468b4589a8c612d400680330d321a8c392870f25d22d6c3d29177073e54bc20f84170f3a33a4a1883c30582162492c946b117e14cca159461237a37941d68afd129d16263d6898d0b112d8e321930c96b700e470680e51be52d661cf956a92af00344ab896f088e25f206ac0d500191e2600680330f824ea48f48e0d1b7e52f468b427d801a00cc0e793a9100609f48f48d1f1cb61e246e34b319bfa056474c4009a8c61d940068e991d2634940048d74964347f46c54589896a1d94006803322e24ea444e8e111682162239dcb21251608cc710414f8e76053a0adc15b166238425a7c045007e354a25acd9309692d1e3b2800d1dba3b546c580091a692d06006843f25012cb67728ed50c023852592cdeb1bfa389c68b42e58d321a44172415b82b605646fb4b21a516392a0a7ce11029e36524f8c0430082366a13ec233045a3872047c27d011d278651089f113c12c662c88006817f458c05f83710ec256ea589c64d12fd2c3e1c680be827b1a64348813c941337bc6ca800f001a00cca0687c3103e500c27a45418a8237dc0a68d948a83052c0ab8da0844f279c31f8643044e15046d4419d833a2822585c043007e3bec7a286031e8d27c64f8806f144915064f3854113f11ffe6298e3304d104f62ad813c8e331c643ff49c98f06452a0dcc5f5037217da441c3d5193e106c4e4413d8dbe04f222fc47b08be220c2804b09a0620d4c80e49ef891e294a4ddc9ef07fa26ea573c4cb0a19294e26593ea84431e5c21740d588f2120c764409981aa026411090349293252448e4a099412294a36dc6db0be92b5e3b1837693bf454c23849dd9426283c4f7806f13bd15962b288f507fe0ff44ee4ab594b6080a4accccf0add1dae3a192f50ed522fe6848ab507fe342445f8ad68e9325645f147458e921d1256dc5e10bb6316a56acaa5059e2bea3eac7d51be52b2e2f085db170d2b262758354955308f411b906c869b369c1a68fda94b329640ab8d1894b340dc0a98f80946f17847af48e38a4a15b42b7875f11c51d163a28bb491df1d8c47745d9a07e28dc2ec44318dca41448848df51be61e021b6c36d086128f60068d8b1bc6509c76e400b9f7e40bc81c902100163d023ebca59147910c621887d7029e3daa51cc48909161214878499b808a00fc51c8f631e86266c7b041d783ae3a245544ab596f622fc5dc40d582b20352556cb4116e22c845a78b0704a62c62465c8cb17912aa681a815302ae3dfa551c58f0b1a01f254ec041007e3cd254acd571f6529667be8327202903ee07d842e94873fdc301900a863f3b347c2831f1f2928f67be8fb920a6231482d87ef0fc64dea4bac3cf12e928ee163875a9473011401f8f52946f17fc2fe903c92e725cc596497584b61afc6148dff0d5525ce2fd8b2525651876360861c916305bc2c943f989e2182445888af234a0fe2067c751019d0b6e4ba897305b51c264de87088e3315e438c45d9a1ae180c821432b87fa176419542638d96098a50ac85111f927263899284937318e43688942936f1d443a98bb4923f1d3448f479f8dc21e7a4b3c6e12b25247e3a7891e92b333841d78ba29283240455645118c72144245fc3fd117d247e3a18b9892331d0c3a68bd8921b3ad466948cb98ee0ebc5c648bf87f62b2a425c8b50ce512be28d822481af0ff406b44ad91fa23ec955884a809f12bc256804f005521d63a9830323e10ece584911b11f1035eade911b0765002e06b800a8a0b141484f47ff988a15fc62841e196b607823ebc36d08623dfa161c02f251a28ea0bcc08701b20b0c0bc84eb0ffd1d6e006843f0fad07660ec857f18251c86123837083b307646504719989215f462245b78e4a4df41a2434f869e16da37ac6f711a916de604857f182d) (ReplayFast.packedGroup 6 0x1c94321801902d20b9c1d0833f25e209149be885f04d651140de85871c2a39ec6ad81370fe2055c11e8ac4874300243d6801507420054173801928b209d4006843f288a00cc8bd800f1c2a36dc571949485cf002400c81690f5a09d400a806b0aee1d940068033087e1c5c39186a30e4a18fc387819b078606c4173833f132a09149be8c1510be0f3c3ef80eb288a1d6c5518ccf0ba624b40cc85c1001e150415885d50f561e7420c82e11a0a38243678ac70bba24043de86070bd346f4207c23d046238da173c019001245ec00a87ad03620b9c1d0c0f90dee4432174c00d1a4a373c24284da85cf005413a82b1291e27c4a2c94470a82003c03586531649006613a80152aba1c941a1806b00321a4417380290d46002427788c91646132474e42e784ea0054aae800900d6006427784cb01f2125ca0f872506861d940068b23036e1e7420c82e70b1e2b3c174930b24a20e548879435090a3822173c06b002a09d400487ad003213bc265955d164a1c941a1941f0f3a172407c863f0c822bb46e182e70be6066471882370741006613a80152aba01aca0f8725001a10fc38b86a30d2218fc3219445003239740dd8ce30382103c13591551c5e2964724800f0e79006600c85d104ea0054aae806b283e1c941a189d880331e94004800d087e511413a80152aba01aca0f87ad0eca1c5c39187250c86190438785d3196a17049fd81990f561c941a1800d006625cc00c8e731c5600e411a8e0a8bcb02bc0cf8d8887170674749401580d61c9400a838b04ea17941a0833f001a10fc32187fd097e04ac0fe806716b917961c580150c8617943fe82008bcb01ac1c58272874300e43b2800d0066179455185f31cfe19bc705438b802a01ac00486a30e4a1a44321838b0c3e132c14a827507420cfc0fe87ab26a90e8603582750d461a4400a838b09960a543218201189e2c941d0917b0cde11c62c582c728190e863d5806b002a1c3c93e80150716132c0358a8704ea002462786430d461a4414a8201283e1724592827d0c3e13a42bb842f0f3a0fdc682894b074211145a18b6c888b34142ed89d0874300340198b3b088a2d521c5c01500d6003421f872507160e84451834087430e2c00a875b074202dc5b143a180d6003421f872511460d121c5c0150eb6190c1c580b704010e2e13a870f00d600541d0941f24fa0e2a1d0c00d087e228a1c5c275189e1a4434c86f90eca252c5b6800d087e51145ad80330a66382c32842738d461a44148800d087e3a747308e2f230a3002060c00d006611c200ac7ad018201ac00a80090eea1d940068033087e2d6ca22827307160c6c1d08935286220bc0de85870bd120be0068033261217a6a1a84719c2a382c73d43a196b609ac70a8e611cf6508c11d82df02ae20ba1c5c2730012003421f944516b600543ba8033189e45ec70a94951b6d09ce004806b002a1dd43928643068209cc10081ff047e09ac701800d087e1c941a08c4f288a2d6c01981bb081e15044f88e6128464422139c06b0e4a00243ba83410d2200543d686a30c861904a0f8291074230843ce81bb00c632d42fa8b2c802b1eb400a80c18f56143200ac7a50012003421f944516b601ac3ba87ad0eca00cc38b87230d461c9434886430e1e09cc0cd81b10ba60a542e093fb08e208048ab81fd063604aca188d2b00ce01cc0608c150a8203348b8829b10820e2c73980151c9511c6392870f0e461c5c2e093fb001a10fca228b5b00660cfc39d8b2522f61504a0691bc866f0034019898884e701ac39280090eea0d043d687170e46190c320870f0ba609cc10081ff0036380c0568dc3196a36242ad85c084e7002403587750f5a003421f87250682313ca2286910d321be45ad86a3052209cc2c68471003209f419b44718ba601ac45f85e9036d0cde5ad800d006618fc320930908e20cda1d0c00d1676571c59342739c7622fc984801904fa0e82137c26f04e6346a45fc6430c82174c65a81b68b1700e42a0820880d7162c31f8641001201ac576800d006638547658039008a11e43ba8aaf1cf5164e45f8eae8b1706cc2c9406b8b1601aa2c9c423036a2a1c31f86410012245430f806b15da19bc24b8275001a10fc32181cb07d2313c1008dab04fa164c0b1940d041128f638b87230e3a190c387923b18e9262613e91bc80331c941a18018922b108c006843f0d421a4462581b516b618fc320800904ea18840358aed0c86072c1f48c4f040236ac48a8045244e451c4ad491584fa194e006843f288a2ec2328ce730dd2392a1d0c63f0c822bb40068033066f2d3c8de427d82a2055c6b842758eea0026004855e84132ec400641af8072064a0cccb4f0fbe34aa0c9d4611642020c13a891482cf00e4a158c0d28c1042e2ff8d871cee38b40c98d32803338349f28972801300240b38b590216006420f81bc815303540a7800f1dba38bc6db8ecb0ca21fcc9994019801250dc006843f035e0664214801900b737ac936935b1355006631f8643021600240d7801907224f34095805b286a50dca23800d006610fc01c93dd19223b7200cc7ad001202a400c917b0f3a082400341998d4606bca1b86912c2d042e00480a9036250dc0d98e07085254bc1cb8cd5029e08244f883a101aa28f2054c009286e059c3d6800d087e18fc321864104fa0664085956b0636))) (q (q (ReplayFast.packedGroup 6 0x34019843f18321cec27f826f1356442402291468577005400181ff03622c8c0cd828d150e50dc02d8c1904760b1c63980d5041213f40a7428d8012003421f86990d22228c37c82210d221a6437c86a3052a0024a1b805b1832109411d826f0f621e5c49e828d02b2377c76887151d590a36a318a87001a00cc3e0878923d249644a793a515f902760e491870139016e35186910522003421f805a83ff06cc001c015000600162e581fe8007000c00486990d22001414682bb0dbe52e215dc6a30d2206ac14a80090e4a04f41a2842b06690a360d68004827b1c943218593040100160018015027a1a4434c86f90dbe0014529828d036d04f60018005002a002411082bb001200540018005044205bc16e813d06872dec0db42dd892e166a09ec003002a04f43518691000a0a4439283450006002400a8b51164600542f284c907150aee5b18e03015a067c5a88d88827b125c9b240058c8600141f491c8800b0054001841f036a19bc004800d087e1a6435186910e760a4c6d580050df204f4238400588220024006843f0d421a443d88005222a312a002c0090d3216443ae84c08007175400a80090d461c943488643000600140d58295057610ac1a082010583507c3d3816a85771a8c348829503860024392863f0c8610ac1a08201283e086c15d84e90c1222bc47b82c10f4234148e08b6a858300240b542bb801229fa002c0050b9600540ffc79b0be9028e5b186990d4618fc32181b726120b14aa48c4d286a028a002c003002a0024002822103fe0a362d68ac283ff1a4434c8009002a000c00282210df20b1c06a800d087e1c941a08c4f0c8606dc26581ff261208044cd941f051a38446b2891b1bd50a3601c833683ff00540048003000a08840db86910d321be439283410c8646240ff807b14a5088611087b0800b0054004863f000a16b4561828c800b12d40018015036e105c00282c709960354639850d05762d8c674826b015a0c6ca299431014637f46b285dd1b7d0aee37286a30d220a4498491d1189a028c6f98dbf1c020b7469f40a3896a00340198588800b005400181b7082e002434c86a30e4a1a4437c87b1000a0d141c68b63235e02b42e98d890eba4eba002c01500121a4434c8b5b28c6000c59181b7082e12d400680330d4633a414882bb0bca02bc9ba8b5d28620b0407e9465000a50d408780a30f8e46f45a042bba6121324002cdfd28920aea001c015001a10fc3218787036a06840d68a8705d20b1c1f483e5040236ac00185c9158609c2001c41f189e12d4260859d068607140228003000a2004a538dd68687035419b42e98f0e0d0a113c0090435028ea158d64802b189431081d50b9a518c2fd8009001a18fc11380a30366066c1cc8429002a383468b8b251b7e12cc9be80830fca09ac44040158072056ca3185fb002a0ac4a47840f13e21e22173cb25001a10fc9708b3105ce256c17443998b9e0d0e34886990df209c6004863f0519028e11385cf0e4a028c591827108520d04aae88570f5e132421242718d461c943488643052a09c41a0820109920d0a138c6910d321be435182950e4a2d8c21283450991028e21184b5044e518c2fd800d087e190c5ad83e507d2080420f87af0e7636ac2af82db039e000c908939b100647a405280a304e24d8216dc0090c7e2c0c1cc422780121c9432181b50362089c97883450f5e0b662148334844f173c2e681b50362067c59185fb00121c9432187a30f5e3414113930905b20d04100833485b31a643518417058a1a242c5422796b606c425a819f036a518c00680330d461a4413580ad0522514c05582db28ca0a6c11393a905b2010c71a45dd90a6380216dcb5b096a518c006803305b650d49d4459396c60d0215dc00d1bfa3a646ba8dcf1a9a14d415d458b801a10fca108e011af2374c15d8d4e8abf0034019803927511386006843f1bfa3a4c69292e11a9a138475144258eb60024006843f0c7e4b8417387e518550e66004863f16190b6e3ea8227896a518c2998b4105b637ca00dc009001a283c518844714bd005635086a30392335404e80eb23b20332004c009002a01a403184250c5e089c00484250c5e006c00a879d0039006e2128015009a012c00487250c7e069c3ba81ad0682006ca0f894515ca251a13ac95f12ad00562128009002a03dc24b862d044f1eac28a4015801210b42af80150d222c8c00486990d461c9432182750df2106c3ce82730b16068c14a81fd22ae0e641608cd52846089a2c5c6910d321be401487170e461c9438e86430e1e0d041008c75068e095ca1183990b25161e00c8ea28abf00545918009084a10b400481ab034e1a8c39286910c860a543ba834104020d0c3d284c8884b09d42af43438e4a0d0442b875b001a10fc7288d751c4a3494970883d1ccd09d6215800880d70034392864325e2068c4898e2f16f2362a00cc00d1a6e389c7184015884a002600480150032018c03586f70c564432035c01504ea1c940358343067e4df4135864325e20064025840f009a19bc01e8049008e10ee2c58d2e8687005413a80190096103c02680490a8251641a183a18cde103c2a08df7141237aa1a1c66f001a00cc01e8049001e46f2173c00d0c8e389209bd44b00960124392955d0686507c49f843b128900660048275002a01ac0068033087e) (ReplayFast.packedGroup 6 0x46f46d5409d8006016c033800d087e1a6435187250d22190c04e80a30df202bc0d8819b11460f0c178842903fa06ba057c6910d32000c05186f9013a10a409b40a3813a000c02d807f001201343378063009600f4023804900ce1a8c39287b1002a1e5ca7b83bd014610a417b840f02ce09ac0d8843a814701240a7866f001e012c01e800d006650c48de8532813b108c174407f8012013402487170e4618fc675859912be26044be865f12fd016e001804d0092002438b87230b9a183c6758db304e90066418890913390056004863f133254a44d0400380121c5c39187250e1e0054001801900b606c40d9819b034e170403f83cf26fa161c592809d0852105419f879b22f615bc2f1409d879e161c3d3800d084a02bc300883280ff000c38b805b002a002434c807f003206c4085407f8dee028a02dc019034e016c1e780190006005400485d1036206cc0cd809d082a1e9c32180af00fe07f403d8848815f00241b0409d950e0024006843f0d321a4432186f9288a0a3411081fd04524a64a17815b131a1e2203fc00d087e36ac60c80d5170d016e00c81a7013a006400180150012003401987170e461a8c39286910c8619043878a870366066c14a85c10216105402d943703fa08048ab815b04520c6c09585d3005612c403f82c70cde15ac69587c1125a03343e291e9262e20140528b97039e17fc699405b8d461a4414a800900b630642c384ff04de26ac057821a82171c94387872300061c5c00c819b0b8200543ad85d2819b00340198e7f06b23b82057c00d0bfe49ba04ec1b1003302742168018813b006400487250c7e027405783cf035604f460c834509fe09bc4d5842b283e2a0432f8a7c815f027435187250d2202bc14a813d18320d1427f8b23099102be0d58018813b06b400cc009013a033400c83cf26fa16dc21482c0803302bc06680150006027438b86990e4a190c32081b7196a042caae8341283e2c9413e9291164a381c004800d087e1ec41b482eb0dee4a846269445286a157c270844500310336211809c815f02740da80cd0dee02740da80cd0f4e0054001809d0c864bc40da819f019a042ca0f87250e1e1c8c38b85c116460d1400485d3043602bca178b5d0b220c4c17584190f420e545568d0515963aca085c4290139033632192f10e4a0d1400482d881474a443d8409d801a00cc3518691019a027414a8a87027a016c60c84ff04de26ac242803b03fe191c3728d1b1ad20b7c0a8882d064a502a04ec0cd0006005438b87230d461c94387809d027a0f3c0cf91af0b82174a04ec70f013a1c940668003002a1c5c34c87230d22067c2e0810b057502760668003002a1c5c39186a30e4a1c3c0cf85c10146027409e40a38e4a1c3c39180030e2e067c2e080150d321a44051810b8df2132c3d385d281470054573800d087e2c54066805b00721a8c348829100061c5c0cf8015001200cc34c863f0c86105c3cc87b10ba24c2405182c5285255246268c731bf231ba066c003002a1e1c0668127083e1cec0da816b001a10fc6d581a10d421c8cae786910d321be400484c1096219bc10d847102164a640b18a50824f190c0b5820106360daca188a3d083e06d454381a10d42000c39195cf002a1e1c00485d3253212c40ad8a3b0cde34ac0c98dbf1aca38445a0812683270024006843f083a064c10d939b0bfe136c6ef419392d235fa085c10b083905ae20f81b503421a8400187232b9e1a4400a87870e2e1a8c38e870f04d60fbc1498c75068e313c5438009001a10fc2e992990962056c51d866f1a5623c49cd82dc819b002438b86991dd21ec204ec3cf235e174a001c003085a000c06682c70cde066400a8009073205ac20a81b10336056c37b819326fa09ac170850d25420274258840f001e23c41048d168327000c00a80cd073205ac0d881b3164a00e4392833f001210540ad82c70cde0664006803322f60ac4113416b8732000c06680090396557421186f70669027635086a301390336001842d0006175400a80090e4a0e2c59180cd079e17449be8399067e1e6c3d38d05057606c40cd917b164a109400785410436064c0b581ff121215dc1e48bbf17d62bc45f442bb8e4a0cfc0048334819b0e2c5918003002a0e640b381b103360aeca2c937d132a0bbc17080cd18290aee006843f002a000c1c58b230732059c451819b03620024a228033164a00e40d793fb0b2206642ad82b10a82089ea4785e8835f381c5928725067e06bc55482e6835f056c08781af129d059e1a1955d0396507c20c8009001a10fca22819f02ce4fec0cc816b05d64a846268b51001e0cdc1d04167aaba507c006843f044e0aec92c946b075a059c9368b1c873310a4001438b8846000a16ecd171a2a344401c8584857751846df400581f2125c65f4003802a001400142218d221a6437c8220851b1a4434c86f9286e088660c80d50849064e92c8193129d035613781fe8007000c0d380d483ff002431f89ab2a522acc55840d580060054004800d087e1a6435086910336035420a859128ae228c36f85d30bda1ec206ac00303622a1c0ff86a30d220a540cd8b23002a002400680330c86190414682c701aa0aec0ad82210dca0b7410081fd22ae0c6c095807b045234ac0158c150f8201fca8091e909620294699835f1a410b763518691052a)) (q (ReplayFast.packedGroup 6 0x272a12fc5cf0b8a293412f85cf0f5a042a12fc5cf14e9089e1ff923e84471e944d742218c721b44346420993fa2cac5384201921a2f720ffc5e71445000e00189c883bf000c78d41d98006114a0e7c00311d1072e0018780827f000c09f41c980064f22047c003011d06d6001949e835f000c15c41ad800626920d4c0031ac10696001876c8227000c08940958006025204bc003012d06860018c828333000c5414193800654220b5c00320f9059e00194f8822f000c08b415d800652fa0adc0030661053e00188ea821b000c086413d8006158209bc0030d55049e0018728824b179c2899218821729c40858a231156179c4a0410b9466570c511410782ba2ddc3c78ad0820710cc23040d591ce1a0a066ca8f14d503160019261293d03061e98a04815f278c1ff89be8157337c5cf806f17bd02a629a90f4813b34042088d40813727ec1fd89e881170e34156407f8daa0caa035c7351345012e2fd896c807b15fc578403b81f21bd201cc7430e8900d63a689b6803709ec0ef40198e6612f200bc6af020d0056adf86810cfd003e39984b6801b1ccc205400987a6186a001c009000601a403280170b36026c001c017002a000c007816d00121a64348859b085a1b7a001c00900060d84007816d001a10fc2cd84971cba3b5403f890909ee13ac6344015801e000c006843f002a36bc0d1803c802b000c76e8017001e00540d2818f0346378c00c86e5085a000c69a8e9d1cc200ec025401985b616f400d4015802e002431f80031a86086c0068edd090600cc31a8d8b002a14d40aa8019006a34d42598ed50dee398401d80dd007233944bb8c97191e321c96687c70c8a1d44081899e807310ac007403580063b746c58155001a14d400a8483001e00cc0c881a901de00e46f18273020204f409280ad0fc6514c724957d006a10ac0648ae908364c42025c0dd099900f6001800d087e36bc72e84b11dba003c35086910c7e19046c580150a6a05544ef8ecb0dee027401a808b295d00e60078003035201ac74e401783aa003e0018e150072005c004809b001e14fc2cc400f809a19bc024800f009600f4001800d006636dc7248ecb029608c4219864d00b70ee43dc40398006385401c805b002e0024006843f0b22182c94c853f043602a403e8ccf092e3b2c76a8b2d008a10cc5a88db7029602ac72e80ae815701140068003090a00cc31f864309d612cc22e8d3510d61ee411e823b046e02ac73d8e611c5e2cbc11140af801a000c2428e1500721a64348864300fe1be406081fd2a2e02bc13582e51a6a50dc950840f11e103060068485000600cc21f91851c5e112c11b925a815f000c51e9517038102a60068003090a00cc31f8643028e05a40b781631b1639ec6db80ff047a0a641a4835304463922051c24f17a1016e006843f0006016c25880170012086ca0386431c2a3b7401c8159058e3b2c022809d0a6a362c3fe84bf16ba072407e812b040202a204ec003001a0b6c19d86f70476398202dc003002e002410d9407001a1c5c39186911dba0b1c04e80a3079e02bc2bc85350b7a111c6c58cb900b615c2057c00d0006005c004821b280e385476e82c71d9610cc022815900721214019843f0c860b6c37b8e610476018442e844d230a08045b1831b19ca0302051c003002e002476e800d014616f42238cfa8147003400180170012086ca038e151dba0b1c7658433008a056401c848500660b6c37b8e6104760184431885d089a028c29f92cd0cbe1182051c003002e002410d81d91db902760018017001218fc10d94071c2a3b741638ecb008a056401c800d090a00cc38b872300fe00643f2834f0dee14d42de85711cc2362c33a823b22f638bc18d94370181026e6a8804d00960124001863f1c923b2c67c8b1280b70fcc8bd40178f52005c315805a80ff002431f87e5185654a4619405b8006005c31f86411c2a00e430a825f00063b940068ed5090217ec34c86911d9610cc26e82710dca1be4280845f10fe19348f68e4925421f7c14d80c51ab5005e3d780168033002431f8c0a802f005c30c82c700063b940048edd0e2e1c8c2b58ecb0a86165200bc003001218fc3d18d051c2a3b740ac800d090600542fd843f1cba18cc48485d5003236dc00b804108ae157c33182310c9e33ba00cc00322f60c6c01c85fb09fa39ec6728e28802f000c00487170e4615c467c943a802b000c0068edd1b1614d416d40038012000c03480172972000c00c85d10f4e005200cc0031aa2005c004804d0096019c35187250d2218fc321805b034e06ac0d68195078610b414a81fd068a306427f826f021e24cc54f8e46802b002400c8014802f000c03280690012016c2cd80030096019c321807f079e07f4a23866f0092003c0328063007a01a40068033029e1e1c2e88017015d01fe001805b00120194034859b0006016c034809d0136028c0018049029e19bc007804b007a019c00680330d461a44321943100fe06c414a81fd015f46f4592407f8006016c04e807f0f42018c034851480ff016c051800300fe0274024814f1aa200243d880af0b5a17ba057c003009650c4026866f0092003c0328063007a019c034800d006610fc35086a3036e132c8de801704d610c2051c00300ce06d451e84230096511c024814f0cde003c01e800d006610fc35186910526) (ReplayFast.packedGroup 6 0x335c5828baf05c21fe4203834702ca0afa24cc5cb07090ece05587a51946199464940298f36094c51a80290ba20ecc3cd82530f4a138462083ab98ee11d467e4029876616743cd825301560fd435f802919fa138424c8c41075623d224cc59d198e23ca1d9c79b04a60ecc3d4840981561d9410d93b309ee1eec330840911950ece3cd8253015613849d983b30ba2301a1d9c0ab09c24ecc2ce879b04a6284c3b2879b04a6232c1d5c6bf0ae602dc1fa8c9f0e261c2c1d5842b083610b4adb8372875755940de410d821a045c0db434b917221e435784bb0dd6027c16592be84a71e941d9825313f50a562ed88f317d5094e1d989d7069602ac36483f50d7e0bf43d4821b1496176c129849d0d5e13dc1438879117212ec0638b07013e0b2c14a824b12861c0c37f801484a7086c2ed82fd14621cdc28e82530a22086c1d583fd093223644e24499970630d44708adc875714742ed88b30fba22ac0b895af0b42126460180ab0d920fd42e880b724e206f427481c325d90d2e05586e507ea1ea41ac86bf07ea02ac1d985cb114e1ce43d484e114be283c36487790dca12c427b8a3113f62884623850d0b3e43541d5834a8767136c51684db09c20ecc27dc28914350ece1d987a909f6136c50544fb81561b941fa835887670ecc26dc66501550ece51684fd09f61d0c055876507ea1ea427085bd0a0257d4332803d11fa22b46ce837d0402141c2e880b724fa23645ee8af70e161c4c17e83b302e2136a283c0ab1cae2fea280c4e10bc2285a27ec4fb015619945a544fb815613f4280851d0e5e1d0c36487790f5213842de89870fea176c149806711fa0c1427d888b180a14e2280c0ab09ff199458e44fd8a3a1cbc3a180ab0d921de43d484e10b7a261c3fa88fd0e0a2142055c0ab09c31e9426ec7a9043511261ea829886cf08fc39041b5860e0f6c49681b506ce0d02055c7a701550a663b1813e851b17ec2de820b0af232aa09cc779027102ae2fd83f50d7e0a3414c94910ba202dc93e82e900521c2c389872b14d61e6c46c8359089217ec5148cdf169a2f7c0558af90b7a07343a182fd0daa0ecc3b5817106fa136e0de81bf083656e21a5c24b0d0a1a2c3c9955f11fd0a661468a2f141a2924453873914d61e6c5378289143d0a363cd8a2f0f4a29ac39782990ef60a34a4889f914de262c4ea428d945e17ec3d28a6b0b7a0a6428e8a0d06962fcc3a18b1704160a341be83f70aa6070caf2434b893a1cbc2fd85bd0a3a1dec53787430bb61fd414680670aea0bf418280e318090a66517851d0f4a0874a768a6b0e862c5c2ed89e70e5e005417c834b05324922163c10d025d06be07681ae818b0e34af883710ec624b205fc3d307b61e14209857b08060b1c1c78265018a02fa19bc42b08360cda266c6c7205e0374786414f8d3e1a5c076814e89831b5461e430d821a56a200ec01d06190d3e00e834e85cb007417242c7803a0b1a12ec01d04b9027600e809c800b007400244bf803a2c6225ec01d154503ee00e80fa800f007400344b7803a141a1c9c01d07250de600e8378896b00746f4449b803a299a227c01d089d11c600e885e88bf0074528445d803a3252229c01d1959111600e8d3a887f0074680443b803a34b2219c01d1a3910c600e8d0e884b0074681441d803a337220ac01d0a11103e00e8cbe8817007465b43f1803a32d21f7c01d19090f7e00e8c7e87ab007463343cf803a317a1e5c01d17510f1600e8b7c877300745b343ad803a2392015c01d005501f600e807c8743007449b42d985b2365c58442d9952a3ed213ec27d21d6180c873427d8bfe2fc2034d0e510de4132032c6c91ce1007649487a90039018e2ef8ab704f90076031801d00d20192033c3c50c09019628a87a712510136897878c808f0b6412d8419052e067c975401d9252011c026879b003a172c2fa404d8f5224a2024c3e926dd011e49487a90f36241c3d2804904361e94023404980ca018c03380691255011e026804900ca01a42cd856d008e17847b383a112f215f44b743a18b7a15e44c042158d9608521ccc1bd2c3a0702110c49d04410e5607980b887174e4ca4889d686d728143ff430d87b60c340934361a14642842ff902485c71b2c24d84ed09cd059698c825705c6468c90f9229102206f40b28abc86b34d74af18493016e4d549f0861c869f10143cf9244850f176c45488ff050e16821a1c8a911fe237219dc21b0f4a295a19bc0c1031e4a9219ac111251d0bde084814129e60bda198c33927950cae0b4892d19aa04248bd91650aaa04fa192c353062f052c97e431382b258c212bc28f1852095a17bc55502b500de11e803685df0f2ca218c3a85d30f7c17491b108320c52174c3df016e096c28542e7862e05fc92442e587b6344c63e83f7053107768a081dd22fa564a152c2a522910b7e24995e30a190b76330865d17d50b6e24b933685b30f54a9242c787b6343c162c3d325910b061f886bf29650aee3ab81a085631e9c50682b10573199450542b18f4a283a0b0c57902c10a660b887dc85271474146c5db0e1109f68e08a648443088445588ce82c322ac3de88952802181c3028161237102fe1c680be84bb097449d427b803e032a13ac51f14f627fa139c71306e5089e3a786d5044d05ae0b5922b23a509c63a78b9c84bf1e8c12f426f875e)))) (q (q (q (ReplayFast.packedGroup 6 0x2c2c20c87a502b61fc43cd82cb033654b45ab831b295a196c0eb8bbb007219945398e0503de2b2c03283ff07fa1abc5ba41ef808e1afc1f98009033654b43cd949102522e120ebc6e50a1a075c50086651c09075e83f90e3217e00c41af418188524e3a0b2c2592789022e04584e0822710a419f4035806a28ac1588cd102ca339a01ac113006a2f6c5e98be311e62fba01ac6af0fd21df40c08035172205945d1418199ae32f467a8221160900d6181877d030228a46578733088e00d429d418182ca197464d41658dce223455f41139862197461c408b808e1afc1f98009033654b45ab949101560fd415881d70301002635f804716ae524405583f501160024060833d03d6044c0b282b1030213840ebc6af09ee075c72088d1001e22dc5c98bd511ee0f420ebc4f70d9228a424e925f050e2f2c415834b15d5060615886c909c206045148d6d18f5060627b86c91c8232a45508b9482cb044c02380ab0d7e0fcc2e7879b16ae5244158816519ae324c6738cbd1962233c27b81ee82cb02ac02394910d7e0fcc5ab879b07ea173c0458009067a07ac08982b10d5e03040b281811452320440687a51945044e02383f500120d0406080ab0dca1afc1f985cf0f36022c5ab94910226280c0eb8c23184e2e146038aff055215dc40e41d789c2011ca48811314062d5c35f83f30b9e0fd4055808b001203041a0833d03ae1ccc3bc82f903d607dc5bf87f50e861e945c141f78e661ab431b87790e9e1fd45de83d111fe23f4480920923e21ef4324852f0b65075e5018c251702306c3a788ed17fd044e02383f500120304045811303ae07dc5c78bcd00de1e9464741f78156011c5ab86bf07e6173c1fa808b0012030408986c903ae07dc27b82531736176c24e820b0f760a1c1a587a515b1094e055804716ae1afc1f985cf07ea022c00480c102261b240eb81f70e9e2a6c3d2820083ef28ac5d28ccb0e9e049463041d78156044c02383f500120cf40fb81eb0182265435f808b16ae1384083c6370d921abc27b81071452127414388791172250cac780c704964b7a083c4f70d921abc4688447001e22dc45e88690cba23dc43d88d70972031c04f82cb015a4afc614810709a609c48ca411381561abc02383f500120cf40f580c10d7e0fcc2e7879b01162d5c3d2821b009704a4025800f0e91012e3328ca280130fd402386bf07e6022c08981eb03ee0cbc025800903ae094c3d280ab0d5e1e6c35f804707e6173c5ab821b02520a463328ca3001e3382129c6bf008e0fcc2e78b5707b602ac1fa877f0f4a086c21480ad07aa049c3a0875f16061b243728a9b04021994a948cd8815b008c00f80ad07dd075e05580470d7e0fcc2e781130096002419781f707ea022c5ab94910efe075c12983d50a4e14a4056842907dd094e501837d0392086c1298b1717062f045a28c2c84a708043328c1e83af011ca48879b07ea022c3d28b84830319dc007800d0af232ba0b2c63714562f9c5d38cb3194e2344399877d0ea60c0caad41298d7e011c1f985cf0f362d5c66b8c93081233f2054c733231a14da025c6bf008e0fcc2e7947502260cbc0f5879b16ae52441ed831b01561b941fa826b0efe14342f185ef02ca3e9c86b80a92202055402594690251012e2f785e30b7a15e429a90f5056e049c0e487410e32012c0928caa815328ac10d87750392440415b80a882cb178c70282b109ee13b45158aef18a9044e3d2804707ea0d1418583070e360f74038879b0d7e02ac3fc8429043e54343728655156901de089857080e3011c1f180470d7e0fcc0fc83f503620bb414740478f3602ac3d2804700e2296a023c16500520fd435f804680e305940148071258e44a49a0832f032a3762038c029088a1ea41a385f505d201c40b2821d015653b43d282e707521b941fa826b0efe101420b841b0832313c4ba80ad28ca067c0d8924926f21c6c9a0802b1d7e196403b929926aa11b473e8e811d7a10046c2814303ae28e417782c31f59059601494ed09c21ea41748445075202ac37283f504d61dfc44194f507c2105c20c8975032e17d4286806d124a39f47528e811d7a51f43f082ef0dd23fca014c2e104a61e6c01480ab070a0fd405582530f3600a41708499193e1c4c38887a90eca059414d86e509b62bfc28683830302105c20d840d083212fc148834715ae45ec1904291aa4e37720c0c0ab04a61e6c01483b305c21afc1fa81650f52126464f870b0dca136c1c1829b0eca16f42868aff0e2213f4280850706ea10a41478291269a02cca3282590b7e0e4c1f8818108ce48844c8890510250dd6389870b06ea45ec6ee450784ea4392280c3f504a61e6c01483b302ca0b843d480ab0932327c38587110e261b9426d829b0b7a14042868aff068e141c214802106e60e6413a90e28a0f0d1c1fa829b1ba2091c31394651025140614d842d25ca14041a388128a030a3c9a681910b7d13f62c884bf0bee438c21595312bce16ec13a847303c1136e372835885c302ac0b286cd0f36094c01483b30dca0fd427085fb0f4a2fdc6708cfd0efa0944170835918810b862cf8c7682cb094c3cd8029076602ac37283f50d7e059427085fb0f4a338467e8b110b9623643fc8c4115fe1434038899282cb094c3cd80ab02ca19945f7416581561e6c129802909320fd435f83af0cca) (ReplayFast.packedGroup 6 0x18e4106820f05360d24064801f23ed014e93a80be80971b4c2f084e68073149403b93ac801b29d43d3800c80331dec22d400f82e215ea006c59d14ea004c53a800d146a2fcc3d284e117ee4ecc5e4400d946a00345b78b7309c21e945b893b316710036537800d0f5229d2006c00f075228d45b2800d0962006435b8ced157610dc12781ed0d5a0bf445b8823106a35745af832d134e199c334812100950066356800f0072014c411801903da0f2413b4053946a138417e851d16ca18dc3bd8052807328d400684e105fa003c28e8b650c6e1dec01c8053a35a21143e495af0e8200342e8800f15ea0fb43898a9103da0f249c9907b07ee0d1c9df909106e60d5c4f640398d5a22dc6ae883505fa12c400c81ed07920b5416b9119065a199c374853502420aa44b5804a80331e943328ab8801f002453a400d94ea00244ed87350c6e1dec00c8a350a3a00344b2896315162f0c35a81ed05fa0f24127803900a6488c5af82790476012c00780a502421f44196890f103620e441a8173241221143e48649272611043db81db06ae0a84035405387920bf40f6851d0e6a209441b822506521d9c0338c408097093c1e482fd03da1ad428e87350f8a1f44025805304f220944118837044a211419493930ece0d4473a406b8c960842029c00f0149012e12783c905fa07b435a8735121e35240ba80a48073147424584850151003e1e48083094a00e2006c019146a14744ed8735088e003c2fd807103da014c1ae8aef001a22f401680a1111e012c3d486b717f2269c17e806b098e151475440719576276c51a87a9001f003c55584751521003e35981ed00e2003c0fa401993b6284c10e801915763294038c1ed0d66003c67640199366284c0ea83d7043a276c65281ed00a62a4c45e817110f6223c00c40678f4a310a025c51d088e2afc0aa85368073147412782fd076a213445585a4802700e402580130f4a1994518404b945a004e3d284dd00720874033801300961994523404b8bf616f439787430d921de428e89870fea199447e870510a2274a009c067043a00e4364877907b21e943cd8cc713ae2c1c025878d11fe23f447d882911164694038851d0fea355495b85a105f60be418082ff02e2128c252927325b20f0c664894d159a2eac12d8013150a207c466865d0cd2083a038c7a51495012e3d280670072292c10e874b0e9e1e942fd83d9075201c414d94eb12f6012c35e834e80e3087437f87010d920f643d2807129da4b649648e6f02e2092c16484a1144101c63a78cc9116622acae18b8880cf08741ec87a50612369403880670e821d3c48f82e51741019e0389275043a00e46d287a50f36331c4ae88ff1052332404587dd02e254b403387a507b2087493a8da500e2332404587dd02e24de418483c30d3e322401c879b198e257447e889307b610cc32b8457226e28fa045c7a5149601c693a8da5043a00e404588fd0bf616f43a18e5700e1022e3a19195050602ba038c5fb0b7a1cbc44588ad0cca36741be80c1023a14e428e8c5680cf26bc4e2958d13d1012e10d85db0a3a1b244eb8b0705f62e0c4798baa80731e9c27085fb11b608743bc83d90f4a29ac01c87430e5e15fc524851d0fea2c5c4de82f906fa221c29c811d063a0d044ea40478e5e1cc43968b3c807300e40e68ccc8073176c19d40358e5a1d0c28e829324a626f406a8066802f02c41f74009808e524415880ab008e1afc1f9879b002e00240cd952d16ae1abc01a87a509c2265c09481eb052100d605586c90ef21abc00b86bf07ea011c1f98009036205942e78b570efe00d45148a2b093a13dc92f828711721bac16582c1015a092c33d844918f500d63d28035008e1afc1f98009033654b40d885cf16ae02ac1fa821b253a00e427d8cd2807313dc2ed87bb052a082c1fe8b00806b02ac00b80470d7e0fcc004819b2a5a04742e78b5707ea1dfc01a8039043619944cb81eb15b62bbc5f08afb18b6094409c4039888e1ccc96081d903d61464ab940358d7e0fd402383f3001206c494e40178d7e0fd402383f3001206c494e87a5008e524401a8a03002e07ac02586bf07e600240cd952d0b9e2d5c055821b007216f43328e5717fd00d6023801703d6012c04580ab0d92002409583f50d7e0fcc0d8803507de0b2c0b2819b2a5a173c5ab87a50436041c063820111721274143404b8096005a01ac017006a012e3d280470d7e0fcc004819b2a5a1e6ca488b850d7e011c1f985cf043602ac357804703d61afc1f98009033654b43cd8b57009500d60048047002e0ccc0f586bf07ea0fcc0d88165033654b4095879b0b9e2d5ca4883db01561dfc364808b0a4e049c3a0875f0eae086c3f286af020e00d453982010596127454d82c1050e322c12589b880732e0c6168bc1060607da01ac1eb0d5e13dc08380650bb6080200bc6bf07ea011c1f9800903620a3c00b87270225005e35f804707e600240d881a72922173c05586e507ea05943bf812d051e0604286854702ce1fc43cd8a27059604ac14b825d0496559c038821f033654b408e8b570636056c3d284e1079610649108b0b007210f42338469006a178c15881d715b2199400b820080731afc270804707e600240d883f5051e1dfc2a38165025a06040b381a700e2087ca4885cf01561b94286956702560a5c12e83cb2442)) (q (ReplayFast.packedGroup 6 0x35cc0188e870c72010c74b84830bfe14d402e8ea110c2217443587eb012253f46e680fd2352004429f81031d19010e02a80431d2217ec6868163092e47dc0ae859a8087015402d403180aa01dc7488043006237ec02dc6030c023a5c44d8ea080630154973853f02be010c66a8d73005e00c472780771d22039431d86390c6e08ec24486e9015619c474b88c30bfa21ac75084610ace3a32021c0771d2200c472786390c6e010c45a823b09121ba43384043913a015402192e70a7e33546b9802f0062393c03b8e9101ca014411d848901563a5c14586291d35010e0188e4f00a237ec02188070a05010e03b8e9100aa18ec4388043252a226c29f855d1d42534c746404390e2015466a8d731bf600bc03b8e910062393c028863b0c723a5c24380431d1a016c2308e650a7e4eba021c04300aa335474d94ad099e06da021c05500ee3a4419a924f28fa46a46fd8e651d2e14fc30184870086227c42d80c080b708e4070804508fa016c8b88dad0a7e1f9c2bc814501fa53f202dc63b0c7211f402d407789263a6c2628454807733546b9403180623a6c262825f0075010e028828b007f097c74d403180ee00c401f853f1bf63a4474b8603090e038c74b8dfb00a23a6c12f8568807f010c6a5803f00aa28646b9802f00ee37ec74880311d2e180c07184291cca0144a888c648087015450c8d7300ee37ec74880311d2e121c07184291cca05140178055004a0acc71c8043045e37e202bd2631d1900c603b8dfb08523994748849502c6038c02a80510c7a18ec11e84890062388c122807d126203c46a58d23007e00b49b8808101561ecc07e8140806308f402a80310156386c50c8dcd1ae6015c08840778852399402a808b1d2e12541e280af047a091471c8e23252a00c431c863700ee02ac5b48872811703d40af84291cca3a44028863d0c72121c0458acf00fa38e411482450086388c06080311186228442d80610f96244406c820d1a46352c14d94328117121c0af80550c7618e42468e8d0182230c43584610a7e050a02ac0bf1c7208c406a8d73005e022c74380ad017e38e402180551d2e0d24028863d0c72083c3e5881f0142091c0618e4f01d63a4424393710f86348c06c93191a9503ae24980f90c21030e05680a1048e0d2431e8639017e38e410787cb100203546b9802f01163a1c02180551d2e0144a8c8e91092633043088dfb01e643f469140a180aa3a5c24583490c7a18e405f8e39041e206440786371c46030c05680d51042228440f8d73005e010c02887c30ce20b5c05040d5815a02fc71c83490c7a18e431b810922f64d4418d8e2304564c92045c0ad017e38e40458d730212035411593511c45022e02a8e97090602b41b18e83017e38e41a480510c7a18e429a805d10ce217440f87eb041e084c116829b054e393c6a580eb24a2022a089c48300b9044631e8637064607ca06ac3490c7a18e405f8e39041e1f2c02180551d2e014401984830f723a6c0d381b11bf6036c69140c18c7218dc3b4823d091619ca05fc365015b399402a8e970692014431c86370ed208f424580ac80bb18ec31b85350899015602a805d017e38e41b28e65055a08d41a38e22817f08c402ec0c1017e0d2431e863900ba38e410787cb1032010c02a8d73005e18ec9a48dcd02021ed404180d51a45041e071846a81ab4d246fd8d73005e058c0289541004e06ec92e8e8701aa3a4407184810f71035624b933e818302fc1a4863d0c72017471c820f1042218c02a863b0a7e156c2ae8ea11d1a534c2328e9109c6352c98c9513036d02fe1a4863d0c72017471c820f1042218c03b83490c7a18e402e8e39041e206402180551ae600bc31d84731b9a0404058c7b50106348c052c1ab1d3501761a483651cca02946fd805d0162188c74d40b180a218e431b85911cbe1d9423b80ad8712212c420405d814a37ec1b28e6500aa35cc017834900a218f431d86390a7e15747468045015a3a1c23c846110da21cc40b884300ba3a6c0ca81ab070e3734691811f01061ed2056c495015902be12083c4815b00bc0b18077015621cc068884300fa16e411f8e2281571574746804500a201dc23f94c6814b01541b28e651ae6058c1a480a901563a1c24a80a521f620044358076814b058c05285968157058c05483651cca01546b9802f069237840558765008a4f5c74640ab8152014424291bc8153038c0708e911c9e090423840a58eca3782050c4291c9d022e9978dcc80ef18ec31c853f0aba3a3423f846080bb18ec31b848508990156686832a80a318f431c805d00a237ec0a88157029635cc7328da300ee0d241b2917b1c724c8c02a407780a237ec0a58da302a235cc0ab8e6502b23a5c0a38d0d05ed0146028842b1cca054c0a68d7319aa368a02ac63d0c6e0152028c0511d2e055403b405586360ce402a405180a2368c0a480779ae601c60d38e9a80d7020c033c1a31a45017e0c78dcc80ab07cc711405186920154028805d0c7a18ec31c80671a96017c07e8111021237346b9808702a61ed4732881906ca083c71c405f8692017c02e81471a1a18f431d8639276e4ce48b2853f0aaa3a3409f846110e6207c107806a80cf017c02e81471a1a18ec31c80e904f64edc99c91650a7e1554746813f08c221cc40f806700d738e41b28e6522f6054c6b940678c7a) (ReplayFast.packedGroup 6 0x14431c863711861ee406d8dfb0c5a011434d403b806205a4017822908e2393c11c82331cca242c7114031805e008474380111b463a5c02e8e9b2a063a3423e8059034e218c6fd87f703e2016a017c03b005b00bc01680311ae500ee74880571bf6038c0108e870022368c028863b00763a8430080551ae603fc0e3880110d61fb471e8087281d015602a805e807700ec74b861500be3a6c0cd85ad1ae617c401d8e971d2200446d1853f0aae0184746405f9b9a019c0418d2300be1f8c3fd80571bf600446d18e9101c60084743803b1d2e125434386fb0e063a6c26781b1295a35cc746809108f6018429b80710a96221c75091ad108a18342d088b102f639946c8959c80cf00446d18105008218f431d87b500bf200c02b8dfb0022368c74880e316c1015e0108e8700763a5c24a8e910022368c02080510c7a18ec0b680571b9a04140528d23005a037c04187b50f661f3402f8d4b01d201f411487c108f6528ca838e8c80bf00446d181050141015e0108e8700763a5c24a80111b46017c29f8e5f0c2e3a842a5805680bf00446d1818f1ae603fc01780410c7a18ec46287ef0f6a0644691808100bd018631d863909f1017ea748d4a807701846fd803b1ae600446d18067020a017a033c0611bf600ec6b9805d00ce063c0358dcc80cf00446d180410c7a18ec31887ef0f6a00b403340a181b2008474380111b460104028863d0c761ed404587ef09be04d4043ca891d1900ee0108e870022368c01d8086811718f431d88c0810f00446d180ff005e010431e863b118a1fbc3da8e9b0356348c04080831a9653a46e640619d22121c0718603010e01740308e9a810f014440481c680c3008474380111b460144431888500b20a2c74685cd295901760108e87002200ec6d140598c7618e42a48460807714fc2a48056804318ec31b802100763a5c2418113089635cc02c803b1d2e008474d81131ae600446d1863903363734082805d1d1a097c030405da6664dac02e4061804200ec74b81131ae618ec31b8483089612c474d81a71bf600446d1819b1b9a0414019804100a218f450e848f13de352c2878d231c9a021c07c87b50f66393c3ed87c10f9a19ac166959a8077008431d863700c23a4401d8dfb01ee121422584b10dfa3a6a01dc0611d2200ec30f8e9a80770184748849700760dbc732403b9d3618ec31b80210142348c01d84b1090a112a01dc0db00c23a440088da3007635cc07f8033011611e47468a1d1a96110c08a40a180c23a4424b8a52811700446d1804100a221542778e4e80c3008401980111b460104028863b0c7218dc240844b09663a6c69180611cca06ac6fd80e301161d9411e81188117008431d86370902112c74d84b31a46022c0cf8dcc8117008431d86370902112c01d8d731d3612cc69181ab1bf6038c0308e650022368c03885910bf64f4c2b1837f1af501c60088da301c618ec31c853f050a47fc74686010aae3a82030c63b0c6e0084240844b0966348c74d8061035637ea030c0e302de18ec31b80210902112c2598d23007635cc74d80330022368c02080510c7201843b28119045208c411d82371c72393c71180f1165e333c0ee406181c605bc0088da3008201440cf8dcd0e1a1f8ca9f831b21f6200440287ed0f8a0c5c1148349074d00ee01080330c7618dc0b48485089601c46fd803b1cca01640088da30082014431c8637000a393c11d80e100c2228403bc6730eca0b6a01dc0711bf618ec31b8021090a112c258803300ee393c01d84ef1d2101de11c80111b460384a4a405b8336373202cce91007712cc018cd2303623a6a010c0311bf621843f680111b4600ec74b80211ae605a402c80e101c602a402d8e4f1d2238e46e68005064a399202cc0311bf6205c401801116c2368a010c0311bf600ec74b8817100643ec0188dfb10ba1fac43388150022368c02c80e101b6038c7278d231d2200140918e6506363a6c08884cb0042388a01dc0311bf621743f580111b4600ec6b980ff0a6a53f202ec5490955016e06d81971a4501560cd8e9a8077218401980111b46010431e863b1d36066c6e681050f66020c0d88d2280632184019803b00aa3a5c29a80311ae5015624288650fa2217443080330022368c02080510c7a18ec02a8e9100b6034407a80e901de01847278d4b1a4608c411c8233014e020471c8e651c4609ac3d9833101fe35ca02dc0551d2205b4242886110d600cc0088da30c72016c74694e309563a8429f86170bee1e742c8405b90ba219c0088da30082014431c86370922333c114806101ca393c567840f048a38e47328b691c4501560b68867090a216c31c863701ee125c316807d0b3608a4022c7650ce5010e71c8e6509ea388a01dc85d0fd600446d1803b268635ca01dc861006600c60088da3008218f431d81a3031e348c6e68083020a1eca008c0550076015400883351b9a04040188e8700a218e4973853f008621b42558e8d0aba3a5c29a935f0225010e02a8011066a373408080311d0e00cc31e863b102e044c74b855d1d1a011405840119bf600c4743805500a218e466a801100863a5ca3e92951136157429f8ea11d1a11e4081833b10d606ec400861f020e3a42021c01100aa33546b980311d0e0144241853500ba205c42e88990fd6160c048853f23523732008c05519aa))) (q (q (ReplayFast.packedGroup 6 0xcc00985d1292249f40238bc70a3a176c53586c913ae0bec1fb83c918d607b483d8347277e00c45c4404b8f4a312200cc7a50f4e29ac02e80090096003436487a914aa28c409286ff003101760048e6e8097003401980130f4a1e9c53587a914aa19f4345807b09e20214154828700ba160443e88b90096085404482a4810b1e94051808680f72a341278bc680e71e943d38a6b001a1b24019879b26021ea452a86af09ee127414388791172563c063823b00e6021414e826d274101ce24e82870d5e1b2433d8943191e1bfc54d400d8f4a1ea43cd8ce1001a29540398ce080671e6c3d287a914aa00cc670800d00e731041d58ca2801b1e943cd9491001a33f2019c0130f4a1e9c535879b0f5200cc04e8073130a260c60f800929222a944eb8cd3104e01ea04ec0090f4a1ea452a809d116622acad78bc70f4a1ea452a85db116622acad787a50f4e29ac60788fb108e027c9c989d72922300a04fc7a5151902763d287a714d61ea452a85db181e021c47d88470f4a2f441c58a02810f1e9454c40338f4a1e9c53586c90f52295435784f7013a176c4598087093a1e4410588ab10f600cc242925f050e12ec2d0860525da22e404f870301b605640638943059608ec125826d259a0fac49c409d8f4a1e9c53587a914aa13dc364879b00e600245528a63181e23fc48088b90f7a031c56a8a290c0a0a3404e8cd90c7257e462d409d8ebe1b8444b8c5a80f7298c60740738f4a004c5f040618b8a102a005c3370f5e1bc437b86ed24ea1e9c3d080610f5602841848785000e01cc502833f278e100c0d78a1927222cdc04c8ed900f617e42e985e3098a132c266800b129202a203dc073278e1e8405087af00c2001c37886ed00f602742d883ce80f71ebc3d080610bed01ce3d080a10f5e018400387a7073a105c1cd84b70a5a174a030c7a1061201841e19167014a02843c29275058a443c37686f10f5e105c0e5833f2722483421c856d087617d2030c6f7014e106c18480a504b609941ed80a700f610c43d383bb04ce0f5435480a10f0a1ebc03084b7072a06f40db85d319aa04ac471802b027a56d421e406186120f6c2188261014e1ebc12d826500f61e9c0308c8901420c6c1d480730736281466a80990a1e4e14a60806d0016271c74581c50546200c40583cc815307144028313237a121487b407b80f607f433c40a7814a0f6c21892a5221e0984030826506123224133825b0142029c25b8415030e05fc015806d0bea15b421a87a70ba6204c0fe90851381029e95283092696063c5278247068102961ce812d1409028618480a1223e0c24050834102de0d14123845e814305a43d582da812b090c11f833e8123550c8d0408b8a3a176c4de88870e5e16f41d78b1700b214e411e82fd060a4dda043c49d09ee569c14340818622085a038c68f14ed015610f917d11bd00be8959073064e42f200ec3c1256207ea00dc0550f5e05a41dc82f305ea0bac17887ab085a108c21484190dde1e8437985912c36086c0b48471199e006c35286a9065623bc00e85590aa217d422e85b52b5a06b41cc401d80d2159441f83bc8037586c24a816908e2134400e8001065604dc0d688ef0732265400d802f067d00760b485590aa217d4910878329de061400e956a80ab1e9c03887a100a901c617a816903621ebc1dc849505e611c466787ab084610a420c87a10d72066c2c884d509ae0de425485f506560204104405582d20ee43d587af0b22586c10d849505e611c417a8ccf05d60bc421685d30f060cac21484190dde1bcc477913d00e2015424d89e10aca28da02ac5910ba614940cd8783036606c410d81690ab216ac09b80552562077c4f089dd0aca13ac2614055836606c409780551c85020e13e904b19b6413a040c763231d01de16882d322e101c650989ed1592289201cc783007101ae3be887480cf113c9d840618d4e053a023c047160d017e147850480bb179c1fc405b8a3a12b202cc77b0fe9015e3b881a480ab174c0c4818712c101460db8d77038101162228012808727ec3d289fc80830d2408d827480430d34010403f936a2c6a01dc31f1b6900c63858272805f1c9c38d895915c100b605b828f12aa317424983ca8043425c1a68fe706a64302008c92d19aa0a648bd4005807e00446d180311ae603fc0028e9700ba18c43f7863b0c7a00446d180311ae603fc01680410f6a0084743802f09263a1469180811d36352c2629500800b00140188d73005e01146fd80431a46036c01d8e8d0022368c02885fb0c26071c75088010a962912002c031005e01140028d4b0086008474387cf0d2501160028d4b00423a1c01784931a1a18b404a40058c7618f40088da3006235cc07f802d0082010c69180810f6a1fbc3ed87b300763a340178051008a23146b5959b08b20d2414d869d040e38e49c88e23047608d472780051cc901160088da3006235cc07f802d0082010c691808101a6022a01dc0211d0e00ec0174043805e0084a8d8e8680630084743802f092600c4a498d22806300c40108e87005e11fc746803baa063a6a018c03b005a00446d1804100a201143e580431c9e03743e1885b007600c40b4802f0c7218dc03b4043806205a40108e87005e124c0088da30c72001407c8471159e09140214045807600c4016802f00423a1c0088da30082) (ReplayFast.packedGroup 6 0x249a043c0051245021600287b080fb0014520407b800a288a03ac005138d01ce0028a4c80e30014519406f800a29a202fc00514d9017600289d880ab00142e94043800a2842020c005136100e60028a608053001439f4007883e001a012c00513f9002600289ea800f1e0c1cb83a50ee6001c3d6879d085210ac20b87ab0ede1dd42fb82bb0072002401282c70f0606ec0e08117263231649ec82bf008229e419d40258eea1dcc3b787ab082e10ac214879d0f5a001c2058009800a17dc01c82bb0a7e1e0c1cb83a503320e8c2ce85ad0b920c34a5680510a1a0db451c93190e3e0cbc7c3833b033a00240128029062a015459b89f3237a1f5a014c00509921f4c02040259eb6403424f8fe4801301747ab849f1fc1001e1d287ad0f3a0e5c21584170f061dbc3b987750eca0664983800700121c9c2d783bf004a00144f58a7507f6010a012c7ab0f060e5c1d2877303321dd43b79307001210ac3d6879d000e16bc20b830d067606dc5738082801310ac3ba87ad0f3a1dbc3c18397074a1dcc0cc83a30852105c3d581c9004a002403a9307000e126c2e495e700520b7c19d80830083001402089ea8053001493380b9067601cc46a84c900bd002603a8783072e0e940cc9307000e0e8c0048b490b9200a415f87d327b202e4086400980ea06240c5809100122a9a014c0752bce032a012c0050f06072421587750f5a1e743b78397074a1dcc0cc9307074610a420b87ab074200a4038806f004a03b424d830d1dd601cc515810f049222ea039c00509921762012c783057e03ec0f280550dae009418c406f8fb20afc55381e500aa259c037846e80e31f4c073825680531e0c0e4832f07421e0c0e4842b0eea1eb43ce876f072e0e943b981990852105c3d58005260e001c3c1849b0b9201bc186845100e201cc0db810d051e16c49ec8b530d8611bc09b80290dc501ce00280b3099101c602f82bd0bb20cea02fc28f00be145c563804113520d82037c7830a563602036d0cf1e3e401c7aa81791fbd012e02589cc805f00bc6a3406b8dde1bcc0c94063800a29d202eca432011016628d873300d500163d48004809709bc4eb4049949a07fc53a4025804a007c08b83ac808f17ac2928bc5084a579c0f4400d801a29c2022c3e906b100f61c683070ec2101caba402d8d8202dc1f481bd037e074421681d3005a01246ff84d9092601f40fc933c806b171401e87af006900f63d4958b007a22243d780cc807b17ec01e88892b161384104403d8dca171401ac5eb0b8605f419a947d0a7a443a019c763034100a63aa86588033155414c40098dc2259caaa8469043200aa002c04507da1e9c004800500322c7c006800909fd006600287a703ea087401e85db001a1d0c00c895312a22f3c5f485bd11da00d200cc00503ea087401e800d0d92012c02c4005801a08743a181f5007a022c00480290f4e1e9400c8005008e00cc4e7828311f6211c47e88ff0d921d0c3bc82fd23e2017433289aa80bb093c1d883b4806707d401e87a7001a08743a1807a803300a400680190cca00ca01ec7a7007a28bc290800c80b32f34332800c807b00f4004806f0052003410e87a70e8627544fc8a5d135a197c17e83c914ca4c4c9a789c2807b00f40068009043a01bc3c587a500520ae457a87130cca26ac52389f513a64c542e3805d07ee270452d837b0bed00f60fa821d00e20032004c1f500de08743c5800d0efe0f9ca48800900c601cc14c851900b228a4042806d00790216a488a0680b30a0c47d91a52c5a280c2de805880e708740068665001252443c582b10bc600f4514880d18f5018e037800907ce0e34156811d0f4e003410e81f50e86018c039807b811628ba039c7a714910026004806f07ce2c3c1c682ad043a1e2c3d280970b96455c25f841b0189018e5e785bd00c601645eb809717bd01be022800d043a1e2c3d287a7040601bc33289f480e3199427d406f80de19944f240638e86177c81d888711ee22443c68063226e1b143b0926a80b31cbc3a185db00b2147458b82f9137a0df41a088872afd012e2de804a80bb087436a800d0e860ff4128842723260f1c47d9121108e05c48e6404b8e621d0c3bc85db0a3a261c50a80158e061c1400a403393560f2459e4019979e2cfc1e48a96801b08740068009044500361f6800d0b961e940228019013600cc00687a50f5229543cd87a7188e17dc2e384bf140214344c740338f4a011400c809b0f4e29ac3d48a55188e303c47f88fb108e00cc51088b910fa00342e580450f4a1e9c53586b10f5229543cd82150096275c9c982dd13ee1b84ab7875f273a086444b846d083a2f041f881b880971e943d48a550f4e29ac278800d0b9614941f6804529220fcc28686950b7e05c40258b83166a2f02025c2cb05c621dc05d845727b601c49ce841722820cf40cb8ac08067026c5358a55188e303c47f88b90d6227141318a20803300343d287a914aa00640228033012e275c62380431242247452f89c5104e1302019c3ed008a00643d287a714d61ea452a80330562012c2ef8a3e80971ac402582cf1389012e27b86c9018e0194469874d123223dc2608af2806700343cd87a90bee171a00cc7a50f4e29ac9a78a5a8027025c0da400d8f4a292c00487a500e600646018a8d0f4a1ea452a801900960fb4004800d0f4e)) (q (ReplayFast.packedGroup 6 0x14436487ad067601f421088fd00e2000c01c401d800e006418d94e5261645ec1a3803a8033002c18d83a9000e101c03a8251002a02443d6833b00a20024038803900320114021401980c604e403d401580160bf43d6833b00c6007403f400b8012001c96b8024801301cc03187ad0116002403887ad0676018c00380510692002c03e874d242a0084480400b8f5a0cec031800b07ee22cc45580ac801700943d6833b00c6001c02886c9001601bc03d834309e256bc250887d115613944598457220e0282005c7ad0676001c1cb87590162018c3a591c1001601741ed80190eed002e17e805a8013018c3d6808b00e60024250807a8013001c02894ed00821ac4029805d08060c3c3d6833b00c61b243bc828700e21cdc28e80150b42231c455824b049a24041de80750f1a108c15a8916800f018c3bc80090016009405483fb00a21eb4364833b005a010c357803104a2001c039808b093a01246dd40078162002c05487ad005a018c004874f00a200941fd919511fe22e419d804300620a6c20688fb108e00ac02e939300820fa436480c7059624043de8007085e070c1ad807a8063018c004874f001602a4028802507f6465447f88b90f5a0cec01680430d92031c11d84f70d5e23ec423802b00ba4e4c43c830300620edc3458255274212ea018c06300121d3c00580a900a200941fd919511fe22e43d6833b005a010c36480c704761abc47d8847005601749c98879290644b403d402d8012018c005802507f600ac02e80a90f5a0cec038879500e61d3c028919511f6211c9c9804111b21724016961900e900ae038800b004a018c004874f015201441fd9195073e1eb41ed89010f7a23f419d8039005601f456f85770165002e03180090e9e0134021805f00a2003402c88fd115a01c4018800b00b900c61c0802f1b39002e026804300be014400680310002002c01c865f00de00fc014405980c61d3c3c7807504c2016403d8b3300e5017e02f87ad001a199401c405f80c6002402f808b06761efc47d91a5015e01ca02fc04d08a6010a026c08300c2017c19d84f7010601e435780630d9200243a78089010e0f5c8da843f00ea01c42ea83ff009a0194976848b0b020b4c231408380f2470c03980090162018c03a8005044e01c203cc00900be061c03180730d921d3c0588071000a467a02fc07100c600bc19d8051001a0a2403d40458dca0112000c00100bd002e005805e80db4d1c02f406b82d6017a034c6e5125d019e140805e80b3073c02f40558dca027a028c7ab00bd012e36e805e807f1b6402f40338d76017a018c6b900bd00be3d7805e80531be402f40238bce229200ac6ff0029007e3b1801e80170f4c00540218bae058200ec5e100f5006e8cd807a80071d3425740018002000c2e487ab0023029c03140038f561ebc10d86f7084610a43d080010d720bac17a8419085a12fcb0780c900063914492801b037600443b1801f031a00a4964401185e60bc400084230d721bdcb07842905d60bd406487ab0f5e086c2168003124a006c25381c10376106403487a128fa159418a92f11d8200bc010803e80071e843d785f500021ae437b960f0f421eac21684230f5e12fc377842905e20bac20c87832706102c25495ab0006023c0cb81e304d20dac01781e7009600c401940018832108c00086f70f561ebc10d80630f160bc417582f5085a32740088ce300ce006c2fa89248023000421182eb05ea106464e8011062a1e1437b87ab0f5e086c03182f105e610b402a805909360f7c296818b25ae0efc00e95611d821c4c38d81b70fe20c340d48cd501322c2c2b8807b295a28e44a4800906aa0b6427591bd1d6e4662008c419084600043d587af00c61e2c21680bb0bee126a000c6f70f561ebc10d806308460bc417582f5083210b4008808d2226000404d80510036028453c400185d6018c05080110dee1eac3d7821b000201ac37986ef0852108c17882eb083210b4034808300aa066c2c885af0b6204dc1b5826903c6314c01d804b006220ea008c0630f161ebc3d58423083210b4008821b0dee000417882eb05ea1bbc3798167035a06f40db80550036176404180a50146004c2b240118dee1eac3d7821b08460bc417a842d0022015436d8ce3017206f400d86f30169004637b87ab0f5e086c031878b08460bc417582f305ea1064216859d0f0610a437786f302ce06b402881bd0fe2006c2d585a9026e004472180a3153a01b42b2818306e204bc0fd81e300f2008c2288a39016e26ea051c0a50306028a05dc055097d02d605a81ac8173108c178842d26120da40de40b795a63c0c55491bd02ae056485d40478dca011a031c0b100c502ceb12807a816300e43ce800d0f42199402f40af80e202b6ad7807a812b4d3c0374019a5f60c1c1f280950ec60e4400f93870f561eb400c9487097a00040e980f9013d029e053807280271e0c1c7801280b3061c02a402b8c6e016200bc6c124ee005c0154085a07635f4aa740498e061c04888404784be0212014c029086100d6330806e804f00d42038046803f009c00f813b03c1001e1cf8006800b001402440ab800a4892028c00500a102a60028208814f001408540a5800a1322051c00510b102860028688813f00140bb409d800a2ca204dc0051aed024600282ae811700146314089800a) (q (ReplayFast.packedGroup 5 0xc0068001067609fc03d40018026003c0008011004a001c033841280270044012800700060034031800f12021ef427492d7005e022c19d918300e1003e0038011004a000c006800f012600d2007c011004a23ec8d288ff1172002c0048007016253b4020809d0d621bac03d807109da13c4021833b0b8601cc002851d0942003c2d34011802601cc00883a911f6211c0318003001a1d0c00a8075014223e4383802300f5005600d8011075223ec42380070006003400c801500ba00f400b4019800e000c00c800c8037000c006800704a2093c03a80410033238400bc01700dd004e00883a911f6211c003800900c6025c02e82fd11f201d420380190002004c020824f0029006647d884700c600440038009012e017417e88f900ea007400340138f06012c019806b00510046038817100c6000c00880a70012018c001800d00f60a24aa8833a802305c400480432706000c008400b8016018a004c0630012002e369807a8013002403e8063000600343a1800706920224043807b0156466c47f88fd105221f445c8893115a002c037876100e2146c2a787472a9e01b42a6810508ae11648e781330dc255dc3f98075040a01dc01b80bd09e60a7c155400b8016000c0068661005d002e031807d00f6466c47d91a50156002c039852322e9002e038807d0006003419d857d016217dc031807b233623f444980ab001205c400380cf051201bc021806d008e54da004c013004a002c47e88ad111601f40318003001a1d0c0038019001201741838071269e01d406b83c70109002603e800b0026009447d884711fa018c17e88f900ea0024038401980de000c00680178cbe00e200ac2fd01220ed2009c0630156001c00588fb234a01f496b85a300e5002e031801b00f90026001800d000e018c3bc872f0a364b1404a400380c6022404387650016000c02887ad07ca0fa419d805d0082002403e8ab7104e00e2004c00b00060fa4020824f07ca017417e83c7001200541da8171270601c40098042802b000c0048411000e0e5c00f83e500ba0f1c00a80750eb2020402781310baa018c4278903269e4704037401380060f9402e807b07d201043d6833b0a6200e2001c0070012000c02e80130eb20e441838377040a018c04b807d0e9a458c0388783027e14ac4ca800b00a21eb42038419067601d42ef89710cda010c00b809c8007001c031800b0032000c02883a9014200769a7806f0cba00e200cc397000d000e18d80090f06001c0588063003201443d6833b003a0c44001881d00ae16342c7803b004210b40e9806900f612f42f083670ab63ac2010c055096a5472001c00b00c6) (ReplayFast.packedGroup 1 0xf000e018c001800d0e86002c000878d001202c4ac58004801f001c0318003001a1d0c005800123261e3400480b10142009c002400780c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30893 : (runProg 6 (evenMask 217) (s30893,get4 s30893 0) p30893).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6056 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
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
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 43] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h15 h46 h52 h62 h64 h78 h79 h96 h103 h106 h114 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u32 := (R u96 Z1606 96)
  have u116 := (R u52 Z2666 52)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30893 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3469,(R Z7339 u46 46),(R u1 Z4 1)⟩,⟨(R Z915 u114 114),(R (R (R Z4991 u15 15) u79 79) u103 103),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R (R Z1574 u15 15) u32 32),(R Z5658 u103 103),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2463,Z6314,Z2463,Z2463⟩⟩,⟨⟨(R u1 Z176 1),Z3690,Z7543,(R u1 Z176 1)⟩,⟨Z1114,Z5085,Z1114,Z1114⟩,⟨(R u4 Z1831 4),(R Z5760 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2727 53),Z6524,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3885,Z7834,(R u1 Z392 1)⟩,⟨(R u57 Z1245 57),(R Z5300 u114 114),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2055,(R Z5864 u62 62),Z2055,Z2055⟩,⟨(R u57 Z2921 57),Z6781,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4612,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1398,(R Z5448 u114 114),Z1398,Z1398⟩,⟨Z2255,Z6144,Z2255,Z2255⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7078 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3506,Z7420,(R u65 Z29 65)⟩,⟨Z966,(R (R (R Z5009 u15 15) u79 79) u103 103),Z966,Z966⟩,⟨(R u96 Z1646 96),(R Z5685 u62 62),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u128 Z2492 128),Z6358,(R u128 Z2492 128),(R u128 Z2492 128)⟩⟩,⟨⟨Z244,Z3732,Z7647,Z244⟩,⟨Z1134,(R Z5163 u62 62),Z1134,Z1134⟩,⟨(R u53 Z1885 53),(R (R Z5786 u62 62) u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2747 117),Z6557,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z456,(R (R Z4111 u15 15) u79 79),Z456,Z456⟩,⟨Z1300,Z5337,Z1300,Z1300⟩,⟨(R u57 Z2093 57),Z5986,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2941 121),Z6842,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z688 78),Z4696,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1435,Z5485,Z1435,Z1435⟩,⟨(R Z2316 u46 46),Z6190,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u128 (R u96 Z3299 96) 128),(R Z7133 u46 46),(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3585,(R Z7449 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1002 68),(R (R (R Z5027 u15 15) u62 62) u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1720,Z5706,Z1720,Z1720⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6422,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R Z303 u15 15),Z3789,(R Z7701 u46 46),(R Z303 u15 15)⟩,⟨Z1177,Z5204,Z1177,Z1177⟩,⟨Z1952,Z5808,Z1952,Z1952⟩,⟨(R u117 Z2789 117),Z6618,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z543,(R Z4272 u103 103),Z543,Z543⟩,⟨Z1337,(R Z5379 u106 106),Z1337,Z1337⟩,⟨Z2193,Z6046,Z2193,Z2193⟩,⟨Z2999,Z6943,Z2999,Z2999⟩⟩,⟨⟨(R u78 Z704 78),(R (R (R Z4931 u15 15) u79 79) u114 114),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1497,Z5529,Z1497,Z1497⟩,⟨Z2347,Z6236,Z2347,Z2347⟩,⟨Z3351,Z7204,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3632,(R Z7479 u46 46),(R u4 Z158 4)⟩,⟨(R u117 Z1064 117),(R (R (R (R Z5045 u15 15) u62 62) u79 79) u114 114),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1789,(R (R Z5732 u103 103) u114 114),Z1789,Z1789⟩,⟨(R u52 Z2671 52),(R Z6478 u46 46),(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u4 Z351 4),Z3837,Z7779,(R u4 Z351 4)⟩,⟨(R u96 Z1210 96),(R (R Z5262 u103 103) u114 114),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z1986,Z5836,Z1986,Z1986⟩,⟨(R u117 Z2845 117),Z6678,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4508 u62 62),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1372,(R Z5405 u114 114),Z1372,Z1372⟩,⟨Z2226,Z6106,Z2226,Z2226⟩,⟨(R u121 Z3040 121),Z7009,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4955 u15 15) u79 79) u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1535,Z5563,Z1535,Z1535⟩,⟨Z2409,Z6276,Z2409,Z2409⟩,⟨Z3412,Z7251,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3475,Z7356,(R u1 Z12 1)⟩,⟨Z935,(R (R Z4995 u15 15) u79 79),Z935,Z935⟩,⟨(R u96 Z1586 96),(R Z5663 u106 106),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6322,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z187 1),Z3708,(R Z7574 u46 46),(R u1 Z187 1)⟩,⟨Z1118,(R Z5136 u62 62),Z1118,Z1118⟩,⟨(R u52 (R u4 Z1837 4) 52),(R (R Z5766 u62 62) u106 106),(R u52 (R u4 Z1837 4) 52),(R u52 (R u4 Z1837 4) 52)⟩,⟨(R u53 Z2732 53),Z6538,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4084 u15 15) u79 79) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1268 121),Z5304,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2073,(R Z5871 u62 62),Z2073,Z2073⟩,⟨(R u57 Z2929 57),Z6788,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z644,(R Z4651 u114 114),Z644,Z644⟩,⟨(R Z1419 u32 32),(R Z5461 u103 103),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2268,Z6152,Z2268,Z2268⟩,⟨Z3209,Z7089,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3540,Z7428,(R u65 Z33 65)⟩,⟨Z970,(R (R (R Z5013 u15 15) u79 79) u106 106),Z970,Z970⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5693 u114 114),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u128 Z2496 128),Z6374,(R u128 Z2496 128),(R u128 Z2496 128)⟩⟩,⟨⟨(R Z253 u14 14),Z3738,Z7657,(R Z253 u14 14)⟩,⟨Z1151,(R Z5176 u62 62),Z1151,Z1151⟩,⟨(R u117 Z1905 117),(R Z5790 u114 114),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2751 117),Z6578,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z466 u14 14),(R (R (R Z4116 u15 15) u62 62) u79 79),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1310,Z5359,Z1310,Z1310⟩,⟨(R u121 Z2125 121),Z5994,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2945 121),Z6860,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4906 u15 15) u79 79),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1447,(R Z5494 u114 114),Z1447,Z1447⟩,⟨Z2322,Z6198,Z2322,Z2322⟩,⟨(R u128 (R u96 Z3306 96) 128),(R Z7167 u46 46),(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3593,Z7455,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1013 68),(R (R Z5032 u15 15) u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1734,(R (R Z5714 u103 103) u106 106),Z1734,Z1734⟩,⟨Z2585,(R Z6434 u46 46),Z2585,Z2585⟩⟩,⟨⟨(R Z328 u79 79),Z3800,(R Z7723 u46 46),(R Z328 u79 79)⟩,⟨Z1181,(R Z5216 u114 114),Z1181,Z1181⟩,⟨Z1963,Z5815,Z1963,Z1963⟩,⟨(R u53 Z2808 53),Z6634,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4305 u62 62),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1341,Z5390,Z1341,Z1341⟩,⟨Z2198,Z6058,Z2198,Z2198⟩,⟨(R u57 Z3003 57),(R Z6967 u46 46),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R (R Z4936 u15 15) u79 79),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨Z1505,(R Z5541 u103 103),Z1505,Z1505⟩,⟨(R u78 Z2383 78),Z6250,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3357,(R Z7223 u46 46),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3641,Z7501,(R u68 Z163 68)⟩,⟨Z1070,(R (R (R Z5049 u15 15) u62 62) u79 79),Z1070,Z1070⟩,⟨Z1794,(R (R Z5739 u103 103) u114 114),Z1794,Z1794⟩,⟨(R u52 Z2679 52),Z6498,(R u52 Z2679 52),(R u52 Z2679 52)⟩⟩,⟨⟨(R u68 Z365 68),Z3859,(R Z7787 u46 46),(R u68 Z365 68)⟩,⟨(R u96 Z1216 96),(R Z5267 u103 103),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2030,Z5843,Z2030,Z2030⟩,⟨(R u52 Z2878 52),Z6716,(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4549 u103 103),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1379,Z5409,Z1379,Z1379⟩,⟨Z2234,Z6114,Z2234,Z2234⟩,⟨(R u52 Z3072 52),(R Z7031 u46 46),(R u52 Z3072 52),(R u52 Z3072 52)⟩⟩,⟨⟨Z859,(R (R Z4963 u15 15) u79 79),Z859,Z859⟩,⟨(R u96 (R u78 Z1540 78) 96),(R Z5573 u114 114),(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨Z2418,Z6284,Z2418,Z2418⟩,⟨Z3418,Z7269,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3491,(R Z7392 u46 46),(R u1 Z16 1)⟩,⟨Z942,(R (R (R Z5000 u15 15) u62 62) u79 79),Z942,Z942⟩,⟨(R u128 (R u96 Z1636 96) 128),(R Z5669 u106 106),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨Z2484,Z6330,Z2484,Z2484⟩⟩,⟨⟨(R u65 Z208 65),Z3716,(R Z7593 u46 46),(R u65 Z208 65)⟩,⟨Z1124,(R Z5147 u103 103),Z1124,Z1124⟩,⟨(R u68 Z1853 68),(R (R (R Z5777 u62 62) u106 106) u114 114),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2738 117),Z6545,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4098 u15 15) u79 79) u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1276 121),Z5311,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2079 u103 103),Z5958,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u121 Z2933 121),Z6800,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4672,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1424,(R Z5472 u106 106),Z1424,Z1424⟩,⟨(R Z2289 u106 106),Z6160,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3234 u64 64),(R Z7114 u46 46),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3548,Z7435,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u52 (R u4 Z980 4) 52),(R (R (R Z5018 u15 15) u79 79) u106 106),(R u52 (R u4 Z980 4) 52),(R u52 (R u4 Z980 4) 52)⟩,⟨Z1659,(R Z5697 u114 114),Z1659,Z1659⟩,⟨(R u128 Z2500 128),Z6390,(R u128 Z2500 128),(R u128 Z2500 128)⟩⟩,⟨⟨Z264,Z3759,Z7675,Z264⟩,⟨Z1160,Z5183,Z1160,Z1160⟩,⟨Z1924,(R Z5796 u114 114),Z1924,Z1924⟩,⟨(R u53 Z2757 53),(R Z6588 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z493,(R Z4167 u114 114),Z493,Z493⟩,⟨Z1317,(R Z5368 u103 103),Z1317,Z1317⟩,⟨Z2140,Z6008,Z2140,Z2140⟩,⟨(R u57 Z2950 57),(R Z6878 u46 46),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z696 78),(R (R (R Z4919 u15 15) u62 62) u79 79),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1470,Z5500,Z1470,Z1470⟩,⟨Z2330,Z6212,Z2330,Z2330⟩,⟨(R u128 Z3311 128),Z7190,(R u128 Z3311 128),(R u128 Z3311 128)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3598,Z7461,(R u4 Z145 4)⟩,⟨(R u53 Z1038 53),(R (R (R Z5036 u15 15) u79 79) u114 114),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z5722 u103 103),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2658,Z6454,Z2658,Z2658⟩⟩,⟨⟨Z334,Z3823,Z7745,Z334⟩,⟨Z1189,Z5227,Z1189,Z1189⟩,⟨Z1971,Z5822,Z1971,Z1971⟩,⟨(R u53 Z2819 53),Z6654,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z557 4),Z4405,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1348,(R Z5395 u62 62),Z1348,Z1348⟩,⟨Z2216,Z6070,Z2216,Z2216⟩,⟨(R u57 Z3013 57),Z6979,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R (R Z4944 u15 15) u79 79),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R (R (R Z1526 u14 14) u32 32) u62 62),(R Z5548 u106 106),(R (R (R Z1526 u14 14) u32 32) u62 62),(R (R (R Z1526 u14 14) u32 32) u62 62)⟩,⟨(R u78 Z2394 78),Z6256,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3375,(R Z7234 u46 46),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3647,Z7516,(R u68 Z168 68)⟩,⟨Z1088,(R (R (R Z5054 u15 15) u62 62) u79 79),Z1088,Z1088⟩,⟨(R Z1814 u103 103),(R (R Z5745 u62 62) u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u52 Z2689 52),Z6508,(R u52 Z2689 52),(R u52 Z2689 52)⟩⟩,⟨⟨(R u68 Z372 68),Z3866,Z7803,(R u68 Z372 68)⟩,⟨(R u96 Z1223 96),(R (R Z5275 u62 62) u106 106),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2038,(R Z5854 u114 114),Z2038,Z2038⟩,⟨(R u128 Z2899 128),Z6733,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨Z599,(R Z4564 u106 106),Z599,Z599⟩,⟨Z1388,Z5416,Z1388,Z1388⟩,⟨Z2239,Z6126,Z2239,Z2239⟩,⟨(R u128 Z3090 128),Z7065,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨Z887,(R (R (R Z4968 u15 15) u79 79) u103 103),Z887,Z887⟩,⟨Z1544,(R Z5582 u62 62),Z1544,Z1544⟩,⟨(R (R Z2449 u79 79) u103 103),Z6300,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3425,(R Z7279 u46 46),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3500,Z7408,(R u65 Z25 65)⟩,⟨Z956,(R (R (R Z5005 u15 15) u79 79) u103 103),Z956,Z956⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5678 u62 62),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u128 Z2488 128),Z6338,(R u128 Z2488 128),(R u128 Z2488 128)⟩⟩,⟨⟨(R u65 Z218 65),Z3726,Z7637,(R u65 Z218 65)⟩,⟨Z1128,(R Z5154 u106 106),Z1128,Z1128⟩,⟨Z1871,(R (R Z5781 u62 62) u106 106),Z1871,Z1871⟩,⟨(R u117 Z2742 117),Z6550,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4106 u15 15) u79 79),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1282,Z5324,Z1282,Z1282⟩,⟨Z2083,Z5972,Z2083,Z2083⟩,⟨(R u121 Z2937 121),Z6826,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4680 u114 114),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1429,Z5478,Z1429,Z1429⟩,⟨Z2293,Z6178,Z2293,Z2293⟩,⟨Z3263,Z7123,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3568,Z7441,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z987 4),(R (R Z5022 u15 15) u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u65 Z1698 65),Z5701,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6409,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z277,Z3778,Z7691,Z277⟩,⟨Z1169,Z5191,Z1169,Z1169⟩,⟨(R Z1946 u46 46),(R Z5804 u114 114),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2782 117),Z6606,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z518 u15 15),Z4179,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1328,(R Z5372 u103 103),Z1328,Z1328⟩,⟨(R Z2159 u46 46),Z6020,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2973 121),Z6914,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u78 Z700 78),(R (R Z4923 u15 15) u79 79),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1479,Z5505,Z1479,Z1479⟩,⟨Z2342,(R Z6220 u46 46),Z2342,Z2342⟩,⟨Z3325,Z7196,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3603,Z7468,(R u4 Z153 4)⟩,⟨(R u117 Z1056 117),(R (R Z5041 u15 15) u79 79),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1770,(R Z5728 u103 103),Z1770,Z1770⟩,⟨(R Z2663 u116 116),Z6468,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u4 Z341 4),Z3829,(R Z7759 u46 46),(R u4 Z341 4)⟩,⟨(R Z1203 u32 32),Z5232,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z1975,Z5829,Z1975,Z1975⟩,⟨(R u117 Z2833 117),Z6662,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z564 4),Z4488,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1363,(R Z5401 u62 62),Z1363,Z1363⟩,⟨Z2221,Z6082,Z2221,Z2221⟩,⟨(R u121 Z3029 121),Z6998,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4950 u15 15) u62 62) u79 79),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u96 Z1530 96),Z5556,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2403,Z6268,Z2403,Z2403⟩,⟨Z3382,Z7243,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3675,Z7525,(R u68 Z172 68)⟩,⟨Z1101,Z5076,Z1101,Z1101⟩,⟨(R u4 Z1822 4),(R (R Z5752 u62 62) u103 103),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2722 53),Z6516,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3881,(R Z7812 u46 46),(R u68 Z379 68)⟩,⟨Z1235,Z5288,Z1235,Z1235⟩,⟨Z2047,(R (R Z5858 u62 62) u114 114),Z2047,Z2047⟩,⟨(R Z2908 u116 116),Z6758,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4580 u106 106),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1392,Z5424,Z1392,Z1392⟩,⟨Z2243,Z6134,Z2243,Z2243⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7074,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z901,(R (R Z4975 u15 15) u79 79),Z901,Z901⟩,⟨Z1564,(R Z5586 u62 62),Z1564,Z1564⟩,⟨(R (R Z2453 u79 79) u103 103),Z6308,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3441,Z7301,Z3441,Z3441⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3470,Z7340,(R u1 Z8 1)⟩,⟨(R Z916 u114 114),(R (R (R Z4992 u15 15) u79 79) u106 106),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u96 Z1580 96),(R Z5660 u103 103),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2472,Z6316,Z2472,Z2472⟩⟩,⟨⟨(R u1 Z180 1),Z3691,Z7558,(R u1 Z180 1)⟩,⟨Z1115,(R Z5086 u62 62),Z1115,Z1115⟩,⟨(R u4 Z1833 4),(R (R Z5762 u106 106) u114 114),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2728 53),Z6533,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z395 1),Z3886,(R Z7837 u46 46),(R u1 Z395 1)⟩,⟨(R u57 Z1248 57),(R (R Z5301 u62 62) u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2056,(R Z5866 u62 62),Z2056,Z2056⟩,⟨(R u57 Z2926 57),Z6783,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4637,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1403,Z5451,Z1403,Z1403⟩,⟨Z2264,Z6146,Z2264,Z2264⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7079,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3527,Z7423,(R u65 Z30 65)⟩,⟨Z967,(R (R (R (R Z5010 u15 15) u62 62) u79 79) u103 103),Z967,Z967⟩,⟨(R u128 (R u96 Z1647 96) 128),Z5686,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2493,Z6361,Z2493,Z2493⟩⟩,⟨⟨(R Z249 u14 14),Z3733,Z7649,(R Z249 u14 14)⟩,⟨Z1135,Z5164,Z1135,Z1135⟩,⟨(R u53 Z1888 53),(R Z5787 u106 106),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2748 117),Z6558,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z461 u14 14),(R (R (R Z4113 u15 15) u62 62) u79 79),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1302,Z5339,Z1302,Z1302⟩,⟨(R u57 Z2095 57),Z5989,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2942 121),Z6845,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4703 u62 62),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u96 Z1438 96),Z5487,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2318 u46 46),Z6193,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u128 (R u96 Z3300 96) 128),Z7134,(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3586,Z7450,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1004 68),(R (R Z5028 u15 15) u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1723,(R Z5707 u62 62),Z1723,Z1723⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6426,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z304,Z3793,Z7712,Z304⟩,⟨Z1178,Z5207,Z1178,Z1178⟩,⟨Z1954,(R Z5809 u62 62),Z1954,Z1954⟩,⟨(R Z2805 u114 114),Z6620,(R Z2805 u114 114),(R Z2805 u114 114)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4289 u114 114),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1338,Z5382,Z1338,Z1338⟩,⟨Z2194,Z6050,Z2194,Z2194⟩,⟨(R u57 Z3000 57),Z6952,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z758,(R (R Z4933 u15 15) u79 79),Z758,Z758⟩,⟨Z1498,Z5531,Z1498,Z1498⟩,⟨Z2376,Z6238,Z2376,Z2376⟩,⟨Z3352,Z7209,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3633,Z7480,(R u68 Z160 68)⟩,⟨(R u117 Z1065 117),(R (R (R Z5046 u15 15) u79 79) u114 114),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1790,(R (R Z5736 u62 62) u103 103),Z1790,Z1790⟩,⟨(R u52 Z2673 52),Z6484,(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨(R u4 Z352 4),Z3840,Z7782,(R u4 Z352 4)⟩,⟨Z1211,(R Z5263 u103 103),Z1211,Z1211⟩,⟨Z1995,(R Z5838 u114 114),Z1995,Z1995⟩,⟨(R Z2857 u103 103),Z6680,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u68 Z581 68),Z4509,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1373,(R (R Z5406 u62 62) u114 114),Z1373,Z1373⟩,⟨Z2228,Z6108,Z2228,Z2228⟩,⟨(R u121 Z3041 121),Z7017,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4958 u15 15) u79 79),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 Z1537 96),Z5565,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2412,(R Z6278 u46 46),Z2412,Z2412⟩,⟨Z3413,Z7254,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3477,Z7357,(R u1 Z13 1)⟩,⟨Z938,(R (R (R Z4996 u15 15) u79 79) u114 114),Z938,Z938⟩,⟨Z1590,(R (R Z5666 u106 106) u114 114),Z1590,Z1590⟩,⟨(R (R Z2480 u46 46) u64 64),Z6324,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z202 65),Z3710,Z7575,(R u65 Z202 65)⟩,⟨Z1119,Z5137,Z1119,Z1119⟩,⟨(R u52 (R u4 Z1838 4) 52),(R (R Z5774 u106 106) u114 114),(R u52 (R u4 Z1838 4) 52),(R u52 (R u4 Z1838 4) 52)⟩,⟨(R u53 Z2735 53),Z6540,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4092 u15 15) u79 79),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1270 121),(R Z5305 u62 62),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2076,(R Z5872 u62 62),Z2076,Z2076⟩,⟨(R u121 Z2930 121),(R Z6789 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z645,(R Z4652 u114 114),Z645,Z645⟩,⟨(R Z1420 u32 32),(R (R Z5462 u62 62) u103 103),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2274,(R Z6154 u46 46),Z2274,Z2274⟩,⟨Z3211,(R Z7091 u46 46),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3545,Z7429,(R u65 Z34 65)⟩,⟨(R u4 Z973 4),(R (R (R Z5014 u15 15) u79 79) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5694 u114 114),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u128 Z2497 128),Z6378,(R u128 Z2497 128),(R u128 Z2497 128)⟩⟩,⟨⟨(R Z254 u14 14),Z3739,Z7660,(R Z254 u14 14)⟩,⟨Z1152,Z5177,Z1152,Z1152⟩,⟨(R u117 Z1907 117),Z5793,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2752 117),Z6581,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4118 u15 15) u79 79),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1311,(R Z5361 u62 62),Z1311,Z1311⟩,⟨(R u121 Z2126 121),Z5998,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2946,(R Z6870 u46 46),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z693 78),(R (R (R Z4915 u15 15) u79 79) u114 114),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1449,(R Z5496 u114 114),Z1449,Z1449⟩,⟨Z2323,Z6202,Z2323,Z2323⟩,⟨(R u128 (R u96 Z3308 96) 128),Z7182,(R u128 (R u96 Z3308 96) 128),(R u128 (R u96 Z3308 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3594,Z7456,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1023,(R (R Z5033 u15 15) u79 79),Z1023,Z1023⟩,⟨Z1735,(R (R (R Z5715 u62 62) u103 103) u106 106),Z1735,Z1735⟩,⟨(R u52 Z2622 52),Z6450,(R u52 Z2622 52),(R u52 Z2622 52)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3803,(R Z7727 u46 46),(R (R Z329 u79 79) u103 103)⟩,⟨Z1182,Z5218,Z1182,Z1182⟩,⟨Z1965,(R Z5817 u114 114),Z1965,Z1965⟩,⟨(R u53 Z2809 53),(R Z6638 u46 46),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4307 u62 62),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1342,(R Z5391 u114 114),Z1342,Z1342⟩,⟨Z2207,Z6061,Z2207,Z2207⟩,⟨(R u57 Z3010 57),Z6968,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R (R Z4937 u15 15) u79 79),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5542 u106 106),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u78 Z2384 78),Z6252,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3359,Z7224,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3642,Z7509,(R u68 Z164 68)⟩,⟨Z1076,(R (R Z5051 u15 15) u79 79),Z1076,Z1076⟩,⟨Z1799,(R (R Z5740 u103 103) u114 114),Z1799,Z1799⟩,⟨(R u52 Z2680 52),Z6500,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u68 Z366 68),Z3860,Z7788,(R u68 Z366 68)⟩,⟨(R u96 Z1217 96),(R Z5268 u106 106),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2032,Z5851,Z2032,Z2032⟩,⟨(R Z2883 u64 64),Z6719,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4551 u103 103),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1381,(R Z5410 u62 62),Z1381,Z1381⟩,⟨Z2236,Z6118,Z2236,Z2236⟩,⟨(R Z3075 u64 64),Z7038,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z864,(R (R (R Z4964 u15 15) u62 62) u79 79),Z864,Z864⟩,⟨(R u96 Z1541 96),(R Z5574 u114 114),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2428,Z6294,Z2428,Z2428⟩,⟨Z3420,Z7272,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3493,Z7399,(R u1 Z18 1)⟩,⟨Z943,(R (R Z5001 u15 15) u79 79),Z943,Z943⟩,⟨(R u96 Z1637 96),(R (R Z5670 u62 62) u106 106),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2485,Z6332,Z2485,Z2485⟩⟩,⟨⟨(R u65 Z212 65),Z3719,Z7594,(R u65 Z212 65)⟩,⟨Z1125,(R Z5148 u106 106),Z1125,Z1125⟩,⟨(R u68 Z1857 68),(R (R Z5778 u106 106) u114 114),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2739 117),Z6546,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4100 u15 15) u79 79) u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1277 121),(R Z5312 u62 62),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2080 u103 103),Z5962,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u121 Z2934 121),Z6803,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4674 u114 114),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u96 Z1425 96),Z5473,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R Z2290 u106 106),Z6170,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3235 u64 64),Z7115,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3550,Z7438,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z982 4),(R (R (R (R Z5019 u15 15) u62 62) u79 79) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u1 Z1663 1),Z5698,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2502,Z6392,Z2502,Z2502⟩⟩,⟨⟨(R u78 Z268 78),Z3762,(R Z7678 u46 46),(R u78 Z268 78)⟩,⟨Z1161,Z5184,Z1161,Z1161⟩,⟨Z1937,Z5801,Z1937,Z1937⟩,⟨(R u53 Z2759 53),Z6590,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z514 u15 15),Z4172,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1322,(R Z5369 u103 103),Z1322,Z1322⟩,⟨Z2145,Z6010,Z2145,Z2145⟩,⟨(R u57 Z2954 57),Z6904,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z697 78),(R (R Z4920 u15 15) u79 79),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1471,(R Z5501 u62 62),Z1471,Z1471⟩,⟨Z2334,Z6213,Z2334,Z2334⟩,⟨Z3317,Z7191,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3599,Z7462,(R u4 Z146 4)⟩,⟨(R u53 Z1041 53),(R (R Z5038 u15 15) u79 79),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z5724 u103 103),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R Z2660 u116 116),Z6462,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u4 Z335 4),Z3826,Z7754,(R u4 Z335 4)⟩,⟨Z1192,Z5228,Z1192,Z1192⟩,⟨Z1972,(R Z5825 u114 114),Z1972,Z1972⟩,⟨(R u53 Z2820 53),Z6656,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z560 4),Z4407,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1349,Z5396,Z1349,Z1349⟩,⟨Z2217,Z6074,Z2217,Z2217⟩,⟨(R u57 Z3015 57),Z6985,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R (R (R Z4946 u15 15) u79 79) u114 114),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u96 Z1527 96),(R Z5550 u106 106),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R Z2395 u106 106),Z6258,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3376,Z7235,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3649,(R Z7518 u46 46),(R u68 Z169 68)⟩,⟨Z1090,(R (R Z5055 u15 15) u79 79),Z1090,Z1090⟩,⟨Z1815,(R (R Z5748 u62 62) u103 103),Z1815,Z1815⟩,⟨(R u52 Z2690 52),Z6510,(R u52 Z2690 52),(R u52 Z2690 52)⟩⟩,⟨⟨(R u68 Z373 68),Z3868,(R Z7804 u46 46),(R u68 Z373 68)⟩,⟨(R u96 Z1226 96),Z5282,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2040,(R (R Z5855 u62 62) u114 114),Z2040,Z2040⟩,⟨(R u128 Z2900 128),Z6734,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨Z618,(R Z4573 u106 106),Z618,Z618⟩,⟨Z1389,(R Z5417 u62 62),Z1389,Z1389⟩,⟨Z2240,Z6129,Z2240,Z2240⟩,⟨(R u128 Z3091 128),Z7069,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨Z888,(R (R Z4972 u15 15) u79 79),Z888,Z888⟩,⟨(R u78 Z1545 78),Z5583,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R Z2450 u79 79),Z6302,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3427,Z7280,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3501,Z7412,(R u65 Z26 65)⟩,⟨Z958,(R (R (R (R Z5006 u15 15) u79 79) u103 103) u114 114),Z958,Z958⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5681 u114 114),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2489,Z6340,Z2489,Z2489⟩⟩,⟨⟨(R u65 Z219 65),Z3727,(R Z7639 u46 46),(R u65 Z219 65)⟩,⟨Z1129,(R (R Z5155 u62 62) u106 106),Z1129,Z1129⟩,⟨(R u53 Z1874 53),(R Z5782 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2743 117),(R Z6553 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z436,(R (R Z4107 u15 15) u79 79),Z436,Z436⟩,⟨Z1288,Z5326,Z1288,Z1288⟩,⟨(R u57 Z2086 57),Z5974,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2938 121),Z6831,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4683 u114 114),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u96 Z1431 96),(R Z5482 u114 114),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2294 u106 106),Z6182,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u128 (R u96 Z3294 96) 128),(R Z7124 u46 46),(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3575,Z7445,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u52 (R u4 Z989 4) 52),(R (R (R Z5023 u15 15) u79 79) u114 114),(R u52 (R u4 Z989 4) 52),(R u52 (R u4 Z989 4) 52)⟩,⟨(R u65 Z1700 65),Z5702,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6410,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z281,Z3780,Z7692,Z281⟩,⟨Z1172,(R Z5192 u62 62),Z1172,Z1172⟩,⟨(R Z1948 u46 46),(R (R Z5805 u62 62) u114 114),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2783 117),Z6608,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z535,(R Z4181 u62 62),Z535,Z535⟩,⟨Z1330,(R Z5375 u106 106),Z1330,Z1330⟩,⟨(R Z2161 u46 46),Z6030,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2976 121),Z6933,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u78 Z701 78),(R (R Z4925 u15 15) u79 79),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1487,Z5507,Z1487,Z1487⟩,⟨Z2344,Z6222,Z2344,Z2344⟩,⟨Z3331,Z7197,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3611,Z7474,(R u4 Z154 4)⟩,⟨(R u117 Z1058 117),(R (R (R Z5042 u15 15) u79 79) u114 114),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1782,(R Z5729 u103 103),Z1782,Z1782⟩,⟨Z2665,Z6470,Z2665,Z2665⟩⟩,⟨⟨(R u4 Z345 4),Z3830,Z7760,(R u4 Z345 4)⟩,⟨Z1205,(R Z5233 u62 62),Z1205,Z1205⟩,⟨Z1976,(R Z5830 u62 62),Z1976,Z1976⟩,⟨(R u117 Z2834 117),Z6664,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4491 u114 114),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1364,Z5402,Z1364,Z1364⟩,⟨Z2222,(R Z6086 u46 46),Z2222,Z2222⟩,⟨(R u121 Z3036 121),Z7003,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z833,(R (R Z4951 u15 15) u79 79),Z833,Z833⟩,⟨(R u78 Z1532 78),Z5558,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2404,Z6270,Z2404,Z2404⟩,⟨Z3384,(R Z7244 u46 46),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3677,(R Z7527 u46 46),(R u68 Z173 68)⟩,⟨Z1103,(R Z5082 u114 114),Z1103,Z1103⟩,⟨(R u4 Z1825 4),(R (R Z5755 u106 106) u114 114),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2724 53),(R Z6518 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z384,Z3882,Z7824,Z384⟩,⟨(R u57 Z1239 57),Z5289,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2050,(R (R Z5860 u62 62) u114 114),Z2050,Z2050⟩,⟨(R u57 Z2916 57),Z6761,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R Z4581 u62 62) u106 106),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1393,Z5427,Z1393,Z1393⟩,⟨Z2245,Z6136,Z2245,Z2245⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7075,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z911,(R (R Z4976 u15 15) u79 79),Z911,Z911⟩,⟨Z1566,(R Z5655 u103 103),Z1566,Z1566⟩,⟨Z2454,Z6309,Z2454,Z2454⟩,⟨Z3443,Z7302,Z3443,Z3443⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3471,Z7350,(R u1 Z9 1)⟩,⟨Z917,(R (R Z4993 u15 15) u79 79),Z917,Z917⟩,⟨(R u96 Z1581 96),(R (R Z5661 u62 62) u103 103),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6318,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z181 1),Z3696,(R Z7561 u46 46),(R u1 Z181 1)⟩,⟨Z1116,Z5099,Z1116,Z1116⟩,⟨(R u52 (R u4 Z1834 4) 52),(R Z5764 u106 106),(R u52 (R u4 Z1834 4) 52),(R u52 (R u4 Z1834 4) 52)⟩,⟨(R u53 Z2729 53),Z6534,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4076 u15 15) u79 79),(R Z7843 u46 46),(R u1 Z398 1)⟩,⟨(R u57 Z1254 57),(R Z5302 u114 114),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2068,Z5867,Z2068,Z2068⟩,⟨(R u57 Z2927 57),Z6785,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z634 78),Z4639,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1404,Z5453,Z1404,Z1404⟩,⟨Z2266,Z6148,Z2266,Z2266⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7086,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3530,Z7424,(R u65 Z31 65)⟩,⟨Z968,(R (R (R Z5011 u15 15) u79 79) u103 103),Z968,Z968⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z5687 u114 114),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R u128 Z2494 128),Z6362,(R u128 Z2494 128),(R u128 Z2494 128)⟩⟩,⟨⟨(R Z250 u14 14),Z3735,Z7654,(R Z250 u14 14)⟩,⟨Z1137,Z5169,Z1137,Z1137⟩,⟨(R u53 Z1891 53),(R (R Z5788 u62 62) u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2749 117),Z6560,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z462 u14 14),(R (R (R Z4114 u15 15) u62 62) u79 79),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1304,(R Z5352 u103 103),Z1304,Z1304⟩,⟨(R u121 Z2121 121),Z5990,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2943 121),Z6850,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4713 u62 62),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u96 Z1439 96),(R Z5488 u114 114),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2320 u46 46),Z6194,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u128 (R u96 Z3303 96) 128),(R Z7159 u46 46),(R u128 (R u96 Z3303 96) 128),(R u128 (R u96 Z3303 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3589,Z7453,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1008 68),(R (R Z5029 u15 15) u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1726,(R (R Z5708 u103 103) u106 106),Z1726,Z1726⟩,⟨(R u52 Z2574 52),Z6429,(R u52 Z2574 52),(R u52 Z2574 52)⟩⟩,⟨⟨(R Z306 u15 15),Z3797,(R Z7719 u46 46),(R Z306 u15 15)⟩,⟨Z1179,Z5214,Z1179,Z1179⟩,⟨Z1961,Z5811,Z1961,Z1961⟩,⟨Z2806,Z6630,Z2806,Z2806⟩⟩,⟨⟨(R Z545 u79 79),(R Z4292 u114 114),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1339,Z5383,Z1339,Z1339⟩,⟨Z2195,Z6054,Z2195,Z2195⟩,⟨(R u57 Z3001 57),Z6965,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R Z4934 u15 15) u79 79),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1499,(R Z5534 u103 103),Z1499,Z1499⟩,⟨(R u78 Z2378 78),Z6242,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3353,Z7212,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3635,(R Z7483 u46 46),(R u68 Z161 68)⟩,⟨(R u117 Z1067 117),(R (R Z5047 u15 15) u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1791,(R Z5737 u103 103),Z1791,Z1791⟩,⟨(R u52 Z2677 52),Z6493,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u4 Z353 4),Z3854,(R Z7783 u46 46),(R u4 Z353 4)⟩,⟨Z1212,(R Z5264 u103 103),Z1212,Z1212⟩,⟨Z1998,(R Z5839 u114 114),Z1998,Z1998⟩,⟨Z2859,(R Z6690 u46 46),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z583 68),Z4511,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1375,(R Z5407 u114 114),Z1375,Z1375⟩,⟨Z2232,Z6110,Z2232,Z2232⟩,⟨Z3052,(R Z7023 u46 46),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4960 u15 15) u79 79) u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u96 (R u78 Z1538 78) 96),(R Z5570 u62 62),(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨Z2413,(R Z6280 u46 46),Z2413,Z2413⟩,⟨Z3415,Z7259,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3488,Z7364,(R u1 Z14 1)⟩,⟨Z940,(R (R Z4998 u15 15) u79 79),Z940,Z940⟩,⟨(R Z1605 u79 79),(R Z5667 u106 106),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2481,Z6326,Z2481,Z2481⟩⟩,⟨⟨(R u65 Z206 65),Z3712,Z7582,(R u65 Z206 65)⟩,⟨Z1121,(R Z5145 u103 103),Z1121,Z1121⟩,⟨(R u68 Z1848 68),(R (R Z5775 u106 106) u114 114),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2736 53),Z6541,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4095 u15 15) u79 79),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1271 121),(R Z5308 u62 62),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2077 u103 103),Z5914,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u121 Z2931 121),Z6790,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z651 u79 79),Z4655,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u96 Z1421 96),(R Z5463 u103 103),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2276,(R Z6156 u46 46),Z2276,Z2276⟩,⟨(R Z3232 u64 64),Z7092,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3546,(R Z7430 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z976 4),(R (R (R (R Z5015 u15 15) u79 79) u106 106) u114 114),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5695 u114 114),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2498,Z6382,Z2498,Z2498⟩⟩,⟨⟨(R u78 Z262 78),Z3756,Z7664,(R u78 Z262 78)⟩,⟨Z1156,(R Z5179 u114 114),Z1156,Z1156⟩,⟨(R u117 Z1914 117),(R Z5794 u62 62),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2754 53),Z6582,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4120 u15 15) u79 79),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1313,(R Z5366 u103 103),Z1313,Z1313⟩,⟨(R u121 Z2128 121),Z6002,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2948 57),(R Z6874 u46 46),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z694 78),(R (R Z4917 u15 15) u79 79),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1450,(R (R Z5497 u62 62) u114 114),Z1450,Z1450⟩,⟨Z2325,Z6206,Z2325,Z2325⟩,⟨(R u128 (R u96 Z3309 96) 128),Z7185,(R u128 (R u96 Z3309 96) 128),(R u128 (R u96 Z3309 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3595,(R Z7457 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1027 53),(R (R (R Z5034 u15 15) u62 62) u79 79),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1736,(R Z5717 u103 103),Z1736,Z1736⟩,⟨(R u52 Z2623 52),Z6452,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z3806,Z7733,(R (R Z332 u79 79) u103 103)⟩,⟨Z1183,Z5219,Z1183,Z1183⟩,⟨Z1966,Z5819,Z1966,Z1966⟩,⟨(R u53 Z2810 53),Z6642,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z554 4),Z4359,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1346,Z5393,Z1346,Z1346⟩,⟨Z2210,Z6062,Z2210,Z2210⟩,⟨(R u57 Z3011 57),Z6976,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4938 u15 15) u79 79),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R (R (R Z1523 u14 14) u32 32) u62 62),(R (R Z5545 u106 106) u114 114),(R (R (R Z1523 u14 14) u32 32) u62 62),(R (R (R Z1523 u14 14) u32 32) u62 62)⟩,⟨(R u78 Z2389 78),Z6253,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3372,Z7227,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3644,Z7512,(R u68 Z165 68)⟩,⟨Z1079,(R (R (R Z5052 u15 15) u62 62) u79 79),Z1079,Z1079⟩,⟨Z1805,(R (R (R Z5741 u62 62) u103 103) u114 114),Z1805,Z1805⟩,⟨(R u52 Z2681 52),Z6502,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R u68 Z367 68),Z3861,(R Z7791 u46 46),(R u68 Z367 68)⟩,⟨(R u96 Z1219 96),(R (R Z5271 u106 106) u114 114),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2033,(R Z5852 u62 62),Z2033,Z2033⟩,⟨(R u128 Z2893 128),Z6721,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4552 u103 103),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1384,(R Z5413 u62 62),Z1384,Z1384⟩,⟨Z2237,Z6122,Z2237,Z2237⟩,⟨(R u128 Z3084 128),Z7042,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨Z882,(R (R Z4965 u15 15) u79 79),Z882,Z882⟩,⟨(R u96 (R u78 Z1542 78) 96),(R (R Z5575 u62 62) u114 114),(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨Z2439,Z6296,Z2439,Z2439⟩,⟨Z3422,(R Z7274 u46 46),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3495,Z7405,(R u65 Z20 65)⟩,⟨Z950,(R (R (R Z5003 u15 15) u79 79) u103 103),Z950,Z950⟩,⟨(R u96 Z1638 96),Z5675,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u128 Z2486 128),(R Z6334 u46 46),(R u128 Z2486 128),(R u128 Z2486 128)⟩⟩,⟨⟨(R u65 Z213 65),Z3722,Z7599,(R u65 Z213 65)⟩,⟨Z1126,(R (R Z5151 u106 106) u114 114),Z1126,Z1126⟩,⟨(R u68 Z1859 68),(R Z5779 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2740 117),Z6548,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4101 u15 15) u79 79),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1279 121),(R Z5321 u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2081 u103 103),Z5966,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u121 Z2935 121),Z6823,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4676 u114 114),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u96 Z1426 96),(R Z5475 u114 114),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R Z2291 u106 106),Z6174,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3237,Z7119,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3563,Z7439,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z984 4),(R (R (R Z5020 u15 15) u79 79) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u65 Z1689 65),Z5699,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2507,Z6402,Z2507,Z2507⟩⟩,⟨⟨(R u78 Z269 78),Z3763,(R Z7682 u46 46),(R u78 Z269 78)⟩,⟨Z1163,(R Z5185 u62 62),Z1163,Z1163⟩,⟨Z1943,(R Z5802 u114 114),Z1943,Z1943⟩,⟨(R u53 Z2760 53),Z6592,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z515 u15 15),Z4173,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1325,(R Z5370 u103 103),Z1325,Z1325⟩,⟨Z2151,(R Z6014 u46 46),Z2151,Z2151⟩,⟨(R u57 Z2955 57),Z6907,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z698 78),(R (R Z4921 u15 15) u79 79),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1472,Z5502,Z1472,Z1472⟩,⟨Z2336,Z6214,Z2336,Z2336⟩,⟨Z3319,Z7193,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3601,(R Z7464 u46 46),(R u4 Z149 4)⟩,⟨(R u53 Z1043 53),(R (R Z5039 u15 15) u79 79),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R (R Z1764 u106 106) u114 114),(R Z5725 u103 103),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R Z2661 u116 116),Z6464,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u4 Z339 4),Z3827,(R Z7755 u46 46),(R u4 Z339 4)⟩,⟨Z1195,(R Z5229 u114 114),Z1195,Z1195⟩,⟨Z1973,(R (R Z5826 u62 62) u114 114),Z1973,Z1973⟩,⟨(R u53 Z2821 53),(R Z6658 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4413 u62 62),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1358,(R Z5397 u114 114),Z1358,Z1358⟩,⟨Z2219,Z6078,Z2219,Z2219⟩,⟨(R u121 Z3027 121),Z6992,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R (R Z4948 u15 15) u79 79),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u96 Z1528 96),Z5551,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2401,Z6262,Z2401,Z2401⟩,⟨Z3378,Z7241,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3651,Z7519,(R u68 Z170 68)⟩,⟨Z1093,(R (R (R Z5056 u15 15) u62 62) u79 79),Z1093,Z1093⟩,⟨(R Z1817 u103 103),(R (R Z5750 u62 62) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u52 Z2692 52),Z6512,(R u52 Z2692 52),(R u52 Z2692 52)⟩⟩,⟨⟨(R u68 Z377 68),Z3875,Z7805,(R u68 Z377 68)⟩,⟨(R u96 Z1228 96),(R Z5283 u62 62),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2042,(R Z5856 u114 114),Z2042,Z2042⟩,⟨Z2901,Z6740,Z2901,Z2901⟩⟩,⟨⟨Z619,(R Z4575 u106 106),Z619,Z619⟩,⟨Z1390,Z5419,Z1390,Z1390⟩,⟨Z2241,Z6130,Z2241,Z2241⟩,⟨(R u128 Z3097 128),Z7070,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨Z891,(R (R (R Z4973 u15 15) u79 79) u114 114),Z891,Z891⟩,⟨(R u78 Z1546 78),(R Z5584 u62 62),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R (R Z2451 u79 79) u103 103),Z6304,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3428,(R Z7287 u46 46),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3503,Z7414,(R u65 Z27 65)⟩,⟨Z961,(R (R (R Z5007 u15 15) u79 79) u103 103),Z961,Z961⟩,⟨(R u96 Z1643 96),Z5683,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u128 Z2490 128),Z6350,(R u128 Z2490 128),(R u128 Z2490 128)⟩⟩,⟨⟨Z225,Z3729,Z7640,Z225⟩,⟨Z1131,Z5157,Z1131,Z1131⟩,⟨(R u53 Z1879 53),(R Z5783 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2744 117),(R Z6554 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z440,(R (R Z4109 u15 15) u79 79),Z440,Z440⟩,⟨Z1291,(R Z5334 u114 114),Z1291,Z1291⟩,⟨(R u57 Z2089 57),Z5978,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2939 121),Z6836,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4684 u114 114),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u96 Z1432 96),Z5483,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2295,Z6186,Z2295,Z2295⟩,⟨(R u128 (R u96 Z3297 96) 128),Z7128,(R u128 (R u96 Z3297 96) 128),(R u128 (R u96 Z3297 96) 128)⟩⟩⟩,⟨⟨⟨Z88,Z3582,Z7447,Z88⟩,⟨(R u52 (R u4 Z990 4) 52),(R (R Z5024 u15 15) u79 79),(R u52 (R u4 Z990 4) 52),(R u52 (R u4 Z990 4) 52)⟩,⟨Z1706,(R Z5703 u62 62),Z1706,Z1706⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6414,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z291,Z3782,(R Z7693 u46 46),Z291⟩,⟨Z1174,Z5194,Z1174,Z1174⟩,⟨(R Z1949 u46 46),(R Z5806 u114 114),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2787 117),Z6610,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4183 u62 62),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1335,(R (R Z5376 u106 106) u114 114),Z1335,Z1335⟩,⟨(R Z2162 u46 46),Z6034,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2979 121),Z6934,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z702 78),(R (R (R Z4926 u15 15) u79 79) u103 103),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1495,Z5524,Z1495,Z1495⟩,⟨Z2345,Z6224,Z2345,Z2345⟩,⟨Z3337,(R Z7198 u46 46),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3613,(R Z7475 u46 46),(R u4 Z155 4)⟩,⟨(R u117 Z1059 117),(R (R (R Z5043 u15 15) u79 79) u114 114),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1787,(R (R Z5730 u62 62) u103 103),Z1787,Z1787⟩,⟨(R u52 Z2667 52),Z6472,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u4 Z346 4),Z3833,(R Z7763 u46 46),(R u4 Z346 4)⟩,⟨(R Z1207 u32 32),Z5255,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z1982,(R Z5833 u62 62),Z1982,Z1982⟩,⟨(R u117 Z2836 117),(R Z6674 u46 46),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z574 68),Z4499,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1367,(R Z5403 u114 114),Z1367,Z1367⟩,⟨Z2224,Z6090,Z2224,Z2224⟩,⟨(R u121 Z3037 121),(R Z7005 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4952 u15 15) u79 79),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1533,(R Z5560 u114 114),Z1533,Z1533⟩,⟨Z2406,Z6272,Z2406,Z2406⟩,⟨Z3385,Z7245,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3684,Z7528,(R u68 Z174 68)⟩,⟨Z1108,Z5083,Z1108,Z1108⟩,⟨(R u4 Z1827 4),(R Z5756 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2725 53),(R Z6520 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z387,Z3883,(R Z7827 u46 46),Z387⟩,⟨(R u57 Z1242 57),(R Z5290 u62 62),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2052,(R Z5861 u114 114),Z2052,Z2052⟩,⟨(R u57 Z2917 57),Z6776,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z4600 u114 114),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1394,Z5428,Z1394,Z1394⟩,⟨Z2248,Z6138,Z2248,Z2248⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7076,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z913 u114 114),(R (R (R Z4977 u15 15) u62 62) u79 79),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1568,(R Z5656 u103 103),Z1568,Z1568⟩,⟨Z2459,Z6310,Z2459,Z2459⟩,⟨Z3445,Z7304,Z3445,Z3445⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3472,Z7353,(R u1 Z10 1)⟩,⟨Z922,(R (R Z4994 u15 15) u79 79),Z922,Z922⟩,⟨(R u96 Z1584 96),(R Z5662 u103 103),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6320,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z186 1),Z3707,Z7567,(R u1 Z186 1)⟩,⟨Z1117,Z5134,Z1117,Z1117⟩,⟨(R u4 Z1836 4),(R Z5765 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2731 53),Z6537,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4080 u15 15) u79 79) u103 103),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1265 121),Z5303,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2072,(R Z5868 u62 62),Z2072,Z2072⟩,⟨(R u57 Z2928 57),Z6787,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4648,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1415 u32 32),(R Z5456 u103 103),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2267,Z6150,Z2267,Z2267⟩,⟨(R u128 Z3200 128),Z7087,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3531,Z7425,(R u65 Z32 65)⟩,⟨Z969,(R (R (R Z5012 u15 15) u79 79) u106 106),Z969,Z969⟩,⟨(R u96 Z1649 96),Z5692,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2495,Z6370,Z2495,Z2495⟩⟩,⟨⟨Z251,Z3737,(R Z7656 u46 46),Z251⟩,⟨Z1146,Z5171,Z1146,Z1146⟩,⟨(R u117 Z1903 117),Z5789,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2750 117),Z6570,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z464,(R (R (R Z4115 u15 15) u62 62) u79 79),Z464,Z464⟩,⟨Z1305,Z5356,Z1305,Z1305⟩,⟨(R u121 Z2123 121),Z5992,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2944 121),Z6858,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4731 u62 62),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1444,Z5493,Z1444,Z1444⟩,⟨Z2321,Z6196,Z2321,Z2321⟩,⟨(R u128 (R u96 Z3305 96) 128),Z7160,(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3591,Z7454,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1010 68),(R (R (R Z5030 u15 15) u79 79) u114 114),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1729,(R (R Z5713 u103 103) u106 106),Z1729,Z1729⟩,⟨(R u52 Z2576 52),Z6430,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨Z310,Z3799,Z7720,Z310⟩,⟨Z1180,Z5215,Z1180,Z1180⟩,⟨Z1962,(R Z5814 u62 62),Z1962,Z1962⟩,⟨(R u53 Z2807 53),Z6632,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z546,Z4296,Z546,Z546⟩,⟨Z1340,Z5389,Z1340,Z1340⟩,⟨Z2196,Z6056,Z2196,Z2196⟩,⟨(R u57 Z3002 57),Z6966,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R (R Z4935 u15 15) u62 62) u79 79),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1500,(R Z5539 u103 103),Z1500,Z1500⟩,⟨Z2382,Z6246,Z2382,Z2382⟩,⟨Z3355,Z7221,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3639,Z7495,(R u68 Z162 68)⟩,⟨(R u117 Z1069 117),(R (R Z5048 u15 15) u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1793,(R (R Z5738 u103 103) u114 114),Z1793,Z1793⟩,⟨(R u52 Z2678 52),Z6494,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u68 Z361 68),Z3858,Z7784,(R u68 Z361 68)⟩,⟨(R u96 Z1213 96),(R (R Z5266 u62 62) u103 103),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2001,(R Z5842 u114 114),Z2001,Z2001⟩,⟨(R u52 Z2865 52),(R Z6692 u46 46),(R u52 Z2865 52),(R u52 Z2865 52)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4521 u103 103),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1377,Z5408,Z1377,Z1377⟩,⟨Z2233,Z6112,Z2233,Z2233⟩,⟨(R u52 Z3061 52),Z7028,(R u52 Z3061 52),(R u52 Z3061 52)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4962 u15 15) u79 79),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u96 Z1539 96),Z5571,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2415,Z6282,Z2415,Z2415⟩,⟨Z3417,(R Z7261 u46 46),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3489,(R Z7384 u46 46),(R u1 Z15 1)⟩,⟨Z941,(R (R Z4999 u15 15) u79 79),Z941,Z941⟩,⟨(R u96 Z1635 96),(R Z5668 u106 106),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u128 Z2483 128),Z6328,(R u128 Z2483 128),(R u128 Z2483 128)⟩⟩,⟨⟨(R u65 Z207 65),Z3713,(R Z7584 u46 46),(R u65 Z207 65)⟩,⟨Z1123,(R (R Z5146 u62 62) u103 103),Z1123,Z1123⟩,⟨(R u68 Z1851 68),(R (R Z5776 u106 106) u114 114),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2737 117),Z6542,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4096 u15 15) u79 79),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1274 121),(R Z5310 u62 62),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2078 u103 103),Z5954,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u121 Z2932 121),Z6798,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z679 78),Z4659,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1423,(R (R Z5467 u106 106) u114 114),Z1423,Z1423⟩,⟨Z2278,Z6158,Z2278,Z2278⟩,⟨(R Z3233 u64 64),Z7107,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3547,Z7431,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z978 4),(R (R (R Z5017 u15 15) u79 79) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u96 Z1653 96),(R (R Z5696 u62 62) u114 114),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u128 Z2499 128),(R Z6386 u46 46),(R u128 Z2499 128),(R u128 Z2499 128)⟩⟩,⟨⟨(R u78 Z263 78),Z3758,(R Z7674 u46 46),(R u78 Z263 78)⟩,⟨Z1158,(R (R Z5181 u62 62) u114 114),Z1158,Z1158⟩,⟨(R u117 Z1917 117),Z5795,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2756 53),(R Z6586 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4165 u114 114),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1316,(R (R Z5367 u103 103) u114 114),Z1316,Z1316⟩,⟨Z2138,Z6006,Z2138,Z2138⟩,⟨(R u57 Z2949 57),Z6875,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4918 u15 15) u79 79),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1469,(R Z5498 u114 114),Z1469,Z1469⟩,⟨Z2328,Z6210,Z2328,Z2328⟩,⟨(R u128 (R u96 Z3310 96) 128),Z7189,(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3596,Z7458,(R u4 Z144 4)⟩,⟨(R u53 Z1032 53),(R (R Z5035 u15 15) u79 79),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1760 u106 106),(R Z5718 u103 103),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2639,Z6453,Z2639,Z2639⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z3808,Z7735,(R (R Z333 u79 79) u103 103)⟩,⟨Z1186,Z5221,Z1186,Z1186⟩,⟨Z1968,(R Z5821 u62 62),Z1968,Z1968⟩,⟨(R u53 Z2817 53),Z6644,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4399 u114 114),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1347,Z5394,Z1347,Z1347⟩,⟨Z2212,Z6066,Z2212,Z2212⟩,⟨(R u57 Z3012 57),(R Z6978 u46 46),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R (R Z4942 u15 15) u79 79) u106 106),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R (R (R Z1524 u14 14) u32 32) u62 62),(R Z5547 u106 106),(R (R (R Z1524 u14 14) u32 32) u62 62),(R (R (R Z1524 u14 14) u32 32) u62 62)⟩,⟨(R u78 Z2390 78),Z6254,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3373,Z7232,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3645,Z7513,(R u68 Z167 68)⟩,⟨Z1087,(R (R Z5053 u15 15) u79 79),Z1087,Z1087⟩,⟨(R Z1813 u103 103),(R Z5743 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u52 Z2684 52),Z6506,(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨(R u68 Z371 68),Z3862,(R Z7799 u46 46),(R u68 Z371 68)⟩,⟨(R u96 Z1222 96),(R Z5273 u106 106),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2036,(R Z5853 u114 114),Z2036,Z2036⟩,⟨(R u128 Z2894 128),Z6725,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4556 u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1386,Z5414,Z1386,Z1386⟩,⟨Z2238,Z6124,Z2238,Z2238⟩,⟨(R u128 Z3085 128),Z7048,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨Z885,(R (R Z4967 u15 15) u79 79),Z885,Z885⟩,⟨(R u78 Z1543 78),(R Z5576 u114 114),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R Z2448 u103 103),Z6298,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3424,Z7275,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3498,(R Z7407 u46 46),(R u65 Z24 65)⟩,⟨Z954,(R (R (R Z5004 u15 15) u79 79) u103 103),Z954,Z954⟩,⟨(R u128 (R u96 Z1639 96) 128),Z5677,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2487,(R Z6336 u46 46),Z2487,Z2487⟩⟩,⟨⟨(R u65 Z214 65),Z3725,(R Z7601 u46 46),(R u65 Z214 65)⟩,⟨Z1127,(R Z5153 u106 106),Z1127,Z1127⟩,⟨(R u68 Z1862 68),(R Z5780 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2741 117),Z6549,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4104 u15 15) u79 79),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1280 121),Z5322,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2082,Z5970,Z2082,Z2082⟩,⟨(R u121 Z2936 121),(R Z6825 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4679 u114 114),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u96 Z1427 96),Z5476,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2292 u106 106),Z6176,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u128 Z3247 128),Z7122,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3566,(R Z7440 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u52 (R u4 Z986 4) 52),(R (R Z5021 u15 15) u79 79),(R u52 (R u4 Z986 4) 52),(R u52 (R u4 Z986 4) 52)⟩,⟨(R u65 Z1694 65),(R Z5700 u62 62),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6406,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u78 Z274 78),Z3775,Z7688,(R u78 Z274 78)⟩,⟨Z1165,(R Z5188 u62 62),Z1165,Z1165⟩,⟨(R Z1945 u46 46),(R Z5803 u114 114),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2763 53),Z6602,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z517,Z4175,Z517,Z517⟩,⟨Z1326,(R (R Z5371 u62 62) u103 103),Z1326,Z1326⟩,⟨(R Z2157 u46 46),Z6018,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2956 57),Z6910,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z4922 u15 15) u79 79),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1473,(R Z5504 u62 62),Z1473,Z1473⟩,⟨Z2339,(R Z6218 u46 46),Z2339,Z2339⟩,⟨Z3321,Z7195,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3602,Z7465,(R u4 Z152 4)⟩,⟨(R u117 Z1053 117),(R (R (R Z5040 u15 15) u62 62) u79 79),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1765,(R (R Z5726 u103 103) u114 114),Z1765,Z1765⟩,⟨(R Z2662 u116 116),Z6466,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u4 Z340 4),Z3828,Z7756,(R u4 Z340 4)⟩,⟨Z1198,Z5231,Z1198,Z1198⟩,⟨Z1974,(R Z5827 u114 114),Z1974,Z1974⟩,⟨(R u53 Z2822 53),(R Z6660 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z563 4),Z4480,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1359,Z5399,Z1359,Z1359⟩,⟨Z2220,Z6080,Z2220,Z2220⟩,⟨(R u121 Z3028 121),Z6995,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4949 u15 15) u79 79),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 (R u78 Z1529 78) 96),Z5555,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨Z2402,Z6266,Z2402,Z2402⟩,⟨Z3380,Z7242,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3671,Z7522,(R u68 Z171 68)⟩,⟨Z1098,(R Z5071 u62 62),Z1098,Z1098⟩,⟨Z1818,(R Z5751 u103 103),Z1818,Z1818⟩,⟨(R u53 Z2721 53),Z6514,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3880,Z7809,(R u68 Z378 68)⟩,⟨Z1231,(R Z5286 u114 114),Z1231,Z1231⟩,⟨Z2044,(R Z5857 u114 114),Z2044,Z2044⟩,⟨(R u128 Z2905 128),Z6745,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4579 u106 106),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1391,Z5423,Z1391,Z1391⟩,⟨Z2242,Z6132,Z2242,Z2242⟩,⟨(R Z3102 u116 116),Z7071,(R Z3102 u116 116),(R Z3102 u116 116)⟩⟩,⟨⟨Z895,(R (R Z4974 u15 15) u79 79),Z895,Z895⟩,⟨Z1553,Z5585,Z1553,Z1553⟩,⟨(R (R Z2452 u79 79) u103 103),Z6306,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3430,Z7297,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3505,Z7416,(R u65 Z28 65)⟩,⟨Z964,(R (R (R Z5008 u15 15) u79 79) u103 103),Z964,Z964⟩,⟨(R u128 (R u96 Z1645 96) 128),Z5684,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2491,Z6354,Z2491,Z2491⟩⟩,⟨⟨Z228,Z3730,Z7643,Z228⟩,⟨Z1132,Z5162,Z1132,Z1132⟩,⟨(R u53 Z1881 53),(R (R Z5784 u62 62) u106 106),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2745 117),(R Z6556 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z450,(R (R Z4110 u15 15) u79 79),Z450,Z450⟩,⟨Z1299,Z5336,Z1299,Z1299⟩,⟨(R u57 Z2091 57),Z5982,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2940 121),Z6839,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z687 78),(R (R Z4685 u62 62) u114 114),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u96 Z1433 96),Z5484,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2313,Z6188,Z2313,Z2313⟩,⟨(R u128 Z3298 128),Z7131,(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3583,Z7448,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z999 68),(R (R Z5026 u15 15) u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1712,(R Z5705 u62 62),Z1712,Z1712⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6418,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R Z302 u15 15),Z3787,Z7699,(R Z302 u15 15)⟩,⟨Z1176,(R Z5202 u114 114),Z1176,Z1176⟩,⟨(R Z1950 u46 46),Z5807,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2788 117),(R Z6614 u46 46),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z541 u79 79),Z4256,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1336,(R Z5378 u106 106),Z1336,Z1336⟩,⟨Z2189,Z6042,Z2189,Z2189⟩,⟨(R (R Z2998 u106 106) u114 114),Z6940,(R (R Z2998 u106 106) u114 114),(R (R Z2998 u106 106) u114 114)⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4929 u15 15) u79 79),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1496,(R Z5526 u114 114),Z1496,Z1496⟩,⟨Z2346,Z6234,Z2346,Z2346⟩,⟨Z3341,Z7199,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3620,Z7476,(R u4 Z156 4)⟩,⟨(R u117 Z1062 117),(R (R (R Z5044 u15 15) u79 79) u114 114),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1788,(R Z5731 u103 103),Z1788,Z1788⟩,⟨(R u52 Z2668 52),Z6474,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u4 Z347 4),Z3835,Z7770,(R u4 Z347 4)⟩,⟨(R Z1208 u32 32),(R Z5256 u62 62),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z1984,Z5834,Z1984,Z1984⟩,⟨(R u117 Z2843 117),(R Z6676 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4506 u62 62),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1370,(R Z5404 u114 114),Z1370,Z1370⟩,⟨Z2225,Z6102,Z2225,Z2225⟩,⟨(R u121 Z3039 121),Z7006,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4954 u15 15) u79 79),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u78 Z1534 78),Z5562,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2407,Z6274,Z2407,Z2407⟩,⟨Z3386,Z7248,Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z175,Z3689,Z7533,Z175⟩,⟨Z1113,Z5084,Z1113,Z1113⟩,⟨(R u52 (R u4 Z1828 4) 52),(R (R Z5759 u62 62) u106 106),(R u52 (R u4 Z1828 4) 52),(R u52 (R u4 Z1828 4) 52)⟩,⟨(R u53 Z2726 53),Z6522,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3884,(R Z7833 u46 46),(R u1 Z389 1)⟩,⟨(R u57 Z1244 57),Z5297,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2053,(R (R Z5862 u62 62) u114 114),Z2053,Z2053⟩,⟨(R u57 Z2920 57),Z6779,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4604,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1396,Z5446,Z1396,Z1396⟩,⟨Z2254,Z6142,Z2254,Z2254⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7077,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z914 u114 114),(R (R Z4978 u15 15) u79 79),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1571,(R (R Z5657 u103 103) u114 114),Z1571,Z1571⟩,⟨Z2461,Z6312,Z2461,Z2461⟩,⟨Z3446,Z7317,Z3446,Z3446⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30893 ok30893)
