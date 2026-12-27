import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s26220 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3277113) (lf 90119) (lf 90119)) (node (lf 8486322024707295297670) (lf 1135030259721961500) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466157489772093574) (lf 96763667513392) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15839297700) (lf 792718202181648410) (lf 15839297700) (lf 15839297700))) (node (node (lf 1812045835) (lf 3391851) (lf 1812045835) (lf 1812045835)) (node (lf 34637904994343) (lf 13825114190) (lf 34637904994343) (lf 34637904994343)) (node (lf 122609439695047) (lf 990868890009960460) (lf 122609439695047) (lf 122609439695047)) (node (lf 2072813) (lf 90165322678308) (lf 2072813) (lf 2072813))) (node (node (lf 14161191059) (lf 16107217008) (lf 14161191059) (lf 14161191059)) (node (lf 64324987297813) (lf 9298239971626505338924) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804653068439) (lf 8191029990041315360788) (lf 135804653068439) (lf 135804653068439)) (node (lf 7986798679) (lf 990896377800671292) (lf 7986798679) (lf 7986798679))) (node (node (lf 51129505521691) (lf 1080987064797626464) (lf 51129505521691) (lf 51129505521691)) (node (lf 9224227823600260169882) (lf 9371954895824997842998) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 138553297944780) (lf 1044916484390387732) (lf 138553297944780) (lf 138553297944780)) (lf 3293449))) (node (node (node (lf 1597579) (lf 3211591) (lf 1597579) (lf 1597579)) (node (lf 11879653541) (lf 102266258800686) (lf 11879653541) (lf 11879653541)) (node (lf 14564270277) (lf 6124958620587021942796) (lf 14564270277) (lf 14564270277)) (node (lf 13282160193960348811304) (lf 8191246166121964421146) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 42334217805837) (lf 3375485) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015105872015) (lf 123159664394326) (lf 105015105872015) (lf 105015105872015)) (node (lf 62127843434513) (lf 666610814203101198) (lf 62127843434513) (lf 62127843434513)) (node (lf 7449731119) (lf 91264834306086) (lf 7449731119) (lf 7449731119))) (node (node (lf 98966046916740) (lf 810743593928343557) (lf 98966046916740) (lf 98966046916740)) (node (lf 30239992635415) (lf 8855364992568851546158) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564384921) (lf 7305631310497920057364) (lf 14564384921) (lf 14564384921)) (node (lf 15638143161) (lf 999920069864292412) (lf 15638143161) (lf 15638143161))) (node (node (lf 51131384569869) (lf 14630469660) (lf 51131384569869) (lf 51131384569869)) (node (lf 12819325111) (lf 1144026463994544204) (lf 12819325111) (lf 12819325111)) (node (lf 140202833862875) (lf 7010501420816051503126) (lf 140202833862875) (lf 140202833862875)) (lf 3162391))) (node (node (node (lf 581639) (lf 3424597) (lf 581639) (lf 581639)) (node (lf 11745452195) (lf 123157382692916) (lf 11745452195) (lf 11745452195)) (node (lf 1679437) (lf 7010438364923710062604) (lf 1679437) (lf 1679437)) (node (lf 1007725) (lf 8191147090228696973344) (lf 1007725) (lf 1007725))) (node (node (lf 113811198713999) (lf 1105948) (lf 113811198713999) (lf 113811198713999)) (node (lf 97318524526737) (lf 138554572243056) (lf 97318524526737) (lf 97318524526737)) (node (lf 51133264076869) (lf 8191075022739054264334) (lf 51133264076869) (lf 51133264076869)) (node (lf 7584161841) (lf 96762392444976) (lf 7584161841) (lf 7584161841))) (node (node (lf 3825410071) (lf 927841584031383557) (lf 3825410071) (lf 3825410071)) (node (lf 7010591510958326464662) (lf 8855274923874838855732) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675210) (lf 8191102047635353419796) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389500989) (lf 1044956066809086032) (lf 8389500989) (lf 8389500989))) (node (node (lf 11476967587) (lf 1080962874132037660) (lf 11476967587) (lf 11476967587)) (node (lf 12752191648) (lf 1144046255204073556) (lf 12752191648) (lf 12752191648)) (node (lf 6510338129) (lf 891795194289553430) (lf 6510338129) (lf 6510338129)) (lf 3178789))) (node (node (node (lf 1253511) (lf 3473755) (lf 1253511) (lf 1253511)) (node (lf 90673421238059478307602444) (lf 12482936890) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1062970472097464516) (lf 738667310071709708) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1958059) (lf 972865486348484640) (lf 1958059) (lf 1958059))) (node (node (lf 5436088337) (lf 12483354682) (lf 5436088337) (lf 5436088337)) (node (lf 12282405043) (lf 8855274919476792344620) (lf 12282405043) (lf 12282405043)) (node (lf 103367511405016791359471638) (lf 7305793436785970806798) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 974899) (lf 855785088431390776) (lf 974899) (lf 974899))) (node (node (lf 14563942553) (lf 1008918475643289676) (lf 14563942553) (lf 14563942553)) (node (lf 12416622761) (lf 9372026952319524274228) (lf 12416622761) (lf 12416622761)) (node (lf 53332555767885) (lf 972858889278554132) (lf 53332555767885) (lf 53332555767885)) (lf 8523849841)) (node (node (lf 6641602578041397330052) (lf 1080976068271767580) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13758963909) (lf 78071969841166) (lf 13758963909) (lf 13758963909)) (node (lf 123709958095064) (lf 8191327228716233981974) (lf 123709958095064) (lf 123709958095064)) (lf 3440943)))) (node (node (node (node (lf 286739) (lf 3440955) (lf 286739) (lf 286739)) (node (lf 3825541159) (lf 1144046255204073500) (lf 3825541159) (lf 3825541159)) (node (lf 5436416071) (lf 104460248924220) (lf 5436416071) (lf 5436416071)) (node (lf 108203214782563297027211302) (lf 7010591495007622332442) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10403029131) (lf 3441009) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943850287122169894) (lf 126457662455886) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122609439662223) (lf 8191210129628363997196) (lf 122609439662223) (lf 122609439662223)) (node (lf 16980484269) (lf 990882084149657636) (lf 16980484269) (lf 16980484269))) (node (node (lf 12013756563) (lf 16912523388) (lf 12013756563) (lf 12013756563)) (node (lf 101716973625493) (lf 8264952088618760306734) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061571222) (lf 6789095454835348815892) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023655) (lf 972885277557686332) (lf 2023655) (lf 2023655))) (node (node (lf 33537051025421) (lf 1144046255673950320) (lf 33537051025421) (lf 33537051025421)) (node (lf 33539064438813) (lf 1080966172667183162) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332690034767) (lf 693636810013884438) (lf 53332690034767) (lf 53332690034767)) (lf 3244301))) (node (node (node (lf 7158066364012550996100) (lf 3342663) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637815465) (lf 119858445107246) (lf 15637815465) (lf 15637815465)) (node (lf 5302231115) (lf 8190993956846249820172) (lf 5302231115) (lf 5302231115)) (node (lf 15638257833) (lf 8117540254620284813338) (lf 15638257833) (lf 15638257833))) (node (node (lf 81000834017453136398098436) (lf 3473789) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8781442908838841073806) (lf 123159932829786) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 101553901350691461164236816) (lf 8191020979543525720078) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175194287) (lf 7969849215037097885734) (lf 16175194287) (lf 16175194287))) (node (node (lf 10256777027746147745798) (lf 95663149137925) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 105015777091763) (lf 8855446057362144362542) (lf 105015777091763) (lf 105015777091763)) (node (lf 52233044189259) (lf 8191075026037589147668) (lf 52233044189259) (lf 52233044189259)) (node (lf 135255501242552) (lf 8191345265104976052286) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 1318945) (lf 16912449564) (lf 1318945) (lf 1318945)) (node (lf 17114325175) (lf 9298167931624653324364) (lf 17114325175) (lf 17114325175)) (node (lf 122610245099727) (lf 747680006884605974) (lf 122610245099727) (lf 122610245099727)) (lf 3293463))) (node (node (node (lf 1630343) (lf 3424599) (lf 1630343) (lf 1630343)) (node (lf 12550758539) (lf 139650057355316) (lf 12550758539) (lf 12550758539)) (node (lf 51132727140365) (lf 6125012663782550487052) (lf 51132727140365) (lf 51132727140365)) (node (lf 909387) (lf 8191183119025716002848) (lf 909387) (lf 909387))) (node (node (lf 7600842263877932630150) (lf 139646903238684) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16174686383) (lf 8264925065921484406828) (lf 16174686383) (lf 16174686383)) (node (lf 51132995510293) (lf 8117315068041846112270) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507192074417) (lf 8117423173124600873008) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5972893717) (lf 1008906381015384118) (lf 5972893717) (lf 5972893717)) (node (lf 9076653869361651826838) (lf 9298086853637220974644) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956382669815962) (lf 792714903646765076) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 16980590812)) (node (node (lf 12013887651) (lf 1008906378532012060) (lf 12013887651) (lf 12013887651)) (node (lf 1597507) (lf 8855473100950141190230) (lf 1597507) (lf 1597507)) (node (lf 6510321753) (lf 999881586957058070) (lf 6510321753) (lf 6510321753)) (lf 3326245))) (node (node (node (lf 1253509) (lf 3342687) (lf 1253509) (lf 1253509)) (node (lf 97318390243469) (lf 126456320278586) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062970472097415308) (lf 792710504258076684) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1126030764565676202) (lf 8117540257918819696672) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 11879456911) (lf 13825531982) (lf 11879456911) (lf 11879456911)) (node (lf 12550856883) (lf 9298077842039919706156) (lf 12550856883) (lf 12550856883)) (node (lf 119311441748119) (lf 8117459183229922230286) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056439) (lf 855785089639366712) (lf 2056439) (lf 2056439))) (node (node (lf 10404368996933625331722) (lf 1135019265209892940) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1515673) (lf 9371783759039157452854) (lf 1515673) (lf 1515673)) (node (lf 53332555702301) (lf 855765298430066708) (lf 53332555702301) (lf 53332555702301)) (lf 3162371)) (node (node (lf 88858040197222780681601030) (lf 1080977167783411740) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98530627489893313900199942) (lf 82470016352278) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123709958062240) (lf 6493974574551758274586) (lf 123709958062240) (lf 123709958062240)) (lf 3211569)))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 1335429) (lf 1335429)) (node (lf 7046766629) (lf 112161729380396) (lf 7046766629) (lf 7046766629)) (node (lf 5973286981) (lf 108858295500860) (lf 5973286981) (lf 5973286981)) (node (lf 131407143297191) (lf 972862187813437466) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11476787339) (lf 3391859) (lf 11476787339) (lf 11476787339)) (node (lf 97318524510351) (lf 14362001492) (lf 97318524510351) (lf 97318524510351)) (node (lf 1071970524325265550) (lf 990868890010124300) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8523751535) (lf 8117360117232259432486) (lf 8523751535) (lf 8523751535))) (node (node (lf 46731190542357) (lf 17046757502) (lf 46731190542357) (lf 46731190542357)) (node (lf 99517749035156) (lf 9297978763947629002798) (lf 99517749035156) (lf 99517749035156)) (node (lf 1777753) (lf 8191048004439824875540) (lf 1777753) (lf 1777753)) (node (lf 17114783959) (lf 990900775847247932) (lf 17114783959) (lf 17114783959))) (node (node (lf 33537319477269) (lf 11677319196) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723570810925) (lf 9298140900131284402234) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825498701903) (lf 6493974572352735019030) (lf 69825498701903) (lf 69825498701903)) (lf 3211535))) (node (node (node (lf 565253) (lf 3457359) (lf 565253) (lf 565253)) (node (lf 3959791659) (lf 139649654702126) (lf 3959791659) (lf 3959791659)) (node (lf 13758980291) (lf 666609714691473420) (lf 13758980291) (lf 13758980291)) (node (lf 1974505) (lf 738678303845810208) (lf 1974505) (lf 1974505))) (node (node (lf 918813498284261508) (lf 3383707) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1450033) (lf 139652607492186) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 8191029986742780477454) (lf 6107619411) (lf 6107619411)) (node (lf 17114718415) (lf 990883183661285414) (lf 17114718415) (lf 17114718415))) (node (node (lf 819738705199775878) (lf 1080959577006932014) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 135802505339063) (lf 9372080992216517935150) (lf 135802505339063) (lf 135802505339063)) (node (lf 104576584825608357357895706) (lf 7305649324896429572116) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007707) (lf 972886377069412422) (lf 1007707) (lf 1007707))) (node (node (lf 10625756950164750401552) (lf 1008900880973791260) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 140200551866543) (lf 1144031961552699476) (lf 140200551866543) (lf 140200551866543)) (node (lf 1008928926708973774) (lf 792716003158392854) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3375389))) (node (node (node (lf 335877) (lf 3211609) (lf 335877) (lf 335877)) (node (lf 26941055082509) (lf 12214501430) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114947084) (lf 6125039685380314759180) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 614443) (lf 990879885126238240) (lf 614443) (lf 614443))) (node (node (lf 1140973581) (lf 11677319173) (lf 1140973581) (lf 1140973581)) (node (lf 16174686381) (lf 6862999537914772619308) (lf 16174686381) (lf 16174686381)) (node (lf 102762974726246480931749908) (lf 828740400788733966) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1085498367919587504) (lf 891809488611885104) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10268893333) (lf 927843786745823290) (lf 10268893333) (lf 10268893333)) (node (lf 11511025036863824265240) (lf 8486511179185817124916) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 68725987057755) (lf 828743699323617300) (lf 68725987057755) (lf 68725987057755)) (lf 8523604031)) (node (node (lf 10773096719422698307588) (lf 1008908577555300380) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14161584323) (lf 9372081016405773746266) (lf 14161584323) (lf 14161584323)) (node (lf 6510288977) (lf 8117423158830949711894) (lf 6510288977) (lf 6510288977)) (lf 3260711))) (node (node (node (lf 1384593) (lf 3457383) (lf 1384593) (lf 1384593)) (node (lf 792728653582860428) (lf 113263388508236) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232238784527) (lf 8117360102938608271372) (lf 52232238784527) (lf 52232238784527)) (node (lf 7584194605) (lf 7010510435711887654948) (lf 7584194605) (lf 7584194605))) (node (node (lf 1204243) (lf 14362402902) (lf 1204243) (lf 1204243)) (node (lf 12550824083) (lf 8265105209906579554348) (lf 12550824083) (lf 12550824083)) (node (lf 135804250415303) (lf 8191345238716696985614) (lf 135804250415303) (lf 135804250415303)) (node (lf 1728691) (lf 990893079265935416) (lf 1728691) (lf 1728691))) (node (node (lf 119857170497674) (lf 1080977169192976462) (lf 119857170497674) (lf 119857170497674)) (node (lf 94905178124558541550600218) (lf 1135007169977679926) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718556701) (lf 8560145015501272629268) (lf 68725718556701) (lf 68725718556701)) (lf 3482023)) (node (node (lf 100617059377319) (lf 138546787287068) (lf 100617059377319) (lf 100617059377319)) (node (lf 127007486189767) (lf 84669039607834) (lf 127007486189767) (lf 127007486189767)) (node (lf 811043) (lf 8191075029336124031002) (lf 811043) (lf 811043)) (lf 3424565)))) (node (node (node (node (lf 1335431) (lf 3227973) (lf 1335431) (lf 1335431)) (node (lf 11342766245) (lf 138550008840236) (lf 11342766245) (lf 11342766245)) (node (lf 7047159881) (lf 138003473989692) (lf 7047159881) (lf 7047159881)) (node (lf 1108013067185733798) (lf 855768596964950042) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 7453250302387237781643) (lf 3252619) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131404458762415) (lf 16107044948) (lf 131404458762415) (lf 131404458762415)) (node (lf 53331750412365) (lf 8191327223218675843084) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449927759) (lf 828753596270444582) (lf 7449927759) (lf 7449927759))) (node (node (lf 83418980840614172431630340) (lf 1080958476085460999) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 34638441930791) (lf 7600977388355065577518) (lf 34638441930791) (lf 34638441930791)) (node (lf 12691792317210304249880) (lf 6493974571253223391252) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 16577650871) (lf 122052099571772) (lf 16577650871) (lf 16577650871))) (node (node (lf 51131384602653) (lf 13690830876) (lf 51131384602653) (lf 51131384602653)) (node (lf 34638576148527) (lf 981896874993287244) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825364418639) (lf 7969714098252183502870) (lf 69825364418639) (lf 69825364418639)) (lf 3195157))) (node (node (node (lf 1613957) (lf 3260753) (lf 1613957) (lf 1613957)) (node (lf 11745468587) (lf 113261777895476) (lf 11745468587) (lf 11745468587)) (node (lf 14698537163) (lf 666609716033650700) (lf 14698537163) (lf 14698537163)) (node (lf 16175145161) (lf 792721499374354464) (lf 16175145161) (lf 16175145161))) (node (node (lf 1171471) (lf 3506559) (lf 1171471) (lf 1171471)) (node (lf 11216124826914795094032) (lf 139653010145376) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14698569923) (lf 6493974567954688507918) (lf 14698569923) (lf 14698569923)) (node (lf 1974385) (lf 828759092486406192) (lf 1974385) (lf 1974385))) (node (node (lf 963870385950048390) (lf 1144009971790233646) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015642841239) (lf 9371765743541136310324) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610379350219) (lf 747678906030800916) (lf 122610379350219) (lf 122610379350219)) (node (lf 2056411) (lf 8191345269503022563398) (lf 2056411) (lf 2056411))) (node (node (lf 1335331) (lf 927837185984806940) (lf 1335331) (lf 1335331)) (node (lf 12819308705) (lf 1080987063388209236) (lf 12819308705) (lf 12819308705)) (node (lf 1843297) (lf 828744800177422358) (lf 1843297) (lf 1843297)) (lf 3211553))) (node (node (node (lf 598041) (lf 3342681) (lf 598041) (lf 598041)) (node (lf 90673421238059478307651620) (lf 138550679928886) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306960629957) (lf 7305631306099873546252) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941707) (lf 882793493264105504) (lf 1941707) (lf 1941707))) (node (node (lf 2214731789) (lf 12080685108) (lf 2214731789) (lf 2214731789)) (node (lf 1466419) (lf 9371756731943835041836) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 990869989521588238) (lf 48934106488855) (lf 48934106488855)) (node (lf 958563) (lf 8191327243009885143088) (lf 958563) (lf 958563))) (node (node (lf 10805780629) (lf 1080966174076698682) (lf 10805780629) (lf 10805780629)) (node (lf 12416639157) (lf 8855473082258443518004) (lf 12416639157) (lf 12416639157)) (node (lf 51133398294557) (lf 8560117993903508357140) (lf 51133398294557) (lf 51133398294557)) (lf 1148555360443678910)) (node (node (lf 99517413531813) (lf 112155823800348) (lf 99517413531813) (lf 99517413531813)) (node (lf 1613893) (lf 9372081023002843512934) (lf 1613893) (lf 1613893)) (node (lf 123710025212121) (lf 8191246163922941165590) (lf 123710025212121) (lf 123710025212121)) (lf 3457325))) (node (node (node (lf 1646761) (lf 3260777) (lf 1646761) (lf 1646761)) (node (lf 1062944631225090188) (lf 126457528238156) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 52232104501263) (lf 8117396131735627300876) (lf 52232104501263) (lf 52232104501263)) (node (lf 1974509) (lf 8117360116132747804708) (lf 1974509) (lf 1974509))) (node (node (lf 5570224147) (lf 15033491552) (lf 5570224147) (lf 5570224147)) (node (lf 33538930286613) (lf 9298167914032467279916) (lf 33538930286613) (lf 33538930286613)) (node (lf 122609976631447) (lf 675621311992741908) (lf 122609976631447) (lf 122609976631447)) (node (lf 7852433461) (lf 882809985133166652) (lf 7852433461) (lf 7852433461))) (node (node (lf 981886983751221386) (lf 139646903238740) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1126004372998078634) (lf 9371909859828724056118) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 139103053766861) (lf 8117459186528457113620) (lf 139103053766861) (lf 139103053766861)) (lf 3178761)) (node (node (lf 6715398561535624495238) (lf 1144031961552699420) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 127008023109831) (lf 87967574491168) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906414757) (lf 7010510430214329516058) (lf 15906414757) (lf 15906414757)) (lf 3522871))))) (node (node (node (node (node (lf 155659) (lf 3309881) (lf 155659) (lf 155659)) (node (lf 1384489) (lf 1144037459110920220) (lf 1384489) (lf 1384489)) (node (lf 8486466157489704943750) (lf 96763667677232) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 57731273252903) (lf 8117360110635189665818) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1812062219) (lf 3441003) (lf 1812062219) (lf 1812062219)) (node (lf 26941189316623) (lf 117661569302606) (lf 26941189316623) (lf 26941189316623)) (node (lf 113813078204559) (lf 999876089398919180) (lf 113813078204559) (lf 113813078204559)) (node (lf 1941709) (lf 1044925280483246116) (lf 1941709) (lf 1941709))) (node (node (lf 10403111059) (lf 16107044871) (lf 10403111059) (lf 10403111059)) (node (lf 93091568025198314593337364) (lf 9372026947921477763116) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804116066455) (lf 5903651739295679725588) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986798647) (lf 999903577189630012) (lf 7986798647) (lf 7986798647))) (node (node (lf 15944730714125) (lf 1080990363332509798) (lf 15944730714125) (lf 15944730714125)) (node (lf 33539064504365) (lf 9372080996614564446262) (lf 33539064504365) (lf 33539064504365)) (node (lf 138553499295948) (lf 8191327227616722354196) (lf 138553499295948) (lf 138553499295948)) (lf 3326217))) (node (node (node (lf 1335443) (lf 3227975) (lf 1335443) (lf 1335443)) (node (lf 12416524453) (lf 113261375242286) (lf 12416524453) (lf 12416524453)) (node (lf 15638012101) (lf 639588116927201292) (lf 15638012101) (lf 15638012101)) (node (lf 1621353597059530792) (lf 990876586591518746) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 80999653353768227677749252) (lf 3391869) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 131403384938639) (lf 131955757547606) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192781) (lf 7010429358823966933006) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194343) (lf 990883183661121574) (lf 16175194343) (lf 16175194343))) (node (node (lf 98966248267908) (lf 819750793317302277) (lf 98966248267908) (lf 98966248267908)) (node (lf 34638307581975) (lf 1080959575597416494) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101272265) (lf 720657309608706068) (lf 15101272265) (lf 15101272265)) (node (lf 16510681304) (lf 1044956066809086012) (lf 16510681304) (lf 16510681304))) (node (node (lf 85837127663781805736280084) (lf 15033171996) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12819325103) (lf 9371909871923351961676) (lf 12819325103) (lf 12819325103)) (node (lf 123710025162959) (lf 8191093041535610290198) (lf 123710025162959) (lf 123710025162959)) (lf 3211543))) (node (node (node (lf 1171591) (lf 3473749) (lf 1171591) (lf 1171591)) (node (lf 12550791339) (lf 126455917625396) (lf 12550791339) (lf 12550791339)) (node (lf 51132458688525) (lf 8117243009348296425484) (lf 51132458688525) (lf 51132458688525)) (node (lf 893003) (lf 8560081971703559094304) (lf 893003) (lf 893003))) (node (node (lf 113811198697611) (lf 126452897726492) (lf 113811198697611) (lf 113811198697611)) (node (lf 132503030849709) (lf 139654083887216) (lf 132503030849709) (lf 132503030849709)) (node (lf 51133264076821) (lf 738668409583337486) (lf 51133264076821) (lf 51133264076821)) (node (lf 62129454063665) (lf 990888681219260464) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5972893719) (lf 100061195714565) (lf 5972893719) (lf 5972893719)) (node (lf 9076653869361651925158) (lf 9297996781644673400884) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675162) (lf 6789194534027151147028) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852565098911132447113276) (lf 1044957166320730192) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12013838499) (lf 1144013269854748700) (lf 12013838499) (lf 12013838499)) (node (lf 12752126112) (lf 1144052852273938516) (lf 12752126112) (lf 12752126112)) (node (lf 53332689952801) (lf 82468741283862) (lf 53332689952801) (lf 53332689952801)) (lf 3195173))) (node (node (node (lf 1384583) (lf 3490139) (lf 1384583) (lf 1384583)) (node (lf 97318390292645) (lf 117660227125306) (lf 97318390292645) (lf 97318390292645)) (node (lf 990904631520952460) (lf 747674507984289804) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2056395) (lf 990879885126402080) (lf 2056395) (lf 2056395))) (node (node (lf 5436219409) (lf 13691314252) (lf 5436219409) (lf 5436219409)) (node (lf 12550840499) (lf 9297996777246626889772) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038389123694614) (lf 882783597659455502) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 811091) (lf 101160438956088) (lf 811091) (lf 811091))) (node (node (lf 14564139161) (lf 1035940073407561804) (lf 14564139161) (lf 14564139161)) (node (lf 12416622745) (lf 9372080995515052818484) (lf 12416622745) (lf 12416622745)) (node (lf 68725987057749) (lf 990873288056471572) (lf 68725987057749) (lf 68725987057749)) (lf 8523849825)) (node (node (lf 1368103) (lf 1135019264605519900) (lf 1368103) (lf 1368103)) (node (lf 918844288368394372) (lf 675621314609987604) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1013431976714764448) (lf 8191345243114743496726) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3457327)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473723) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046766631) (lf 1144052852273938460) (lf 7046766631) (lf 7046766631)) (node (lf 5973286983) (lf 104461859536956) (lf 5973286983) (lf 5973286983)) (node (lf 131407277777095) (lf 8117396139432208695322) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11476770955) (lf 3457393) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943849737030778894) (lf 131955220676686) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 131405532684431) (lf 891789697402585100) (lf 131405532684431) (lf 131405532684431)) (node (lf 15906480301) (lf 8191345250811324891172) (lf 15906480301) (lf 15906480301))) (node (node (lf 14161240211) (lf 16912539772) (lf 14161240211) (lf 14161240211)) (node (lf 101167217918116) (lf 8855247898978539700270) (lf 101167217918116) (lf 101167217918116)) (node (lf 9076770979996205891734) (lf 693635710502256660) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023639) (lf 990899676335603772) (lf 2023639) (lf 2023639))) (node (node (lf 51129237069837) (lf 1144046255204073479) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723570860077) (lf 1144016568389894202) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825498701915) (lf 7010456384819777716246) (lf 69825498701915) (lf 69825498701915)) (lf 3260685))) (node (node (node (lf 106501) (lf 3490125) (lf 106501) (lf 106501)) (node (lf 15637881001) (lf 123156980039726) (lf 15637881001) (lf 15637881001)) (node (lf 6107537483) (lf 5682263784414951669772) (lf 6107537483) (lf 6107537483)) (node (lf 16175145191) (lf 8191345245313766752282) (lf 16175145191) (lf 16175145191))) (node (node (lf 112711552835723) (lf 3506557) (lf 112711552835723) (lf 112711552835723)) (node (lf 8781505959783715651726) (lf 126458467762266) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1728595) (lf 675618013457858574) (lf 1728595) (lf 1728595)) (node (lf 17114718439) (lf 8117423167627042734118) (lf 17114718439) (lf 17114718439))) (node (node (lf 10256777044238889312262) (lf 963865986695086126) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 101717107957911) (lf 9298167915131978907694) (lf 101717107957911) (lf 101717107957911)) (node (lf 52233044189211) (lf 8560009907512451268628) (lf 52233044189211) (lf 52233044189211)) (node (lf 15571026104) (lf 891820483728162884) (lf 15571026104) (lf 15571026104))) (node (node (lf 1297054836503805968) (lf 17046683676) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 17114325167) (lf 9371981929517390020684) (lf 17114325167) (lf 17114325167)) (node (lf 140202699612375) (lf 8117315072439892623382) (lf 140202699612375) (lf 140202699612375)) (lf 3326231))) (node (node (node (lf 204807) (lf 3473751) (lf 204807) (lf 204807)) (node (lf 6862972516324592599178) (lf 102266795671606) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 51132458639373) (lf 693631312455745548) (lf 51132458639373) (lf 51132458639373)) (node (lf 909355) (lf 855771894291857440) (lf 909355) (lf 909355))) (node (node (lf 927837190414786694) (lf 11543814188) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 132503030849681) (lf 8855220876281263800364) (lf 132503030849681) (lf 132503030849681)) (node (lf 102762974726248130400632900) (lf 792711603769704462) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507057856689) (lf 8191210149419573297200) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3825475609) (lf 1035927978779656246) (lf 3825475609) (lf 3825475609)) (node (lf 9076653868811560468630) (lf 1080962874132299828) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 8117360107336654782484) (lf 1810525) (lf 1810525)) (lf 139105000063196)) (node (node (lf 801734203301724323) (lf 1080963973643681820) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 4765294659) (lf 9372026971011221946454) (lf 4765294659) (lf 4765294659)) (node (lf 6510321745) (lf 1044917583901851670) (lf 6510321745) (lf 6510321745)) (lf 3162407))) (node (node (node (lf 1384581) (lf 3514795) (lf 1384581) (lf 1384581)) (node (lf 130304007577765) (lf 131953878499386) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695823) (lf 7010555458514021908492) (lf 1695823) (lf 1695823)) (node (lf 1941613) (lf 8191345248612301635616) (lf 1941613) (lf 1941613))) (node (node (lf 10805715085) (lf 688133) (lf 10805715085) (lf 10805715085)) (node (lf 12282388643) (lf 9371864818334892130348) (lf 12282388643) (lf 12282388643)) (node (lf 122610110881991) (lf 972855590743834638) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023635) (lf 7969849224932702535736) (lf 2023635) (lf 2023635))) (node (node (lf 120409073868947) (lf 1144026463994478597) (lf 120409073868947) (lf 120409073868947)) (node (lf 1531963) (lf 9371864823832450269238) (lf 1531963) (lf 1531963)) (node (lf 68725987057693) (lf 7969849205141493235732) (lf 68725987057693) (lf 68725987057693)) (lf 3195139)) (node (node (lf 88859811084653856798556166) (lf 119852807913500) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217785703672605851654) (lf 137998776107030) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123709823844512) (lf 720660606801412122) (lf 123709823844512) (lf 123709823844512)) (lf 3244337)))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1597573) (lf 1597573)) (node (lf 3825606697) (lf 113261241024556) (lf 3825606697) (lf 3825606697)) (node (lf 7047028805) (lf 6644432956) (lf 7047028805) (lf 7047028805)) (node (lf 135805189808295) (lf 990876586591354906) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 13624270987) (lf 3424627) (lf 13624270987) (lf 13624270987)) (node (lf 105015240155303) (lf 14630469716) (lf 105015240155303) (lf 105015240155303)) (node (lf 1071978770998050958) (lf 999876089399083020) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7584211023) (lf 8191147093527231856678) (lf 7584211023) (lf 7584211023))) (node (node (lf 46732801187861) (lf 783720902088310828) (lf 46732801187861) (lf 46732801187861)) (node (lf 101167217803412) (lf 8855274920576303972398) (lf 101167217803412) (lf 101167217803412)) (node (lf 53332287348821) (lf 8559982885914686996500) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114783927) (lf 999907975236206652) (lf 17114783927) (lf 17114783927))) (node (node (lf 51129505521685) (lf 12080021532) (lf 51129505521685) (lf 51129505521685)) (node (lf 68723570810909) (lf 9298167921729048674362) (lf 68723570810909) (lf 68723570810909)) (node (lf 52232909938767) (lf 6789122477532624715798) (lf 52232909938767) (lf 52232909938767)) (lf 3244303))) (node (node (node (lf 1155205) (lf 3490127) (lf 1155205) (lf 1155205)) (node (lf 3020251147) (lf 100067638165556) (lf 3020251147) (lf 3020251147)) (node (lf 14698520779) (lf 7010429357724455305228) (lf 14698520779) (lf 14698520779)) (node (lf 16175145161) (lf 747685503100567584) (lf 16175145161) (lf 16175145161))) (node (node (lf 7527046280383705464964) (lf 3408255) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62125695688749) (lf 126458870415456) (lf 62125695688749) (lf 62125695688749)) (node (lf 14698602707) (lf 6125012664882062114830) (lf 14698602707) (lf 14698602707)) (node (lf 17114718383) (lf 999890383050244134) (lf 17114718383) (lf 17114718383))) (node (node (lf 963853893275631750) (lf 1080959575597105159) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101717107859607) (lf 8264961099116549947444) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584816600607743361050) (lf 738671708118220820) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1007675) (lf 990900775847329862) (lf 1007675) (lf 1007675))) (node (node (lf 15100813465) (lf 1080958476085461020) (lf 15100813465) (lf 15100813465)) (node (lf 140200551833775) (lf 1008926169741606996) (lf 140200551833775) (lf 140200551833775)) (node (lf 1144037465621479638) (lf 8117360108436166410262) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3490077))) (node (node (node (lf 335889) (lf 3227993) (lf 335889) (lf 335889)) (node (lf 33538393350157) (lf 119858981978166) (lf 33538393350157) (lf 33538393350157)) (node (lf 121509793849541) (lf 6493974566855176880140) (lf 121509793849541) (lf 121509793849541)) (node (lf 109412288176133264657432618) (lf 999887084515196960) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 2214731791) (lf 11678031918) (lf 2214731791) (lf 2214731791)) (node (lf 16174686377) (lf 8264952087519248678956) (lf 16174686377) (lf 16174686377)) (node (lf 1761367) (lf 855761998687207438) (lf 1761367) (lf 1761367)) (node (lf 132507124990128) (lf 972874282441506864) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10805780631) (lf 102263507550266) (lf 10805780631) (lf 10805780631)) (node (lf 11511025036863824265240) (lf 8855446060660679245876) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332555816989) (lf 7010591491709087449108) (lf 53332555816989) (lf 53332555816989)) (lf 115457101795695841518534718)) (node (node (lf 10773132748219717271556) (lf 1080966172666970140) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 13624729795) (lf 9298194964217533874272) (lf 13624729795) (lf 13624729795)) (node (lf 53332287299617) (lf 8191210135125922136086) (lf 53332287299617) (lf 53332287299617)) (lf 3309863))) (node (node (node (lf 1646737) (lf 3506535) (lf 1646737) (lf 1646737)) (node (lf 1062946280693907620) (lf 13690896460) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 52232104534087) (lf 8560081960708442816524) (lf 52232104534087) (lf 52232104534087)) (node (lf 8389501005) (lf 6789194542823244169252) (lf 8389501005) (lf 8389501005))) (node (node (lf 1543675923) (lf 14630469637) (lf 1543675923) (lf 1543675923)) (node (lf 6863008549520194945170) (lf 9371909854331165917228) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 119311441649815) (lf 5903633724897170210836) (lf 119311441649815) (lf 119311441649815)) (node (lf 137455463973042) (lf 999900278654894136) (lf 137455463973042) (lf 137455463973042))) (node (node (lf 119859250946194) (lf 1144027563506122757) (lf 119859250946194) (lf 119859250946194)) (node (lf 94905178115550791936065562) (lf 1144014369366638646) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 68725718491165) (lf 7305793440084505690132) (lf 68725718491165) (lf 68725718491165)) (lf 3514795)) (node (node (lf 127005338443943) (lf 139646433132572) (lf 127005338443943) (lf 127005338443943)) (node (lf 118211393151171) (lf 137999044706330) (lf 118211393151171) (lf 118211393151171)) (node (lf 15906709701) (lf 8560009910810986151962) (lf 15906709701) (lf 15906709701)) (lf 3408183)))) (node (node (node (node (lf 1597575) (lf 3293509) (lf 1597575) (lf 1597575)) (node (lf 11879653543) (lf 139649520484396) (lf 11879653543) (lf 11879653543)) (node (lf 13490512069) (lf 122052435230780) (lf 13490512069) (lf 13490512069)) (node (lf 1108016365720617126) (lf 8117423161029972967450) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1155085) (lf 3449251) (lf 1155085) (lf 1155085)) (node (lf 131403519221903) (lf 16912449620) (lf 131403519221903) (lf 131403519221903)) (node (lf 62127843434573) (lf 8191345237617185357836) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449927727) (lf 8117396146029278461990) (lf 7449927727) (lf 7449927727))) (node (node (lf 810731505810817156) (lf 1135001673023848492) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638441930775) (lf 8265060175009817395246) (lf 34638441930775) (lf 34638441930775)) (node (lf 15101272279) (lf 6789122476433113088020) (lf 15101272279) (lf 15101272279)) (node (lf 16577798361) (lf 127550328799292) (lf 16577798361) (lf 16577798361))) (node (node (lf 33537050976269) (lf 13825064988) (lf 33537050976269) (lf 33537050976269)) (node (lf 69823216705591) (lf 1008918473160163404) (lf 69823216705591) (lf 69823216705591)) (node (lf 12913153249393756520526) (lf 8191075027137100775446) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3277077))) (node (node (node (lf 122887) (lf 3293521) (lf 122887) (lf 122887)) (node (lf 11611234467) (lf 12080283700) (lf 11611234467) (lf 11611234467)) (node (lf 13893197963) (lf 8117234002149041668108) (lf 13893197963) (lf 13893197963)) (node (lf 16175145129) (lf 7305703374689027883040) (lf 16175145129) (lf 16175145129))) (node (node (lf 9961448974183116652550) (lf 3539327) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11216124826914660876304) (lf 131956831289446) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14698569875) (lf 720654009731645454) (lf 14698569875) (lf 14698569875)) (node (lf 62129722695761) (lf 828759093828583472) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1253401) (lf 927840484519739397) (lf 1253401) (lf 1253401)) (node (lf 100617327796375) (lf 7600896326860307644468) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610379350171) (lf 7010510426915794632724) (lf 122610379350171) (lf 122610379350171)) (node (lf 2056379) (lf 990910671452045392) (lf 2056379) (lf 2056379))) (node (node (lf 2617548835) (lf 1008901980485435420) (lf 2617548835) (lf 2617548835)) (node (lf 12819243169) (lf 1135030259721961556) (lf 12819243169) (lf 12819243169)) (node (lf 53332690051153) (lf 8117396137233185439766) (lf 53332690051153) (lf 53332690051153)) (lf 3244321))) (node (node (node (lf 598057) (lf 3359067) (lf 598057) (lf 598057)) (node (lf 90673421184014633310388236) (lf 139650191573046) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 121509793800333) (lf 720652911562194956) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941675) (lf 891800692518862880) (lf 1941675) (lf 1941675))) (node (node (lf 3288473613) (lf 12080701492) (lf 3288473613) (lf 3288473613)) (node (lf 3691421747) (lf 6863008545114027376684) (lf 3691421747) (lf 3691421747)) (node (lf 47834326425623) (lf 999877188910546958) (lf 47834326425623) (lf 47834326425623)) (node (lf 958547) (lf 8191345257408394657840) (lf 958547) (lf 958547))) (node (node (lf 12416393365) (lf 1080966172666970119) (lf 12416393365) (lf 12416393365)) (node (lf 101717107974313) (lf 9298194940028278063156) (lf 101717107974313) (lf 101717107974313)) (node (lf 68725718605901) (lf 855765297222090772) (lf 68725718605901) (lf 68725718605901)) (lf 1148555360443547838)) (node (node (lf 11611218085) (lf 963882476215304220) (lf 11611218085) (lf 11611218085)) (node (lf 11953832472922519257092) (lf 16845135932) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 123710025212065) (lf 972859988790345750) (lf 123710025212065) (lf 123710025212065)) (lf 3506477))) (node (node (node (lf 7379454317793767374980) (lf 3309929) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1062946280693858444) (lf 131955086458956) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 100949364644900102929465414) (lf 855760899175579660) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980517101) (lf 7010591500505180471332) (lf 16980517101) (lf 16980517101))) (node (node (lf 10134659219) (lf 15435874309) (lf 10134659219) (lf 10134659219)) (node (lf 64325524332597) (lf 9371954890327439704108) (lf 64325524332597) (lf 64325524332597)) (node (lf 118211661586583) (lf 7010438369321756573716) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523800679) (lf 891817184522125372) (lf 8523800679) (lf 8523800679))) (node (node (lf 18143888236565) (lf 1080981567239487574) (lf 18143888236565) (lf 18143888236565)) (node (lf 1126004372998078618) (lf 9298140897932261146678) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139103322218701) (lf 8191246162823429537812) (lf 139103322218701) (lf 139103322218701)) (lf 3211529)) (node (node (lf 8486285992611741450374) (lf 1008926169741606940) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7896134315035445444742) (lf 90166597746724) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15839592644) (lf 8117315074638915878938) (lf 15839592644) (lf 15839592644)) (lf 3178809))))) (node (node (node (node (node (lf 286731) (lf 3359035) (lf 286731) (lf 286731)) (node (lf 2751782949) (lf 1135033558256893980) (lf 2751782949) (lf 2751782949)) (node (lf 1646665) (lf 96765278289968) (lf 1646665) (lf 1646665)) (node (lf 108203214782563847118798918) (lf 8560081968405024210970) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 5033287691) (lf 3457387) (lf 5033287691) (lf 5033287691)) (node (lf 34637904994319) (lf 119860592590926) (lf 34637904994319) (lf 34637904994319)) (node (lf 122609439694991) (lf 855760900383555596) (lf 122609439694991) (lf 122609439694991)) (node (lf 1941677) (lf 8191210142822503530532) (lf 1941677) (lf 1941677))) (node (node (lf 12013723795) (lf 16107233392) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025196665124454420) (lf 9372080991117006307372) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798002144061571270) (lf 6125012668180596998164) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986667575) (lf 1044939574134423612) (lf 7986667575) (lf 7986667575))) (node (node (lf 33537051025429) (lf 1135039056419192944) (lf 33537051025429) (lf 33537051025429)) (node (lf 33539064504349) (lf 8855364999165921312826) (lf 33539064504349) (lf 33539064504349)) (node (lf 1826911) (lf 8191345242015231868948) (lf 1826911) (lf 1826911)) (lf 3178765))) (node (node (node (lf 1597587) (lf 3260743) (lf 1597587) (lf 1597587)) (node (lf 15637749925) (lf 11677630510) (lf 15637749925) (lf 15637749925)) (node (lf 15638143177) (lf 7010402336126691033100) (lf 15638143177) (lf 15638143177)) (node (lf 16175145191) (lf 999883785980477466) (lf 16175145191) (lf 16175145191))) (node (node (lf 81000833945388945089052676) (lf 3416479) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7010555477762724118670) (lf 138552827412566) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 101553310987325458780586000) (lf 666610815545278478) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114734831) (lf 1044926379994873894) (lf 17114734831) (lf 17114734831))) (node (node (lf 1237015) (lf 819750798618968110) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 8855401021365870575662) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101272217) (lf 7969714097152671875092) (lf 15101272217) (lf 15101272217)) (node (lf 16510681272) (lf 1044957166320730172) (lf 16510681272) (lf 16510681272))) (node (node (lf 85837127663781805736280076) (lf 15435874332) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 17114325179) (lf 8265123241897275113548) (lf 17114325179) (lf 17114325179)) (node (lf 140202833862871) (lf 747680005542428694) (lf 140202833862871) (lf 140202833862871)) (lf 3227927))) (node (node (node (lf 1237127) (lf 3490133) (lf 1237127) (lf 1237127)) (node (lf 11745452171) (lf 131953475846196) (lf 11745452171) (lf 11745452171)) (node (lf 51132727140421) (lf 8191029985643268849676) (lf 51132727140421) (lf 51132727140421)) (node (lf 892971) (lf 828750296393383968) (lf 892971) (lf 892971))) (node (node (lf 783705509597364358) (lf 131950321729564) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11879702697) (lf 139654889193596) (lf 11879702697) (lf 11879702697)) (node (lf 48933972254741) (lf 6494001589552452780046) (lf 48933972254741) (lf 48933972254741)) (node (lf 7583965233) (lf 999895880608219184) (lf 7583965233) (lf 7583965233))) (node (node (lf 2214797333) (lf 100064484294710) (lf 2214797333) (lf 2214797333)) (node (lf 9076653869361651925142) (lf 9371783757939645825076) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029609626) (lf 792714902304587796) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105000063196) (lf 8560289170271767347292) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 11476983971) (lf 927841584031383580) (lf 11476983971) (lf 11476983971)) (node (lf 104465954111648) (lf 9371927891819419615318) (lf 104465954111648) (lf 104465954111648)) (node (lf 6510338081) (lf 972859988790181910) (lf 6510338081) (lf 6510338081)) (lf 3260709))) (node (node (node (lf 1646727) (lf 3539291) (lf 1646727) (lf 1646727)) (node (lf 97318390292621) (lf 119859250413626) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062962225558880396) (lf 7010510422517748121612) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056363) (lf 999887084515360800) (lf 2056363) (lf 2056363))) (node (node (lf 9731956877) (lf 13825064965) (lf 9731956877) (lf 9731956877)) (node (lf 12148170915) (lf 9371783753541599313964) (lf 12148170915) (lf 12148170915)) (node (lf 122610110882003) (lf 8191237152325639897102) (lf 122610110882003) (lf 122610110882003)) (node (lf 811059) (lf 990893079265771576) (lf 811059) (lf 811059))) (node (node (lf 1269787) (lf 1080976069681348684) (lf 1269787) (lf 1269787)) (node (lf 1515701) (lf 8264979114614571089974) (lf 1515701) (lf 1515701)) (node (lf 53332555767837) (lf 999880487445430292) (lf 53332555767837) (lf 53332555767837)) (lf 8523751521)) (node (node (lf 56628540153895) (lf 1144026463994478620) (lf 56628540153895) (lf 56628540153895)) (node (lf 1630279) (lf 1130500273425743892) (lf 1630279) (lf 1630279)) (node (lf 1013431976714764448) (lf 8560289131788860375062) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3522863)))) (node (node (node (node (lf 1138821) (lf 3506491) (lf 1138821) (lf 1138821)) (node (lf 3288670245) (lf 98967589650476) (lf 3288670245) (lf 3288670245)) (node (lf 7047028807) (lf 138001460478012) (lf 7047028807) (lf 7047028807)) (node (lf 135805324288199) (lf 855768595756974106) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 13624254603) (lf 3482023) (lf 13624254603) (lf 13624254603)) (node (lf 97318524510375) (lf 138552290541646) (lf 97318524510375) (lf 97318524510375)) (node (lf 1071978770998051014) (lf 8117459182130410602508) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1957999) (lf 792724797909237798) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 17046683653) (lf 1220629) (lf 1220629)) (node (lf 101167217918100) (lf 9297969756748374245422) (lf 101167217918100) (lf 101167217918100)) (node (lf 9076798002144061472918) (lf 693635711844433940) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023607) (lf 108857020432444) (lf 2023607) (lf 2023607))) (node (node (lf 51131384569883) (lf 1144052852743716988) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570860061) (lf 8855401027962940342330) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332690001999) (lf 8117261029244364079126) (lf 53332690001999) (lf 53332690001999)) (lf 3293453))) (node (node (node (lf 172037) (lf 3408207) (lf 172037) (lf 172037)) (node (lf 1400875) (lf 131953073193006) (lf 1400875) (lf 1400875)) (node (lf 6107553867) (lf 5903624713299868942348) (lf 6107553867) (lf 6107553867)) (node (lf 15638257865) (lf 8560280126788628873242) (lf 15638257865) (lf 15638257865))) (node (node (lf 112711552868493) (lf 3539325) (lf 112711552868493) (lf 112711552868493)) (node (lf 8781505959783715618958) (lf 131956025983066) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5839167571) (lf 7010438366023221690382) (lf 5839167571) (lf 5839167571)) (node (lf 16040911055) (lf 8560145025396877279270) (lf 16040911055) (lf 16040911055))) (node (node (lf 118207768879251) (lf 1008901982968873006) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015777091751) (lf 9371954891426951331886) (lf 105015777091751) (lf 105015777091751)) (node (lf 104576584825608357357961290) (lf 6493992585651732906004) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1024123) (lf 8191246189211708604484) (lf 1024123) (lf 1024123))) (node (node (lf 10625756950164750401552) (lf 783720896249823260) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 105015911309487) (lf 9372081008709192351820) (lf 105015911309487) (lf 105015911309487)) (node (lf 140202699612367) (lf 8191102048734865047574) (lf 140202699612367) (lf 140202699612367)) (lf 3162395))) (node (node (node (lf 335879) (lf 3490135) (lf 335879) (lf 335879)) (node (lf 1417261) (lf 112162400469046) (lf 1417261) (lf 1417261)) (node (lf 59928551661581) (lf 8117261023746805940236) (lf 59928551661581) (lf 59928551661581)) (node (lf 811083) (lf 87966299422752) (lf 811083) (lf 811083))) (node (node (lf 927837190347636870) (lf 11543085063) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 11879686313) (lf 9371729710346070769708) (lf 11879686313) (lf 11879686313)) (node (lf 102762974726248130400632852) (lf 792711605111881742) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507124990184) (lf 882802289357127728) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 5972959257) (lf 1080963975053443126) (lf 5972959257) (lf 5972959257)) (node (lf 1515577) (lf 9371909858729212428340) (lf 1515577) (lf 1515577)) (node (lf 53332555817045) (lf 8191147083631627206676) (lf 53332555817045) (lf 53332555817045)) (lf 2089087)) (node (node (lf 1351717) (lf 1135007169977434140) (lf 1351717) (lf 1351717)) (node (lf 13356277955) (lf 9298167939321234718810) (lf 13356277955) (lf 13356277955)) (node (lf 53332555735073) (lf 855766397941694486) (lf 53332555735073) (lf 53332555735073)) (lf 3211559))) (node (node (node (lf 1646725) (lf 3408231) (lf 1646725) (lf 1646725)) (node (lf 130304007577741) (lf 138550948364346) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232238784583) (lf 7231916387398939181068) (lf 52232238784583) (lf 52232238784583)) (node (lf 8389533805) (lf 8560280130087163756576) (lf 8389533805) (lf 8389533805))) (node (node (lf 11879456909) (lf 1106004) (lf 11879456909) (lf 11879456909)) (node (lf 12282388627) (lf 9371873825534146887724) (lf 12282388627) (lf 12282388627)) (node (lf 135804653084887) (lf 990869989521752078) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023603) (lf 8117423177522647384120) (lf 2023603) (lf 2023603))) (node (node (lf 120409073868939) (lf 1144026464464650316) (lf 120409073868939) (lf 120409073868939)) (node (lf 94905178124558541550665770) (lf 8265069186607118663734) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725718556749) (lf 8117423157731438084116) (lf 68725718556749) (lf 68725718556749)) (lf 3260675)) (node (node (lf 88859811120682653817520134) (lf 123151745450012) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821732469624815622) (lf 1130525562327777302) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 843875) (lf 720660608143589402) (lf 843875) (lf 843875)) (lf 3309873)))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 1138823) (lf 1138823)) (node (lf 7046832169) (lf 123156845821996) (lf 7046832169) (lf 7046832169)) (node (lf 5973352521) (lf 118753900298300) (lf 5973352521) (lf 5973352521)) (node (lf 1108016365787996358) (lf 999883785980313626) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 11476885643) (lf 3473779) (lf 11476885643) (lf 11476885643)) (node (lf 97318524477583) (lf 15033172052) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071978770998018190) (lf 1044912086343876620) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7584210991) (lf 828753594928267302) (lf 7584210991) (lf 7584210991))) (node (node (lf 83417800140907063963435012) (lf 918828887084204039) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1499191) (lf 9297996778346138517550) (lf 1499191) (lf 1499191)) (node (lf 103971162662587912732344344) (lf 6051252713483388846100) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16577781975) (lf 118753162035260) (lf 16577781975) (lf 16577781975))) (node (node (lf 33537319477261) (lf 12214255644) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570745373) (lf 9298239979323086733370) (lf 68723570745373) (lf 68723570745373)) (node (lf 69825364451415) (lf 720658407778156566) (lf 69825364451415) (lf 69825364451415)) (lf 3260687))) (node (node (node (lf 1220741) (lf 3211601) (lf 1220741) (lf 1220741)) (node (lf 3959808043) (lf 102266661453876) (lf 3959808043) (lf 3959808043)) (node (lf 13758980235) (lf 7231790286609372577804) (lf 13758980235) (lf 13758980235)) (node (lf 1908937) (lf 747685504442744864) (lf 1908937) (lf 1908937))) (node (node (lf 918828891447050372) (lf 3441023) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11215841098488869093392) (lf 131956428636256) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14430134467) (lf 693632411967373326) (lf 14430134467) (lf 14430134467)) (node (lf 16040714415) (lf 8191327237512327004198) (lf 16040714415) (lf 16040714415))) (node (node (lf 7896026202252887867526) (lf 1135002772535476270) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802102669479) (lf 8855256909476329340980) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825607806998102042) (lf 8560027921910960783380) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2072827) (lf 999907975236288582) (lf 2072827) (lf 2072827))) (node (node (lf 15100813457) (lf 1135001672419213340) (lf 15100813457) (lf 15100813457)) (node (lf 1144019321196298414) (lf 1135026961187029076) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1144037465621446862) (lf 8191147084731138834454) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3522845))) (node (node (node (lf 598033) (lf 3277145) (lf 598033) (lf 598033)) (node (lf 33538124849165) (lf 123157516910646) (lf 33538124849165) (lf 33538124849165)) (node (lf 112713566560397) (lf 720652910220017676) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958125) (lf 1044923081459990560) (lf 1958125) (lf 1958125))) (node (node (lf 3288473615) (lf 11678048302) (lf 3288473615) (lf 3288473615)) (node (lf 16174686353) (lf 8855247897879028072492) (lf 16174686353) (lf 16174686353)) (node (lf 52232775721031) (lf 891790796243042318) (lf 52232775721031) (lf 52232775721031)) (node (lf 132507124957360) (lf 990888681219424304) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 12416393367) (lf 963872583764852794) (lf 12416393367) (lf 12416393367)) (node (lf 1405154423445192728) (lf 9298167918430513791028) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 51133398294605) (lf 828743700665794580) (lf 51133398294605) (lf 51133398294605)) (lf 140203773386943)) (node (node (lf 99517413499043) (lf 1135009369000722460) (lf 99517413499043) (lf 99517413499043)) (node (lf 14161600707) (lf 9371981940512506298464) (lf 14161600707) (lf 14161600707)) (node (lf 6510288929) (lf 8191237156723686408214) (lf 6510288929) (lf 6510288929)) (lf 3326247))) (node (node (node (lf 1384601) (lf 3539303) (lf 1384601) (lf 1384601)) (node (lf 8707655931444491223180) (lf 117661435084876) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 43435743043599) (lf 7010591487311040937996) (lf 43435743043599) (lf 43435743043599)) (node (lf 8389500973) (lf 792723698397610020) (lf 8389500973) (lf 8389500973))) (node (node (lf 1812111379) (lf 14630838362) (lf 1812111379) (lf 1812111379)) (node (lf 1482805) (lf 8265123224305089069100) (lf 1482805) (lf 1482805)) (node (lf 135804250415255) (lf 6124994653782087483412) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389566549) (lf 8191327247407931654200) (lf 8389566549) (lf 8389566549))) (node (node (lf 119859250946186) (lf 1144027563976278094) (lf 119859250946186) (lf 119859250946186)) (node (lf 94905178124557991190806554) (lf 8486466144289054965814) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123709890977997) (lf 8191237155624174780436) (lf 123709890977997) (lf 123709890977997)) (lf 3547567)) (node (node (lf 127005875298467) (lf 1008923970718318620) (lf 127005875298467) (lf 127005875298467)) (node (lf 127007486173379) (lf 1130524463084568602) (lf 127007486173379) (lf 127007486173379)) (node (lf 15906709669) (lf 738675005310926874) (lf 15906709669) (lf 15906709669)) (lf 3424567)))) (node (node (node (node (lf 1204363) (lf 3342661) (lf 1204363) (lf 1204363)) (node (lf 12416524455) (lf 98967723868206) (lf 12416524455) (lf 12416524455)) (node (lf 14564270279) (lf 127550328954940) (lf 14564270279) (lf 14564270279)) (node (lf 1908841) (lf 8117450182627737239578) (lf 1908841) (lf 1908841))) (node (node (lf 15944059559947) (lf 3187075) (lf 15944059559947) (lf 15944059559947)) (node (lf 96218744414351) (lf 17046683732) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843434569) (lf 5903624714399380570126) (lf 62127843434569) (lf 62127843434569)) (node (lf 8523735119) (lf 855775192826740774) (lf 8523735119) (lf 8523735119))) (node (node (lf 83572884127876) (lf 1144008871808172037) (lf 83572884127876) (lf 83572884127876)) (node (lf 31339772698647) (lf 8265069182209072152622) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709622509721) (lf 720657308266528788) (lf 123709622509721) (lf 123709622509721)) (node (lf 16577798329) (lf 990910671452045372) (lf 16577798329) (lf 16577798329))) (node (node (lf 51129237020685) (lf 688156) (lf 51129237020685) (lf 51129237020685)) (node (lf 69823216705583) (lf 1080976068271833164) (lf 69823216705583) (lf 69823216705583)) (node (lf 123710025195735) (lf 6789140491931134230550) (lf 123710025195735) (lf 123710025195735)) (lf 3293461))) (node (node (node (lf 188423) (lf 3342673) (lf 188423) (lf 188423)) (node (lf 12550774955) (lf 117659824472116) (lf 12550774955) (lf 12550774955)) (node (lf 14698504387) (lf 8191020978444014092300) (lf 14698504387) (lf 14698504387)) (node (lf 909421) (lf 792721500716531744) (lf 909421) (lf 909421))) (node (node (lf 9961593089371192508422) (lf 1105925) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 97318524526761) (lf 138553901154406) (lf 97318524526761) (lf 97318524526761)) (node (lf 981902380672499858) (lf 720654011073822734) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7584194609) (lf 8117396151526836600880) (lf 7584194609) (lf 7584194609))) (node (node (lf 1677910037) (lf 1080962875541815348) (lf 1677910037) (lf 1677910037)) (node (lf 105015642742935) (lf 8043618184630142189620) (lf 105015642742935) (lf 105015642742935)) (node (lf 121510733439131) (lf 7305658332095684329492) (lf 121510733439131) (lf 121510733439131)) (node (lf 2072701) (lf 999917870841004112) (lf 2072701) (lf 2072701))) (node (node (lf 3422904355) (lf 1135002771930857500) (lf 3422904355) (lf 3422904355)) (node (lf 12416589985) (lf 1144037459110920276) (lf 12416589985) (lf 12416589985)) (node (lf 53332690018385) (lf 855766396733718550) (lf 53332690018385) (lf 53332690018385)) (lf 3277089))) (node (node (node (lf 79791760605869320014184452) (lf 3391835) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 90673421238059478307651596) (lf 112162668904506) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130305886822541) (lf 8117288045344570212364) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056431) (lf 8117459193125526880288) (lf 2056431) (lf 2056431))) (node (node (lf 5435957261) (lf 12214255621) (lf 5435957261) (lf 5435957261)) (node (lf 3959857203) (lf 8264961094718503436332) (lf 3959857203) (lf 3959857203)) (node (lf 52232641372183) (lf 855761999895183374) (lf 52232641372183) (lf 52232641372183)) (node (lf 958515) (lf 8560280138883256778800) (lf 958515) (lf 958515))) (node (node (lf 14563877013) (lf 1144016568860000314) (lf 14563877013) (lf 14563877013)) (node (lf 12416639157) (lf 9371981916323250487348) (lf 12416639157) (lf 12416639157)) (node (lf 51133398229021) (lf 882786895388966932) (lf 51133398229021) (lf 51133398229021)) (lf 1148555359906676926)) (node (node (lf 12148088997) (lf 981896874993221660) (lf 12148088997) (lf 12148088997)) (node (lf 11953868501719538221060) (lf 76972458213388) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 123710025179297) (lf 990874387568263190) (lf 123710025179297) (lf 123710025179297)) (lf 3522861))) (node (node (node (lf 1138699) (lf 3342697) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 138552156323916) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929465358) (lf 76971183144972) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175177933) (lf 828752496758816804) (lf 16175177933) (lf 16175177933))) (node (node (lf 10403094675) (lf 15436144742) (lf 10403094675) (lf 10403094675)) (node (lf 31339638464533) (lf 9298194935630231552044) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804653068487) (lf 7969669061156398088212) (lf 135804653068487) (lf 135804653068487)) (node (lf 8523800663) (lf 104458973855804) (lf 8523800663) (lf 8523800663))) (node (node (lf 18143888236557) (lf 1080981565829988359) (lf 18143888236557) (lf 18143888236557)) (node (lf 1126004372998013082) (lf 9371927874227233570870) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 123160135155916) (lf 990873288056635412) (lf 123160135155916) (lf 123160135155916)) (lf 3227913)) (node (node (lf 8486322021408760414342) (lf 1135026961187029020) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8486430125394151096454) (lf 792724802137096230) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15839592612) (lf 792718200839471130) (lf 15839592612) (lf 15839592612)) (lf 3211577))))) (node (node (node (node (node (lf 548875) (lf 3391803) (lf 548875) (lf 548875)) (node (lf 3288670247) (lf 1135039055815114780) (lf 3288670247) (lf 3288670247)) (node (lf 4899528773) (lf 101161714024504) (lf 4899528773) (lf 4899528773)) (node (lf 108203214782563847118798886) (lf 828746997858500634) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 9597722763) (lf 3285391) (lf 9597722763) (lf 9597722763)) (node (lf 34637770711055) (lf 123159127523406) (lf 34637770711055) (lf 34637770711055)) (node (lf 131406606491847) (lf 8117423153333391573004) (lf 131406606491847) (lf 131406606491847)) (node (lf 16980484301) (lf 891802891542118436) (lf 16980484301) (lf 16980484301))) (node (node (lf 14161207443) (lf 16912449541) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740181) (lf 6862999539014284247086) (lf 101716973740181) (lf 101716973740181)) (node (lf 8191327264458147414166) (lf 6493947549655459119124) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2089207) (lf 107757508788284) (lf 2089207) (lf 2089207))) (node (node (lf 51129237069845) (lf 1144046255204073477) (lf 51129237069845) (lf 51129237069845)) (node (lf 68723570860085) (lf 9298086856935755857978) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690034775) (lf 8560280123490093989908) (lf 53332690034775) (lf 53332690034775)) (lf 3195149))) (node (node (node (lf 1597603) (lf 3293511) (lf 1597603) (lf 1597603)) (node (lf 12416589993) (lf 117659421818926) (lf 12416589993) (lf 12416589993)) (node (lf 1663051) (lf 639588118269378572) (lf 1663051) (lf 1663051)) (node (lf 1908967) (lf 1044919782925271066) (lf 1908967) (lf 1908967))) (node (node (lf 81000834017446539126980612) (lf 3441021) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8781505959783715651750) (lf 139652339056726) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 101553901350691461298454544) (lf 8117234003248553295886) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175194319) (lf 855775194034716710) (lf 16175194319) (lf 16175194319))) (node (node (lf 10256632912558071889926) (lf 837765192095219717) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 93696104730988573316399126) (lf 9371909855430677545006) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1008925627905540248) (lf 8117288049742616723476) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16510550200) (lf 999903577189777470) (lf 16510550200) (lf 16510550200))) (node (node (lf 85837127663780156267462668) (lf 16107044892) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12819292335) (lf 9298140910026889052236) (lf 12819292335) (lf 12819292335)) (node (lf 140202833862863) (lf 7010510428015306260502) (lf 140202833862863) (lf 140202833862863)) (lf 3277079))) (node (node (node (lf 1368199) (lf 3408215) (lf 1368199) (lf 1368199)) (node (lf 12550758563) (lf 138550545711156) (lf 12550758563) (lf 12550758563)) (node (lf 44535388872717) (lf 5903651734897633214476) (lf 44535388872717) (lf 44535388872717)) (node (lf 909411) (lf 828750297735561248) (lf 909411) (lf 909411))) (node (node (lf 927820697673220230) (lf 131948911755271) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11879702673) (lf 6641611587432091074604) (lf 11879702673) (lf 11879702673)) (node (lf 64327403610133) (lf 747675607495917582) (lf 64327403610133) (lf 64327403610133)) (node (lf 111225344864161882050265136) (lf 1044931877553012784) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 3825410069) (lf 963870384741597238) (lf 3825410069) (lf 3825410069)) (node (lf 9076626847213796245654) (lf 8265069185507607035956) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224362949183415074970) (lf 7010555462912068419604) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 16980590828)) (node (node (lf 12013854883) (lf 100061195714588) (lf 12013854883) (lf 12013854883)) (node (lf 12349472928) (lf 9298167937122211463254) (lf 12349472928) (lf 12349472928)) (node (lf 53332555800657) (lf 990874387568099350) (lf 53332555800657) (lf 53332555800657)) (lf 3309861))) (node (node (node (lf 1187973) (lf 3318163) (lf 1187973) (lf 1187973)) (node (lf 95119232770189) (lf 123157785346106) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062970472097464460) (lf 747674509326467084) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1663147) (lf 1044923081460154400) (lf 1663147) (lf 1663147))) (node (node (lf 10805715087) (lf 13825515598) (lf 10805715087) (lf 10805715087)) (node (lf 12148170899) (lf 8855355984270085161004) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748167) (lf 7969885230639977381902) (lf 119311441748167) (lf 119311441748167)) (node (lf 111830139851395718072385586) (lf 1044936275599523896) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 50031738724379) (lf 1080976068271767559) (lf 50031738724379) (lf 50031738724379)) (node (lf 1515689) (lf 9297996782744185028662) (lf 1515689) (lf 1515689)) (node (lf 68725987057741) (lf 1044916484390223892) (lf 68725987057741) (lf 68725987057741)) (lf 8389533793)) (node (node (lf 56628540203047) (lf 1035941170838618140) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630687948871) (lf 81370504724500) (lf 56630687948871) (lf 56630687948871)) (node (lf 123709958095008) (lf 6125039693076896153626) (lf 123709958095008) (lf 123709958095008)) (lf 3178801)))) (node (node (node (node (lf 1204357) (lf 3522875) (lf 1204357) (lf 1204357)) (node (lf 3825541157) (lf 102266124582956) (lf 3825541157) (lf 3825541157)) (node (lf 5436416069) (lf 107758783856700) (lf 5436416069) (lf 5436416069)) (node (lf 128108608413863) (lf 84667764539418) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10403045515) (lf 3359091) (lf 10403045515) (lf 10403045515)) (node (lf 105015240155307) (lf 139651802185806) (lf 105015240155307) (lf 105015240155307)) (node (lf 999912930287337614) (lf 8191246158425383026700) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7584211047) (lf 792724799251415078) (lf 7584211047) (lf 7584211047))) (node (node (lf 46731190509587) (lf 17046741118) (lf 46731190509587) (lf 46731190509587)) (node (lf 828761849185206420) (lf 9371756733043346669614) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9076798001593970114710) (lf 8117261028144852451348) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783975) (lf 972886377069330492) (lf 17114783975) (lf 17114783975))) (node (node (lf 18143888187405) (lf 11543085084) (lf 18143888187405) (lf 18143888187405)) (node (lf 33538661785629) (lf 8855419042361449857082) (lf 33538661785629) (lf 33538661785629)) (node (lf 69825498701911) (lf 8191048005539336503318) (lf 69825498701911) (lf 69825498701911)) (lf 3162383))) (node (node (node (lf 303109) (lf 3440975) (lf 303109) (lf 303109)) (node (lf 3154485291) (lf 138550143057966) (lf 3154485291) (lf 3154485291)) (node (lf 13893214411) (lf 6124985642184786214924) (lf 13893214411) (lf 13893214411)) (node (lf 15638257833) (lf 6789140497428692369440) (lf 15638257833) (lf 15638257833))) (node (node (lf 774698310208405636) (lf 3359103) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8781505959233624260750) (lf 138553095848026) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6107603027) (lf 7305586271203111387150) (lf 6107603027) (lf 6107603027)) (node (lf 16040911023) (lf 972868784883367974) (lf 16040911023) (lf 16040911023))) (node (node (lf 118209782145171) (lf 1035923580733145134) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015777091735) (lf 8855473078959908634670) (lf 105015777091735) (lf 105015777091735)) (node (lf 104576584825608357357961242) (lf 7010501419716539875348) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1040507) (lf 999906875724660804) (lf 1040507) (lf 1040507))) (node (node (lf 1297089471455625232) (lf 810742494416699420) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 140200551866551) (lf 1080981565829988436) (lf 140200551866551) (lf 140200551866551)) (node (lf 140202699579599) (lf 792716001816215574) (lf 140202699579599) (lf 140202699579599)) (lf 3244315))) (node (node (node (lf 204805) (lf 3178841) (lf 204805) (lf 204805)) (node (lf 33538393350181) (lf 113261912113206) (lf 33538393350181) (lf 33538393350181)) (node (lf 59929625468941) (lf 8191048000041778364428) (lf 59929625468941) (lf 59929625468941)) (node (lf 811051) (lf 972865486348320800) (lf 811051) (lf 811051))) (node (node (lf 1187857) (lf 11543830572) (lf 1187857) (lf 1187857)) (node (lf 11879686289) (lf 6715425585324827770924) (lf 11879686289) (lf 11879686289)) (node (lf 102762974708232082422267924) (lf 8117360104038119899150) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1085498367919587504) (lf 8117450194722365145136) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5973155865) (lf 1135007170581987382) (lf 5973155865) (lf 5973155865)) (node (lf 31339772813353) (lf 9371927873127721943092) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332555817037) (lf 8560081965106489327636) (lf 53332555817037) (lf 53332555817037)) (lf 8523800639)) (node (node (lf 88253503491431971867082756) (lf 1144014369366392860) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13624713411) (lf 9371981937213971415130) (lf 13624713411) (lf 13624713411)) (node (lf 6510321697) (lf 7969849206241004863510) (lf 6510321697) (lf 6510321697)) (lf 3227943))) (node (node (node (lf 1253521) (lf 3424615) (lf 1253521) (lf 1253521)) (node (lf 130303739076749) (lf 139650460008506) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535523106831) (lf 792710505600253964) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584194637) (lf 747687702123823140) (lf 7584194637) (lf 7584194637))) (node (node (lf 11879587985) (lf 14362001413) (lf 11879587985) (lf 11879587985)) (node (lf 12550824099) (lf 1080958476085788716) (lf 12550824099) (lf 12550824099)) (node (lf 122610110881943) (lf 8191327224318187470862) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056403) (lf 972878680488017976) (lf 2056403) (lf 2056403))) (node (node (lf 102264984453258) (lf 113255335444485) (lf 102264984453258) (lf 102264984453258)) (node (lf 94905178124558541550665754) (lf 981884780365381686) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51132995575837) (lf 8191210134026410508308) (lf 51132995575837) (lf 51132995575837)) (lf 3416479)) (node (node (lf 88859811120685952352403462) (lf 131948912214044) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821735768226848774) (lf 1130500273828397082) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 811075) (lf 8117288053041151606810) (lf 811075) (lf 811075)) (lf 3375413)))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 1204359) (lf 1204359)) (node (lf 7046897705) (lf 131952938975276) (lf 7046897705) (lf 7046897705)) (node (lf 7047094345) (lf 120952923586620) (lf 7047094345) (lf 7047094345)) (node (lf 1108016365787996326) (lf 1044919782925107226) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 13624369291) (lf 3506547) (lf 13624369291) (lf 13624369291)) (node (lf 105015240155279) (lf 15435874388) (lf 105015240155279) (lf 105015240155279)) (node (lf 8781650092016033906830) (lf 8117540246923703418892) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8523735143) (lf 7010591501604692099110) (lf 8523735143) (lf 8523735143))) (node (node (lf 83418980732527781374738436) (lf 1080958477495304236) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 31339772796951) (lf 9371783754641110941742) (lf 31339772796951) (lf 31339772796951)) (node (lf 12691792317210438467608) (lf 6125039689778361270292) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16577781943) (lf 120952453726268) (lf 16577781943) (lf 16577781943))) (node (node (lf 51129505521677) (lf 12482723868) (lf 51129505521677) (lf 51129505521677)) (node (lf 1564735) (lf 9372080998813587701818) (lf 1564735) (lf 1564735)) (node (lf 69825364451407) (lf 720658409120333846) (lf 69825364451407) (lf 69825364451407)) (lf 3326223))) (node (node (node (lf 1351813) (lf 3244369) (lf 1351813) (lf 1351813)) (node (lf 3959775243) (lf 112162266251316) (lf 3959775243) (lf 3959775243)) (node (lf 13893198019) (lf 7305577262904345001996) (lf 13893198019) (lf 13893198019)) (node (lf 1908905) (lf 8191102054232423186464) (lf 1908905) (lf 1908905))) (node (node (lf 918828891648401540) (lf 3473791) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11216124826914795126800) (lf 138553498501216) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14430134419) (lf 7010456380421731205134) (lf 14430134419) (lf 14430134419)) (node (lf 9372026984762097385646) (lf 8191345251910836518950) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 963870386017198214) (lf 1144009971319816197) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 135802102669463) (lf 9297978767246163886132) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610379350227) (lf 6789149498030877360148) (lf 122610379350227) (lf 122610379350227)) (node (lf 2089211) (lf 8191327255104513048646) (lf 2089211) (lf 2089211))) (node (node (lf 123156108083344) (lf 1144008871808172060) (lf 123156108083344) (lf 123156108083344)) (node (lf 12819308721) (lf 1144034160575987796) (lf 12819308721) (lf 12819308721)) (node (lf 1144036915530088654) (lf 828744798835245078) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3178785))) (node (node (node (lf 335897) (lf 3293529) (lf 335897) (lf 335897)) (node (lf 90671650296583557193433100) (lf 131953610063926) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 121509793849485) (lf 7010483400919983849484) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056429) (lf 7305793446681575456800) (lf 2056429) (lf 2056429))) (node (node (lf 5435957263) (lf 12080021509) (lf 5435957263) (lf 5435957263)) (node (lf 8855234388183685070992) (lf 9297969755648862617644) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 52232775720983) (lf 78070694772750) (lf 52232775720983) (lf 52232775720983)) (node (lf 132506990739632) (lf 999895880608383024) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 14563877015) (lf 1008908580038639674) (lf 14563877015) (lf 14563877015)) (node (lf 1405154423310975000) (lf 9371954894725486215220) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 68725718605909) (lf 8117396136133673811988) (lf 68725718605909) (lf 68725718605909)) (lf 1148555360443678942)) (node (node (lf 12148056227) (lf 1144016568389681180) (lf 12148056227) (lf 12148056227)) (node (lf 945866985711370435) (lf 9372081019704308629600) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 6510223393) (lf 891795194960723990) (lf 6510223393) (lf 6510223393)) (lf 3375405))) (node (node (node (lf 1646745) (lf 3178857) (lf 1646745) (lf 1646745)) (node (lf 1062946280693907596) (lf 123158993305676) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 52232104534031) (lf 828739302619283468) (lf 52232104534031) (lf 52232104534031)) (node (lf 7315497005) (lf 792723699739787300) (lf 7315497005) (lf 7315497005))) (node (node (lf 1812127763) (lf 15033475168) (lf 1812127763) (lf 1812127763)) (node (lf 33538930286629) (lf 8855446056262632734764) (lf 33538930286629) (lf 33538930286629)) (node (lf 122609976631495) (lf 6789077440436839301140) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389566517) (lf 8191345261806441168952) (lf 8389566517) (lf 8389566517))) (node (node (lf 981886983751221386) (lf 131950321729620) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105015911276699) (lf 9298122883533751631926) (lf 105015911276699) (lf 105015911276699)) (node (lf 139103322218715) (lf 891794095449096212) (lf 139103322218715) (lf 139103322218715)) (lf 3383707)) (node (node (lf 127005875364007) (lf 1080981565829988380) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023044291) (lf 1130500274231050272) (lf 127008023044291) (lf 127008023044291)) (node (lf 15637979301) (lf 747682204565684250) (lf 15637979301) (lf 15637979301)) (lf 3473719)))) (node (node (node (node (lf 1335435) (lf 3162439) (lf 1335435) (lf 1335435)) (node (lf 15637749927) (lf 100067235512366) (lf 15637749927) (lf 15637749927)) (node (lf 15638012103) (lf 5903597691702104670220) (lf 15638012103) (lf 15638012103)) (node (lf 62129454243881) (lf 8117459189826991996954) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 42333143932939) (lf 3219847) (lf 42333143932939) (lf 42333143932939)) (node (lf 105015105904783) (lf 119861129461846) (lf 105015105904783) (lf 105015105904783)) (node (lf 62128917192783) (lf 6124985643284297842702) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523735087) (lf 891803990382575654) (lf 8523735087) (lf 8523735087))) (node (node (lf 810731505810817156) (lf 1144008872278605868) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 65424767508503) (lf 8486430111093989425198) (lf 65424767508503) (lf 65424767508503)) (node (lf 14564384969) (lf 7010483405318030360596) (lf 14564384969) (lf 14564384969)) (node (lf 16577667257) (lf 999917870841004092) (lf 16577667257) (lf 16577667257))) (node (node (lf 51131384569877) (lf 14362001436) (lf 51131384569877) (lf 51131384569877)) (node (lf 69823216672815) (lf 1135019264605585484) (lf 69823216672815) (lf 69823216672815)) (node (lf 123710025195727) (lf 738672806287671318) (lf 123710025195727) (lf 123710025195727)) (lf 3326229))) (node (node (node (lf 319495) (lf 3375445) (lf 319495) (lf 319495)) (node (lf 11611234443) (lf 119858847760436) (lf 11611234443) (lf 11611234443)) (node (lf 14698504331) (lf 675616913946230796) (lf 14698504331) (lf 14698504331)) (node (lf 893027) (lf 8117360113933724549152) (lf 893027) (lf 893027))) (node (node (lf 9961593105863934074886) (lf 139647037456389) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 11879702701) (lf 139653412798566) (lf 11879702701) (lf 11879702701)) (node (lf 48933972369429) (lf 8117288046444081840142) (lf 48933972369429) (lf 48933972369429)) (node (lf 7584161873) (lf 855780690384879664) (lf 7584161873) (lf 7584161873))) (node (node (lf 2214797335) (lf 837769595174993974) (lf 2214797335) (lf 2214797335)) (node (lf 135801968320663) (lf 8264979113515059462196) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610245066907) (lf 8117315071340380995604) (lf 122610245066907) (lf 122610245066907)) (node (lf 8389501021) (lf 999920069864292432) (lf 8389501021) (lf 8389501021))) (node (node (lf 11208532131) (lf 1008905279020367900) (lf 11208532131) (lf 11208532131)) (node (lf 12752191664) (lf 1135039055815114836) (lf 12752191664) (lf 12752191664)) (node (lf 6510338137) (lf 882787994900594710) (lf 6510338137) (lf 6510338137)) (lf 3326241))) (node (node (node (lf 1187975) (lf 3440987) (lf 1187975) (lf 1187975)) (node (lf 90673421238057828838834188) (lf 113262180548666) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130306960629901) (lf 8191075021639542636556) (lf 130306960629901) (lf 130306960629901)) (node (lf 1958091) (lf 8191246169420499304480) (lf 1958091) (lf 1958091))) (node (node (lf 3288604689) (lf 12214919222) (lf 3288604689) (lf 3288604689)) (node (lf 3959873587) (lf 8264979109117012951084) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151174) (lf 8117423154432903200782) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974947) (lf 8560289146082511536176) (lf 974947) (lf 974947))) (node (node (lf 12416458905) (lf 112159246417996) (lf 12416458905) (lf 12416458905)) (node (lf 1515703) (lf 9298239976024551850036) (lf 1515703) (lf 1515703)) (node (lf 68725718605853) (lf 81369229656084) (lf 68725718605853) (lf 68725718605853)) (lf 9408965512754617893054)) (node (node (lf 12148121765) (lf 1008918473160097820) (lf 12148121765) (lf 12148121765)) (node (lf 13758931139) (lf 1130524462145044492) (lf 13758931139) (lf 13758931139)) (node (lf 123709890961569) (lf 999881586957221910) (lf 123709890961569) (lf 123709890961569)) (lf 3408175))) (node (node (node (lf 1006739467) (lf 3359083) (lf 1006739467) (lf 1006739467)) (node (lf 26941189349391) (lf 139651667968076) (lf 26941189349391) (lf 26941189349391)) (node (lf 100949364644899552838074382) (lf 972854491232043020) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175177901) (lf 855774093315112996) (lf 16175177901) (lf 16175177901))) (node (node (lf 12013707411) (lf 16107044869) (lf 12013707411) (lf 12013707411)) (node (lf 33538661720085) (lf 9371981911925203976236) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609976533143) (lf 8117243013746342936596) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523800631) (lf 972881979022753852) (lf 8523800631) (lf 8523800631))) (node (node (lf 33537319477275) (lf 1080983766262743130) (lf 33537319477275) (lf 33537319477275)) (node (lf 1126002723126591642) (lf 9298167919530025418806) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 138553499295962) (lf 999880487445594132) (lf 138553499295962) (lf 138553499295962)) (lf 3260681)) (node (node (lf 8486322024707362447494) (lf 1080987063388209180) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 8486466154191170060422) (lf 91266109374502) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15570862244) (lf 7010555466210603302938) (lf 15570862244) (lf 15570862244)) (lf 3227961))))))
set_option maxRecDepth 524288 in
private def p26220 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8c08181fb069532766918c9d08de34826bdcd7f195211bc6bd506d808a011c1a5455d802a005c0b845558aaa15bc2ae8bb48aab27c42aa89fca0d70d9418950698bda1a6c38181e70c0d419e2748726a0cb1c1c8244fdb8e0e3f6a3ecc88d0fb13d4e2168f4c9bcf1a9c24a4d17846a3d4a628cde718a2060c68b50478c561c24823506385620a22830c6a70da5417e31586a30d9d417625885950a5d20c64468830a0b7416462a81831bd541660bd818f1895415e17986f2a0ab1ccc11a839906d9414e33086d2a0a31f8c4054f739ee61b9a827c5a30bd1413601a803720770b8481d504b86be0e841a150498d4a1d62823c6a30c2d4116385851b0e45410e35482c90d9d41061af870d0e4921be437889b105d40fe1748342a07b18c42fd503b86be0c3a81cc6970c091df644c877d00b91efe41e81ad10221efa807c4a7201e017281bc4a71072221c81ac7bd035d40ce0aa807a85270a4c0fd5021835e408428b48a5a0322294393484f909e1e8644e87a0a063149403d501790e22182452c15f202d224645288910dcd407e0d6901f0f491e6644f8798a05f0e1c56f4ad995b20e1c572502d8f7606c2814c551205140ae5d9856d174940a62ad85571735409e07981288ac315842a7c54f175215545dd454f8a9a153c5cf4561979a2e9c2b08bb49f5f1ffc3f547879f5e1e1a812c2dd05be2cda3fac89b0fe9224e44d88930dcd214e44c8852a0471edc3c7c89d0f1d4086429901f91321eea80ec8711015212e38084df1096181280dc89f0f0d40660b0901781de01ea80ac65d202718c436650119eaa1fca807c77d113220da806c16300f5218e39c873b02e505d637e8595096214bc431886b101a22e41b8864b0ea505ce0ba801d02e5402e16a82d300f54026118838b06e1401e35482aaa00b12cc1ea83fa847f0d2c1a1810302aa04ca11dc5470cd212ec25c823f047600a2801c2f105de10c27edc7370d663f6a407c80f10262192800c7370e1e1aac3ac4feb9fd61d62424c89b109120ce43588329fff204c4074ffd8fee21c644688709f971ccc1cd8fca9ff73db44504fcf8bda3f3a7fcc3e70c093fde33d87469feb1cec17483a107013f5e211807a9e971cec7a4837f1e960bbc1788fd69fe71cec3a447ad913a1eb27f8c7bd0eff1dfc02e4f498e76199c12382491e913fbe3dd87ff91321ffa7f6c8571007219c4014feb8dda0de27f4c6a90da5221644286529fbf19fc21c8fde9fcf1aa41534f6b8aee1d22451c73b0de20bbc1788f6b0a911dbe3b788a29fcb1cec12183a306f93f8e121866890b722c442d4fe18d4e1b32286c1030271141e28686eb0a0d3f7e3538668886f10ec21b80288c1317b43044fdd8e221d5a7edc3b10eb10ece1d9875890ff087c10c85fc8eef1ddc43f86529103194c1448881114a1f7a7ecc7431057194c45088b110fd1f6e415886b0fb51dce3b9886290bb229442e4fd7887e3dae21e8028886310d42188028900f3dac42e47e5804a05c23a5cfd3116915ee2bd874a88a319c424d8429014211423b8c5ed100e202c3b787710fbe21b4442828b0c1211d432947758eea1f927eac7e11fa7226c4374fd1846a0a227a7cf4f0ca53f3e1f38608909721c4446884a9f7f1d4c7df82889f9b194c430888d11093f2e16f836c84ff09fc23e4fc9846a0b7c1ba4fc782ae04c27e2c4ad09bd3b7e36286bf1dbd3f0e42d88b111411f8e44687e29f831cbc11a839d05161d4c7dfc7e3111a22da7dec1f90d5e07f27ddc04703f21abc7c24fb98e1a0d7c3944fb795aa2b643b08ad68eff221c3bf4fb5879a0ff27d9c04704360a4c0fc4fb18f323ebe44f87b89f5b12cc2a14fab81b206aa7d4c10101fe1bca028c05300a202040514fa785c60de27d2c1310e3204ca7d1c2e10689046e01a82e105da046a7d0c6ed0de21412276c4e509da1bca7cfc03502b601ea27ec60f083e13f27cec6110cd13e6e0df830d03c1396602483d3085e0fea72bce570812101c72c4e579cb6103c72b448189020f4c1fd424b838a092a7ccc73b047a19a27cbc163084a3e4a7cac42f0cd113f602384fc9f27011c10e807a9f2303f408d4f8f81fa056c08d44fd83fa009c1ff44f789fa13dc3794f8d8092107c03d4e678d821b147334f8b81fa0c2408d4f89815e02c43458272815f00cc05747c3913e1f0a7c2c2191f093e1e1dc83bd1d7d3e1602381bf03f93e0e1498f81808e086c0ff481f913a207a402c7370e0e3dfa36ec72d0db614c41b7885b0dba1ddc45087428db71cb4402880d0eee1dcc45088630a5e14c436d86430e853dfe35983ab0eb13df639a86810e8d3dee1b3836900f53de637a872f0dfa12b47bbcf750e8622843bb8805111e0db432786e69eeb18fc32286e706da3dce449889b10113dc607d81209eb71ce42cf8f5a9edf01bc2934f5189661ce47a88549087a0ff27b6c8b110093dae3b788b29e8f3d1c2a443f387e600a27b4cef918f6111c77e4f678e7608f41be425f8cee097a7b2c2e306213d8e38c86f29ec31ce421985468e971a1c3a54f5f86ca0c327aec4210e453d6e21c85409eb31ce425985a9087215227abc8b31eab2294403425f8142097a7a9c2dd06d93d4621c84b30a913d3e45288809e9b1cc425785570a5922be45888ae9e97151c378837e9e93151c7a3c4b9097600a23afc7130ebd) (q (ReplayFast.packedGroup 6 0xe1c522510d85b62d02885c66704ed2ebe25884af175d442636d836ea20f055c09b5105a20a2d7c1c28b94a20b0e4c1c68b40a20710bc2d85101843a07fa87fc6550cb6227a87ec66106f143ee87d8393071e2c0287dcb5f072a2b5287cc1e71d393ebe1a882bb9f5e0aea87bc2e3061943d60a98130897f12fc44950f383be43c63428600a1df0b741b950ed8d6a19a2875c23d06f143a617186f2a1cf024406650e5811602ba871c15f00f5419e2199066a1c315d42f350d58e12435286fc8ab0f66069286ec3d107c5436e38786ab0ead43661d190aca1af1be44494813902620da86ac6270c2a186432a86af219f21fc86781f8a1a7044c1c984d10e86211445550d18e12189c39187250a220d9c26f83e50c2a186432a8fbd219f06fc2fe50cd879a0fea865c6ab0e1e10742128614a193148c3168722a18f087c0fc50c5838e07e2861c3930e8543067c484909ebb18d47ae50bf8d060f842fd50bd8ee61b9a85dc08f01893f662148fd8a173040c85bc155026142d601283fca16706d47bd424185560ab412081fca1631fb43bd50af82b6047a856c24306f142ae04780cca1531dec3f682b8a14f077c18550a59f861d0a851c6750e8542863b58790a13f1e843b6509d811e031a84dc5df0e554266217848ca12f1c1c3ab5095858e0b1403d50938a221caa848c3ab21171acc3ae50758e223dfa1b8c235071a1d0c7fd8370a0df1ac47ee46878d0e1d12215c4b10ab610ac29650678aea150282ec6b10b4e1d5a7ecc72d046a0e347ec5059895e412e216852ca0730b3c166807a8997132c420885ea04f141c28284b7026140262ce84b30a813fe607781b69fd708d41ba4fc98e0e3f063588756905f20bc42484de9f7f03a4065448f8cbe123a7cdc3cd07fd1dc6350877084771ce411d4f8b8e5e3efa7bbc72d1eed3e26021908a9eeb0bb4837484b8bda212a11fd06d047d05d639981749e8f1ce47a34f6b806e3e6a7a8c0331f1119063208f749a2f1c047fc48b18e723daa44fc7371fd5227634f8fc0913701247a848998dd6419a1d9c7370765225e0c99074912b064482c488f8e66345a446c03d204d222e2f690388527011c149488785d2412a442c72f20b9220e399900890f30e647e441238066048a435c15b1f150dc63998370822b00b408a46058bda18120e8c02f03a1074e01781d2839f00bc0e743db80620f6a1eec03107b9029e01580a6814700ac05140a580560292054c02b015104a601e8128825700f40954127807a049a08cc02d023102ee01d80ba817b00ec05e40bf807602fa0f5c03f03d507b601f81ec83d300fc0f441ef807e07ba08bc02d022d0fae02083ea87db01041f643e980820fa21f7c04107dd181e2f686068f0322c43c0400b910e002a3e8c8870fa11f1644387c48f17221c3c54839910e21e23cac8870f29209644388389047221c4124819913220623e7c8990f9d1e9644c87a49027226441147f990261fe23eec8130fb91ed640987b4909b21ac426484590d621123d9c86b0f6521f6446888490d3223444547f191361fc2420c89b108120464088868903b204440e487b902221f242cc81110b120f6408883c90532044414486790ce21ea3f6c8670fd91f4e43387d28f8f219c3e3476b913e1daa40bc89f102d1da644e87688f9722743e546e7912e1b9a3c1c8950dcd1e0644786e68ca7220c329405d8f0601723bdc78100b91de63bd805c8edb1de402e400b8eda002a3b5c76b00150db6399836c86eb1ccc1ba436f8e660dba1b9c73306e51d0e39687428ea71cbc3a945318e6214c229ac7310a6914b6398852c8a5f1cc429745338e6214ca841c0492105420602190809f8f01147e350658e6e4192824c7372091418633e9060a00b01248024ff78e6a3fda7eec7371fb93e960228fa49f7708647dd4fbd808e3ef27dac0491f691436022850c8af71cd42bd4fad8e723eb27d3c73b1f4d120602484809f1f00d47c744fd843e13f27c8c0351f213dfe39b8f7e83f3011c0fc41fb808e07ea0fec04703f90806023820087ff01241ff44038092100a1fec04907f90fee02483fa88030124200475b8e6e1d6a3acc7370eb11d7639b875c8eaf1cdc3ab475f8e6e1d7a0ffc04703fd151639c85448a871ce42a143818e760e022a4c7390a91150639c85408a8f1ce42a347498e6a1d2205ac033016902c601980b0824300d4090411d806a0472064c0430191033602180cc9ee300d47b84133808a04ca09ac045026904e60228138826f011409b40cb8086032a062c0430189031e02180c6816700cc05940b7806602da08fc035023d04c60228130a11f00d409141e1806e07821f1c03907c50de639d837886f71cec1bd437d8e760df21bfc73b06fd1d1e39a87468e8b1cd43a24b918e5a2e425e8c72d17a140f633c903ca11b0e940b947698ed2002a845c0c5012242260498668a10f16840b950858a7605ca78ac4b5096e00a2727cf151c9a17447274f158bae175478a508387a60ff2840c093018d41fe021804705512e463988733172141f65468599154941ee3188722a0f32adc2c58aae97a31cc43978bd0a06340c402485069ebb3d742fd50778e161c9a818c70b0a0e14241ea83fc973f17ac4f1c523206115562aa89e3173e15645d3507582f6063c626507382ae055439350718d4e10bc249506fa0da) (ReplayFast.packedGroup 6 0x2ba4eec03301d601ea4ecc817104115862d7906e8ab7156c2b045678cf23f822b0c5612056158c2b38b988ab740a42b045558aaa120c2ad85710ada27722adc48313d615cc5cc44838abe155c2ad89d88537120c245866885230a4414d86688c8b03d417e811484c30944053425784ae19141305277883e183c84152758bb606da939c15709de04ca938c77b10060d42937c13f01ee407c093410789f2041c0994485890a4202936c1031f8d49ae0ae811c9edf01cc7b75195840a4652934c22b044617f2933c489213948a606f92289f63064c0d68fb1022d499620d84892199498e04180ba912b2254615817f186149864d58997073a264292fc27304f203b4058525d85f2051c08a525b827a03cc093525985fe461292bc0e524ab021c0625253806e00cc13c525182a203ec08e51ab8f3246aa927c01500be02c2926c0870191492e3d38128a4930564847524781fa0482922c0d10efd1e1e3c381aca4871e840935241803a02c291fc13f025148f61b986510a6548ee0ad908ea47307f415352298efa48a291bc8890d8d48d62cc8a8686df21947ff836ea467204c25252318caa196c155522f90462152916c6850bf5140e21c849289f713ec28186f2a4571ee43cc8114a4531eec0d75227843a07f2912c60f0c261c8a911c1bf03c1488607680aea43f0a1c7464c6398c60c8c61f521d85de091c1bc521b82b2047a863c61b218e185290cc601044a17ea58cc4a3093e2c6290bc68b04f139be73f8e6f0646367a90ac7072401484e07390baa42310cc2ba854491471bc4451520f8cce091c1248f46a41b1b54905c3bd0e5548260988506a24b1c341a2442b8856156c89246d7a0161b5636b86550da9345e2f68d16a40f054c0994f498de214dc29f8f490701481635f847aa4070b6c3828780a4030e943ac51ff8b4244da8fec3a50eb547ee1d291369147152421f88a2a3f312cc282502d8efa40b28abc70d22ad47de3428276a3eb02241be51578e76455a3f4c59d20cd028e06d82b50146406c3f451f38e2a18528f8c2e906f147be31286a30d9947b63bb87d68f0721f43c151eb8b4e3f228f4c5a10ead479e3138728a3cb19e431885fd06121caa8f1c34d0a221c9a8f0c3e71095477e118836c935b08c44d651dd837e07e28edc6ed06153d961718f650616056c08e51d983be1a1413951d78d06118288dc68522351fe683481e710ea1fe419350c58c5e431430d4339a3aa055c0998fc709d20ce48e951d5820a041c8e9c71b0de504b6011801d025a3c528e8cfa90c05473e08381050de5473604380e5015e02c48cc80c5236b10bc35a91b48f2f20a43cb51a982ae46a208cc0f3023111a632a865f08c9118e234865908c5472e22f84570cd11efe07087bf09494726177824706fd180e0ac811c87df180c0f583ef10521f527cac3e30d063e528e3c02b01ba1db28e2c60b09160ff2306c60d09e20ffa8e1c65b0cce119a8e0c15f01ce3f5a8dfc0f502f6045a8dec309023d125641487aa891f123c24a51bb808200f46ec4009824e00240f451b9883e10028dbc6550cbe119a8dac68b228d465e1709196a3671c4c3ad51b18e2e1abc0fb861686931964333827286830d243768340a35f21c43c151ad82121bca3c6c0f3022d02a602a805b080a0f8c22081d10f1a02a28d5c1150006028a8d4c4f30265469e07e811c86570cdc19586f28f1b1f1c3c651a581ea060c08b51a3811202c28d0c09502e1467e0e981ed0f961f028cec7c70f39466e3138f9a8f2301fc05e80a520361e423d7c0f702d204a43d287aea333021c07280c6886f10dc8ba51978e1a0d0a8cac1bb03a53f5e01c8fd6a32712cc2845191896212b45da4f739ee6223a8c7c0f7024d463604180bca317130c08b5189865e04da8c3c4b1095a2eda78acf150a11434e37b90d29f37106c7cd51858376073a7b1c73b05d23d8a8c1c15d211d46060b0852700e606da8bfc2f106fd3fd61218ff4a2fb1d8c503517b8a26044c25684cca2f303ac05b517782a604da065c0e7019545d63568668a2e702240b85171811e05c28b7c0e5016d45b634f8752a2d71fc4181516982260c0a893c6f5224d459e1ca90a38dea428a8acc2e9075e45648ad516586f60df437686610eb1458e1218380a2c3044c26844bd821612f40108170a2971c348a5515f820604ca7bacf7503f6007c0b8515d86ba453a8adc713075e1d628acc6610701455e17486f2a2ab1a243a34f8b8d3e3e2a8a9c65106e91b863708752a2a30e1c447514f85c20c3287fc3a521fe1d1a1d9c7130d660eca8a6c64506e5452e1ae8726a29308e41555147847219a2573c67315cd45161af8726a28712bc297514183be0c4289fc76f0e8544f61f2850aa21310b4350847e90770e340b391088fdb1fb441d513b8a3644aa87ec75b0eba1bb487e51398c9a14b288cc6f70cea446289bc7070eb544d61d291210eb944ce37b86f5169544c634f8b2ea25f1c2489151138746444a896c3a3057e0f0a895c70b2245430e37b90c2a2531c1c89151278ce61d0a886c2df2219449633990a4a2470d9439351218cc23e9a5e4c7030e0a2f2288fcac30ec62ad288ec1510261446e0ef85fc95cf19d45734ffd8e06079c8348ffd064944661c88742a22f17b43818892a22b09241be511384863e9a888c78111413fc67f881aaa21f))) (q (q (ReplayFast.packedGroup 6 0x4bb61ac931a8c8b051c322426181b60982837c0d720dd49e620d9278814f035c05352e3887a4bc292cc20524b1470611591c0a1931c2486450e18b3e438227ac15709e90cc60a88330a58f087c9635185840a46128dec15b2379465e1ae91969a2f1a6468b460d884a183294cc67923dd459e2b89166a31305548c44ae78cda2b9a446c13d1119222e37d888a8527086c14948878e1a221a43cc73310f1048e0ac812290d700d44354dbf81ca36fa5ccc0871731477610c91dca51705648d3524d81ca4932866c41b2199405632b90149f7706fc7dd4fb588363ed293fc23107360db2917c70f218d47161d791f08c6718cc85f489f847a0e9444f51c3900e1d4a8cac6312081462e38b861aa01b089c80650898442078227ac4f50269420e44887f306493e560ad92869b974b8c1f14dbf810e466435a80c49b2b1ad485d4beb89aa16f45f5922f0a292fae26a846d07d127f638a86188efb00f40a1877c93d709141519088914b011c01481f502611e4632c84928f0f03d40a481872315182e08e908f003a4a2c0ec80ae8b7703b479b445381d242ea054c0a91b7e103c6e143cf82c206da14fc29f0cd102a60548dc10812370a176c6550cc209ca13dc00503a107261e783e2837327c44fd89eb0ac627f204bc70b0a1d025604b80950cd102a695883cd080a370c20a8dc5082e372c3068beb0152147467c40a98152370c20a8dc5082e372c02481b91b2a18dc13d41b9880a370c20a8dc5079a02a493f8dc708ba115420b8dcb0c1a4c8c6cf803917d6064c2e685bb09ce13ac37981b905fa1c846db41b99b86105c6e5805900b610145f581c907fa114c8ca81d31b4a06e443f81fb03fa1ad41768f950925114e02c805508a507260248beb0c1e182c6d2808d0cd246540e487c500521e6c07881148b77105c6e584151b8a4c8c6cf805900aa1c847cd8db70c1e0bf46d2919508a71f0c94c40a988820f342028dc3082a371420b8dcb0c1a4c8c01c8c3f0152114c22c85bb233633e420a8dc5080a105c6e5860d0092016402a8beb09ce13ac3798dc9114a365499085c30f2232ac7ca91ad1b121e1c96148a599f2367c2ef87210c6218dc4528db7062636bc17e85c10d8a2d4a7cac049238a19a40e48091005116ee20a8dc517d614760ae9286815311041e684051b8610546e284171b9618349918d9f009200e45f591b723864c047ca92ed086a10cc841927709ce18a46d286f3037602a40ae8fa9023e0b9401440a99b8e10546e284eb1b9216ec3a48c3f082e372c9918d9f079a00e402a8cf9033a02a41288daf0f2232ac0748f8d0a3a27c44fd53239b86105c2fb8dcaa64305f40c78d8919f249ac6e284151b854c7e353842f0cfa19a2808c2df064e40441b6531d8e224122874c73b21d141c633e842f20e20a4614880e91f114c6e170830aa633430c16d9110a62f1bac39345058a0e1c2c44c8504a62b2a9c547859315614c4e39b86b30cd13e567ca83e2855b1e3c3d080bd0006049a152c2ad0cc20a928d8c62723614c462d285a715054bee97d930fa61e2a525cdc70d17353e568e18f94a61f4bec982930d8ae22ada985c2e31ebd4c26315872aa5e74bcc230530785d20e848755305a5f6268a981c38b13a14c063418466a5ff0ba41d08b9aa15b0ba485652fba5f6158c2b289a8a5fb039c84e52fb953615ac4ce52f9896616ac2a050078592401a97bc3591f454bd60ac811d234e04042a352f18042009425c816f0a8d3cf60758f37811202ba4f8d2f10a9a154c2a889f0976727ec5d98571179927fe3b089fe97370d7c1a249df973627b42b689de973715cc2b88b9a99df33bc79e846f1e6d4bce34580af08c54bc69788a010aae27b2978c55f0ab22eea977c40f079611b494a478d827a1e3272cc48f1f364ac472c86ad09254bb686683cd1f294bae03c80750a4d0fbe06380c508d609f41f7524386a6490c3fd52e98ef64b9e4338622a4470fec91183fea35b042c8d652e581a231a2971c6830bf94b861338668a55b11b4956459b8b7614ac2cd52df8062103c3bf52dd883a01ea96dc71f1f514b662449198a5af20a402e52d58f7a06b2969c81907b54b4617e8356a59f0bf40e9427b884a4b32138c2710cb609ea24ac49507d94b360b089dca5970b9c18652c98a7615fa963c60f03f948ae91581aca58b13141ee52c383060292960c41f07fd4afe91681e0a57b03ac95dc45b01614ae607580b0a56f207c1f684d3026d4ad607580aea5670b8437952b1879a106c1f152af8842149a052c08101494ab620483e8a03f04fc80f8128a557200c3d452a98b6216cc35892a78e261d623c8c4710f214a9603f80d101794a8e31892a18cf21b3a94fd1cf02653fbe0d58fef06a94a761048354a53710741fd52998f7206c294bc08701ca02c294ac4dd07d10cc607d813286530cc419486f2a52708947c6490f9222243c03d52918d621d72947c75115854a360448f50a4d703f4935528b801e005c03d5289801a005403d52879f520472942c40908da12928d5d01b23554a0e448886d0c114a067d4811ea4ff116c1f1527d8e161c241ff527b823e0c1c3795279879a3e6c1fd92238d5a185a8dfc145237d0236045808d0cd13fb67f68356a0df11c405e502b8432488a059c07100f202cc01083e2814f01fc22380a69fc3055c8af4b9981ca) (ReplayFast.packedGroup 6 0x50fe7c6807b0086123a98cc6f726310fbe10583eea85b0d84a16543d9efa2a92a1dcf7d145d4ff616f93fd20a950e62bb87450b42195432c91e90dd61502a1bcf7d155d3f762d28fdca86b15b49c854338cbe1502a18c6550e8d3d36257855722721d0c31f86431126217c7a649ad846a26b28a3c70f228d50be1cc939086e7217c43288931ffe193c1b9542d844a0c4a582c383160950ae23c8a82a85347749a7542784420f1aa12c4af095a2f129d8c39914591a0634093b08f5f020c3d750f3a1e6285a82ac2df20a9454e11a836c8a6b3d5442e853495d319bc57444a1894211ea29ad1530a69508e21c859f0a91508639982310ce221f2344c7350d11201ea0e8597100d2b56a108ad5070a26caa10c38307122702406cfff117620343b984b10b2a1d4c3248534a83f4e94459453382ce14caa0ec69d0b2e1d4aa0dc69d0b321d4aa0cc239055109ae1c28b0c84c7098c1358668a82f19e47f454158cfe3fa2a09c5ed235e41a2a08c87120d1503e1e082c90769072e37881ca87bf1a0c21883df005147de11e91f682a3054409a43df87be1182a06c38f279308bc1598dfea7734f249dc540b846a3fea344c6b50d1147ce35791f2a813059c55454079fd20ed2181c113070a0c0a838c6a720e13fee1b68ffb0e8518963518624a80b01bc16b431185c60c4407e8f64a807057c0db516ba2d6229aa00c2bf23b14ffe1c4927ea7fb079c40487f506494fee45a8752a7f3008c0b75139914e2284449885b22714fde43c901d20d14fd62b8838d2721189633c8624a7e73e1415351d9847247629b2c42926c94fc610f81fea7df0b2483053ed82b206da9ddc71907524eea9f5c08925713dae1d08f6a9fd30b247f44f6389663d8a9f4c82509494f9e42f852ca7cb0b841ac8342a7c71a84214877691070e2c44190a2a72710b49c953e18e264f7e3ac875b0d6216c29eec2d107854f6e16482a4a7b3198413b53d78226229c42084cc9ed70ba47b5835922263e9c38b921d0cb60c3499f925106814f5633f82768c131a5c30453d38b2a2a829abc39326ad4f461d6921d03f53dae98382e906b24bdc1a192511ed54f3e16e823506e54f3607380c6a7971c4c1d49048a793197c5d453c78e221bca441cffb110520ae2f6869910552ea625985ab0a91277e4ef8ba90ade280297cd2f90cbe4ee2440c3f90e2a1ab486346878bda1a6c0f388808af315e434353c583ce18229e1c85d22714e963998f55274905d60b3855902e94f0610c81faa46b48d45504807900e412a9dfc41f0a0d12d62848507096a0ff2838d07120c13f8e39b86b31fc54ef638893bb8b561d6a9dcc5ab1fb94e969d288908c4b189436853b78cfa4da29dac42f08c9427e84f8128a767066c62353af83c60b641a3454d8a9a4eba8a3c6ab0c291a263449146a76300e401b8600a75f162482c53ad87ce4a0a915c17b24554eae2f68699085a21f29d4c08d01694e4616f86f527214e9e37a872d26e712b49b953a58c9e1b941b653a3887215129c8c4ad27214e8628d91938e16464a092c12503c60d2a9cfc5931ea51ca6386835d0e514e762ab9142a737060c62e53998d6a124a9cbc41709494e5638486149fb319cc3508fd8a7271a8443e53918e0a3dda9c7c0470092186a9c6c1e90fa21e9a9c5c07903f54e262ab8aaca70f06fc1a35385837e07ea811d02303594b4e34185faa45703d40a2922a906f4b4c41b53738bda4dca9c1cfa902414e0621c859f0a89415e012802720ad4dfe42286e69ed73dac189537d89661bca9bdc59d23f14de635a84390cd148f642d8f6d24794dde00e811c8c9b1ad424645338a661934449537582ce2ac29b9c70111253f561448fd50c0d4dc6355870f0c2d4dbe21083e284f319643338278853f10bc14f8492a6db1684908536b804200940b7511ba1e6446c21183e2a6d310bc2334179804a05e26ffc0a10cee0972635cd471bfe060c63553679ac632040c78e50a6cb19dc43e536383360674728536182b6469a9afc23d05c60dfa9aec42d0a694d6e121837ca41f483c451837ea6b32af452c81e7145d115622a845d0cd1420e2f6870303ce420a9abc1131ac54d5604680b0a69b03b405b534b8caa197c2304e3f9c7e4d2c0c9934ca6a7189c856c7090c2d0eb61d690aca67b486499e83e28fcb00843f2483d80ba20f425253518c4e43549a7c5fd0bfe106c1e6868307c54d369a581871bd14d2e68381811a3138fe71f8d4b02f6380a974c41725d14d260ae811e87ef01241fb8028a68f08740fd5345854e0a9435a909ca183198433390c0a68746b40b84fa19f423f1c287534185de4c841c0533da43201e4211933ca67f21fc0fd533d83c217f299dc0251b954ce690788a307014866300921903c14cde5ee8bf1266b022405a533385a219fc3695331846a0b7c0f387f7864a0a243f187f6a65f0ac436a532d88661512995c4b9087a1502994c6a70b3e124a993c67f047a09ca8e2d15b0cc24712992c7070eb147c611e91f0a647107c1fd47e989661fa2990c01f004605c28f6c2b3045e47b412e51f5816a022c8fa47dd8fba22b2978c2dd0706477a7bacf7503fd4a0e2f69282a4870504921527b82b649ea7d8c1451f61431637690c4a03f03dc80f412d80d204b23fcc7030ff120ee2af883a9ed708647b5527f85be49fa917c6ab245d)) (q (ReplayFast.packedGroup 6 0x436c20051e980ea01e499d811ca30b09948724f2f85fa359a796c70328253cae1d493fc9767160ca2d857e93e327c4797846f1e5927c623c84711e5506e60dc89f11765125624a888c80ab015402992e6a2d70f2c1f45169a71a049a8a0c4090efd431e07490c6814b05f4052513384563f5a7cfc22b1f3d447e3b08b7ea1e7054c0db483d829220f2814c15322bd1f4607581b68a9f40a42a740afa6ee02ba0f4c141063a07a41aa87d110012e9e00e86028ad315a42b58ba6a1df039c0db50c7852e42ea15cc0e30d8a0ae281ac0e103590d4e01f820b0ef1073e1a990c7039d402607d860286a31fec1a84fa184aa46120f4c209063a07a27b1c043008e0aba5c0c76717013d669ba89aa9e770b7c79cc2311ff539a65828b63168a0e344e14b05960a0e4c1c28b96960b282c1c389d695b32b645cb8b0516c533c6381869b07324cc25e1cbc313e6282c2b18a0297872f0c5de857117ad2f0e2b58565178531de5c18b39070e2da2633cc67172e0e544eb4c6787160e245054be381da2ed694480ae95b32b641c8838b168922c610f81fa91471c04303484d874e0f123d9c719075e4ff23c8c7910bae175479d47919cd2174473141b9a90627c40dc8565176907d601381f507f9192e32a87908c7745ac3a146398e0e47a2268c6390c7601ea227cf3f19e211bc79c41a58e2212cc0d243f78872192a1f9c06500c2149a1e4c6a70092010c2178490865b1aac387938e8623107424642578c564e52119c4b110da21cc42e884d2096172426f41bd82c6149a088c0372525043e6338c8518ee0cb410e81f88017113c535800b02222b0c56088b1021d04465618585037a1c2c7ac816b120205b4259873922ae044437941bd837a2ad42c88a8a837b2b042bb90090cb21d120d2c0450092143a088cfa100920442005c00b089e29ac88f8ac30b0a06943858901120a12cc0de88a321dd06f60b5890102da295c3f48a7b134e12cc9be90e905b20ddc1778fa1148a491c1f283f722662a641c9948d1576044c6ad88a9114e21c43f88609063245a20d2c00b1ec629aa088c2ef07e63e82005c44f1586002c087caa30b1e2ad2005c44f14d62b0ca4f8aa317c6002c2c2816b120224140b6932b0052075c188400b9586527c5f189a702d616e42ba800b072a3d940ef8a1680172b0c53d86731532269c2b884ad0dea241448081650e86229c45588410f66134408689a71532059437a84ad0ae229ec3398743114e210445587b309a2043c08888a90fb205b40b5890311fe1bf48798a1701420694050872d1eca4cdc0e681d71126097c12b8029037a08cc06f83c9001640d2879c2e32281134626881a707b202848794be39532269c2b884ad0dea1bf40b5872d0242291408994a30aea14f453d8673291a229c42084cd09ae455c52b850d17c5528e4d38a4507262a64089816b024215c46b154a195461664545549f8b0a2414480920e97c72f8c98c4fa18dda3e82850d0a10179433e9a986850c4e433aa14c6272851113e53583a514d6161487e4443889e110c43e549d863a07b288ec0fb22394b7602492dca9370b8c1bd54999e02321c0cd8d6ca02f405c7e7549782aa457a785cf0b1ac6131478e50518d3641428a6d14d2185525633a83950e85524e1cd9390a7fb16943ad5115831e31ea406c0c521764452325c6b1092d14d62ca84b1101a14d41ba88b30c961d4a9aec4b126b94e6621793989f9f1c047e750ef8e721bca86bc6fb0ea53dde38193fc8dcb3d5ca0d46e3895e435a36fc38502ce43ba36cc6e30db21b7c3728f76a9230e2c93f548fa00207ea144c69520d2079c360828887a7186c30b83d3264541461cc905503ce4144144424785de091c1c050dfa1be44627e7c6991f9d0c1637c8113060945fe090924722fd52362b986732185429e9af82e322824d84853537d8e724df2902c69907ce17b43298f4f1fa620b49028d16a8531c3c35591472852185aa45c3a9236552261d492f6a90f35842648f08a90b4f2c56054838ad606e2a40c38d071626da910c4330cfa4ccc369846501164882a3fc4330aea1182a3ec09b08d151ee3338460a8f31f8c7e8547787524002a3ac39d145d51ce353848ca06f05340709036a8e303f40b7532988724ca2a37c34928db1a2c230546b94da444c51754699d8633641418ea2a8cf15242ed8546a8cb03b48d15463898a356a092c12509c551864508742a72708d49c950a59ea6155c85246dd8abe0e3436e545f8dfe1d4a370c72f0d3a10a443e880b116e1b841b650c78f8a20027ecc5731fb10fd61fa90c6a8bb10e42a4545b88661522365c6cb0cd1470e7a585db241d22162ca91c31109516651782b31431515e383835f07521c9c2ec9136a8ab0b44a29c6310da9404e3529012a8a310741ff544f811e05ba9eac2d127a94f861d493e0a02719e4809544d8abe412a3e7c35f0e1a1c9a3d2c2db0df22242146c21b038a0a340fc40098f4a1f3c004544b80fe02eaa24c6f3235a14f40bb5447826e04c4a22c70b239d19ee33d87449f2305647c8544385e20e0299ec01f267951062178460a66b02d499a824906fd2fae2058beaa1db090c876504b8962164c825442b8b2610aa9b1c18f26c54d061239340a6f31ce49bc412d80c204b2a0dc6fd2835182637d8608a74316749d053b58cfa4ed28e0c0432381) (ReplayFast.packedGroup 6 0x1a635791b126a640ac9a840678cf218c42fe4039801a0114819403583061912019c31b24b500469a683c2801f41a480e9054801b1d7c1b7800d002200e424593250caa4862006c8d305361a04007800d127a24d2006c00f11a60034340803312d21d9c4b04033801e236401a82db06de0e941cb88d30d0200cc01c84630a96242446c866d00261d9c4ab40138dee004a007c03506de0e941cb88d303ea23140078069001a019c2f9896280cf1a0448481e70e061a5446c82db03ea1cb437b803712a2254c4aa84ad275900de1c39151122a202c3609410806b0dbc1d283a9072e234c0fa88d90d020a6c4a78925127e0b748a8876710122524462800f128a252c9d3894680270e1ca05400d801a07d4473400d80ce01b430981f506de1a0414d8033002600dc035800d126a24c424d848b05ae244c3b3892d001e23141fd892b125e0f9c6458e8704a23b42006c48b119600d40338613053601ac24582d700da07d41b7800d0192004c01c822f21b60ff4463810f0602232476b84791da10c060198037184e330c1288ccc821f19dc21488d90c261a0424d8445130a260c39686f7072220ac3a14035891600d41b788d90c261a0424d8499130a245c4c086f7072216942d0897b085625fa01ac58500ce184c14d806b09160b5c35088d9006e00e423e810f119608bc4648c051cee300c9b288a91d9a095401b8e7711b200d46a483010d02113422587431211232630982b31201043e14d80350066004401b8c3918c231bc17e82850506043a23ec0670c260a6c035848b05ae1a8421481f5001a032446c8681006a00cc01b803919c6309c6618ca51192333423e844d04a20bfc180882d227e246a464c0330072338c2258c268da3199c232436f8da2184c4c481f512ea0dbc45488690d022634336829b12721a5401b80390be625b424d848b123e17fc159861d0d8d0dbe36888d90c2626244bc836f12ba232448f823d0d0a494a464c6810da22634464911886df1b44340898d0cda1bdc1c388c90e8507d61b781f4927b1d9c49648f78d622462469c61312010dbe309890106de47ac3b388f680d30a6c469400f8e0e41740368013118a0ff4034800f1e56169428d9208918b0a6c008801300da51dc462922e92671c4c1d7903e91931a04368898d0ae223220fac6d103e9246638983a90eb1245611a90509103220477382ff1ab123360f38fce918f27c46718ce508da3382462d0db0b4a0fea44ec42d1f9a1532368c6810da22422224c4491d99220617b8f2e8da31d84368861312ed095e35182568da3184c440894d209a24f436888a11eda0a6c4988881129a22744ac829b002200dc01c806b110e07ec31385fe913b0e748a846d19102253437a904d127a1b442b6867322321d0c48b8387260e2562440c29b0c2624c434f839f11021bfc01a8037113a22844578f6d0ea6002c8a8906b1279227630988c522ce2272440c039110240f44bf48818ebe220416d88d891031d7c01c8881207a24f2440c557095e1bd444091190c262276245891691030c5437f872f114e44e488b85970b2a184c14d801112e225ec44089828ebf00d401b906a81470b241d380a28da317cc4b2429b8c260a6c4804613807240f214dc36f0ec20a6a308c3650e4917ce01b80390d061802245c037007243c21fcc39b07163cea1b7c68112110a8671782ff1c890a6e40281f484eb0dbc29741f79a4e4e6c6f741f580da01ac0348067121d07c66188d1d02fa342a0e2c6751e7103361fe850e81470d7c1e24093808e010c333865f055d0136478859911d100060498683012619e46ef80011bca4b9c0664001814601346228001012600ec658803f1b5a087c2f985f51baa368c223891504a236d407482d6819b028c0268c451232259c05088c681471a14049404d81261a1401d8b991961000601f8dad019a07c40fb803b19620a8414a8db504fa00040268dc927a207140fa8c450146066c0c48d011b1e03f4a2741f5807e36b401d8cb1052a36d40e29297007e36b401d8cb1052a36d4049868b0cfa377c3628918838b024c01d8cb1049a094c622868322dd033601d8cb1007e36b414a80930cb603347c281c504e203940438f50838b00fc6d680cd1f0a368c01d8cb1052a36d4466825117323112066c0930cf246ec01f8dad0c1e379401d8cb1052a36d43608902812700ec658803f1b5a46ec5f6848b01d2024c14e82a3018219a493b8de50da24b9c4814093807632c424580e5188a03a46da8071007e36b48dd809303f207fc8ee81c50c22183c6d182751bca1b4412892e71231024e01d8cb1091601c4039803f1b5a46ec5f68093007632c424580e9007e36b40668071237619840e281fb0c1e379436892e712660e841d490e712b6262c1fc889d0dfa25f2066c48b00e200fc6d691bb019a07143af861303f5033601d8cb1091601c4039803f1b5a46ec5f68093853607d40fd8f9d012603323afc03b1962122c0748db51ba603946228071007e36b48dd86610cce07143af81fb0c1e379436892e71266262c1ce92f712b63e6448c902b04a2368a245c03b196200fc6d691bb17da27ac998848b1f114cc60648021003e02440498f9d27160ff24f5c03b196200fc6d691bb17da0a744f5829b018d4b9e35f8ddea48b00ac01d9244a5270a0c15a52898d86105c8544fc19f82)))) (q (q (ReplayFast.packedGroup 6 0x1b0476b45878b162ac42c38aa68b17163c2c58a9e999f1c2c9df8722999b196c32a8f62999328cc1cf8a1c9987330c78c85c51c99330e2e085d71ca533061cd8a30994b0e741cc8a5a864b1bfc1924c058c3a3012645d2350b22163c5414c6d8d3a1d4ca0d886f0dfe2dd2622ce7f1dc20bf46ad4c33a22a356a601c6e310bd2fb60da81b317da003429186d697db06d40d9800d241908ce38281e707ce08cc7e7498786ba1c924b9c69b278925be68f8195186525ae0fc821d043e1c924a1c22504560c3a165c2cb01821e5436949418ece2d8249dc399002524de06082c1283124a634b869122610b9698d830b05ca07e2493c0f324b9248e01580db0efd24860739266923f050c20584d90a2d12a636280e30951213e0a18517109e032248ec6590cbe115c04692b882d303dc0b4490d8d0a17f2004c2152511001610380090f2602ec001800522d123ce0ae92ae91df03dc26b812891d70344811891e91cb0e748b648dd84860e8c15548d78e12189c39248d1a3ba019a45fc2df02ce0dd212acc8904aa3a12437c69721ad20fe7be857e8fdf20fc3f786f902260c0c8f184cc909708649c24843874a41923ebc3a5224248523c0c86f0df212b49bf45e58e16146c83d44cf8e0e1c9a25ac08902dd096e7be890717da096c25a890d11f61cdc8f588050e0e410439187250a22148c28d83652202100433c88ef005a133c4b7892912860f9c0f38d3c899f1c0439685ed006200b437a84ad099e210c41f88710f0217944a082db1275179601683e71a2e1afc6bb44b584b6243431a88fb0d1e47ac25a84010bca23942d08707100a1cb43eb91290e4e0d7c47788dd11a223cc46b870107ce079c25886f705b64a0a3ebc5850c3a144447788eb07ce12b442545e58e0e47ac39b861d0cda17943eb88ef07ce23923ebc51d005e00c40168d310bee35ca33ccfa92691179689b83a507520e5c383880522521c9c1a683b90bca152c3eb88dd0cf2235a3ebc02d1246248449386f705b60e1c31d467985b63ff225ac70723d61cdc25a425b91f617b412d8c450cf112d628d89350b4a12d483994468cf323fc33c86a50d99096e396802b005e22fc4c386310cf251542b390430c6624744b9893712d619d411793e30fae4cbc12d4bed98062fb447249f18a361c2c39187270c6a0d7c1b489f1009231b24f8c70b0a36409a319c6310daa18cc4b6852513e12fb62b38bec98db25f42f445678c62159a630c72d095e42f47a94c038ec2300c622c63111fd300e3b08c0311fd30161a6872a9807410447d8c030cf2410c46888dd0e970e7c3a54c0391de146c385907b17db1d8447f4b9f8e164dea4f8c3690e5520be35393328a9f1c041f386990b2610b4258882f08f513462a785691799003600684d093d7003496e49e3801a4ce236bc00d0dad263600691c293170034a1f43df801a0f7a4c4c00d241d229600688a4930b00348064983801a3d2221bc00d086d26060068f1492ff003484a497d801a42ca4bdc00d207125e60068b9e92ef00344f14975801a40624b8c00d200508ee006823a92db00348054969801a3d2a218c00d0861259e0068f4692cb00347c94963801a3e5a225c00d1f1900a6006802880f7003403d44498d3e2212222c44508923b542238ece8893112c224444598e231bc2228c6c92c31bb4393495d87724a2c4adcf5f0dda18c4392474b83ce1d2a4acc737278d1d2e7e7874b2835255e35986ab03f525561d9948e92a709a41ac902a92a30504093494fa3d201d40ee908e929b0e4c86f494b8cc248824a4c415206d1b760b386dc928f1cb47a649138d2a244a464c04111911b8e39886e2928b505c8ee4261841a09821fcc67507f1004e16e801283d308240f445358dfa14d20d8c14b0361221637e8884927f1cc49c9493d8dea4292484c665121121be2b2886e8ddf1bbc28e49398e7643b249ac7111e5515a62a9856887a7197c1e9493187323dda181c6f90605045609e81148be703d42f9492f880e45aa21dc2e3061501b621d806c925b034c931492b8e224ff2492c71329110fde2d683f6923f0344a254001807a00020d2c5ab0349246e0ad815d0e55245e1689326853f1ad414f49138ce247b2488c72d26310fbe20683ee9213196c86044a18d261282181c2dd060524062b890d291cf003421282292031236683785c32045234e1099228822b03cc08a48cb84d216ea464c0e12281029622380a4918b04f407984dd000e492a327c6510c9e1cc425786e327cd21be37c917a905724143b288f88f2b195432c84908cf7244447c87630eca242c33d89048ebf081c85892928d43136467740978092011425980968d0337642378dde8cef01240218e65198211bc72f4613a132123c6df91b68be7061492e450182f61912195c4ef220d041e0aa8107065604c409b8501239d166633e91ee87d3021c95c427b801a3dea130c25104f60982003c795104602f400383e8893300ac06e877a8917103c01880e102961de223ec605089b21bc23d442b801a1bac39193170456438a214c9a1152615c4557436f8b322a7a052c0d9014904ae104831d06aa4aac0954301850a0a0c755429b999e33241408cde84b30afc8a482a51f760bb20fac671045e0acc12c4179804205e2087cab914aa0e6c53340c9828604a2036c24501860262035c243054d) (q (ReplayFast.packedGroup 6 0x1d54334408d8e9240e42d886b10e9215543838f6f1d321cdc62e80b1016e14740468d6704da128a74cc5dd230138fe7be8805078e0f0c1b2835f074a225271ed24f12f64d32638c6c518e1380671f86c51acf380471e44d1a072134462ed02318ba394264ac17f02f6359a629cc530d8232524aac5cd20590d0e4aa83429a9f353c3608f768a9f266c81f89a1133e153c4d24e738e0e1cdc28e4d819b023a62700ce011ce6348a764ca81093629ca6c0c6c51d91128e6c084a29dbb3df42c14e019c0238f2764c6bf1db93a6676a86c11e81398e7448e991af924ee6a786c31eed22564cc866f127507de44a81f69c7b388c6be817b1cc524ee4c88997132a26a449d89929c03064c0c08d0c9b031b1471f456999be3664700817b0d823602180c62f00f50a6e180829b0ad23b22700ce011a9205ec71e4e679afa32440c18e229b33399c6cc505b832606640c08d0a8cf343a433c4c7198e23b0c0c48e02a0a31a0c2fe92d304ce1152002c14100091b4632d86d0a09f2a345408a832722297a21ac435260140de52a876714b1408e8119037190205f470941a1831a0684623502382fe0664811504da1021522821cf851b6a0c3a81fc99b093626625d2c1930322384a2b4c2871d2113462b484d10ae6157c5d243dfa35a0f7a6f7c1851bdd39ce0c38dec82a303ec0a843498692124a17fce7505fe0be47394fc599ae3c647868dc3118a357a53bcfc514ee126c5434005863a00126e6c03d1b99072621081c887a310841e88dca82f34cac0bc4f7b82ae3dea4abc1bf12ad40e64d18dad8ece26a244ac8971a1e05f461d41f1912a07c46d693b31a0530e60c8819518712d9e1c2839316cd3b5e76b8996a06f065c0c08c4aa06708a46445023832a313262ecc5d031237ba7f8c9bf14020e1c4e8430186020a6a251c9990946268a791c18f03263232736cd5f02f6383a6c3ce6d1e4606440cc8d869e473c8c0c98d669cdb3954695819f1cd93fbe32c910a9f2f19549ec4f899fde3e247cb8c2d0342349a7f7cfef032a06440cc8c3a9fdf4d9c0c9819718613e5e0cf936318b93e2662a93631a39364e7cb8d92880310742004eb98d16119a73ace751d720bf46a24ee9803e024491c4e818d6609026dbcdb71dc20c8c74a426f84de4b821eac3d520ad355650783871431346e0a28ff09a2b071c10042a18542345468d82f71a3934ce6998d551abe0bf47404e9985fa3bc2741ce65197a11e472d4d339aaa0be417b8d329cfb22047414ae98cda19c45744db982963fba6aace7d1aaa0bfc7714c35805a00c40158c34984f309c6dc4dcd80823e226c9cd9319e6050468d4a779f8a29da613c0df184d36e661380e301b6316a6d4cda91dd2373418e8ea69b533a646dc83191b513a6618d83231d313a6e18d83231d35407632d947aa033038401e813f25be4b527cbc1451f2d403695f8027037e488a718c047043601ea6ced00b1b3a0bfc6db42a185420be417e8e30a0170be417e8d9ea0071a54a3c4fcd80fe41ba6c9c147028a04f46c94fc3881e0f72644c043191131ce68686bf1a2531be11082270625314e63986bf18dd309e61380d901c231ba613cc5301ba38f260fcc27183e3f0a7e2c4a3093e29c260fc0dd01ae307a7e1cc5b01a232f2613c0d901c2034c6134fb39be61afc6f649878e1a261a7cecd230d7e34aa7cbc14b027e33da721c04301ca01ea6ccce3d0d7e390a6a7cd4f0d7e35225bacb750ea52c7621183cd0c4e0ff258dc1451b312c6635c8b19163a2c6a7c9c049083601ea7c6c14503553e2601d8cae9b33052409e8d9899fb04fc0a68cfc9ef7040c09a4c9f85020a1464f4c958d8a32527bbc6c51b013d8e33e9440886310c48eb4f4d82c24aba7a5c1bf1f6539ee17c82ff1cf53d2610792d09e8f0a5479dc21b03f122560f88195112936b60c28189185907c682d81f09ae7292c6b98994800b0a0c00248c588f223126d1cda31b59347e2e28d1e825705040954f39881211b44624e4588f239124dcc9e720d226e2797c6ed28621d62796c69923c13cae37687250c6a18dc03d4f1586ca0f02773c76113993b5e4c8839913293b4617189969d9f1acc3ac4ecd8b4e4a42743c51b209d3a1637c91609cef08e472fc6850cd1392e2ab939d1f86428a722c0d1118938be204929484cf099c0e0c1c103c1389e00e80c49c4b116c8d14837881e20dc2524e05a39e481a6f2c1610a4d37668ee821f05c9375603a94048a6b059c29a4dd38bda1c0428984ad108f0f9c44888471f890bce00f82f29b6b071c0fe4dad9be2175c7124da38b8217146f64d8f955a35de0b38a6a9ae7059c5294d6f9eb229ba6acc251142d347e2eb8d7e96eb1bfc37d86fd16e92d9616e8b64991303a403d49af9346502453345878b0e26bc55c42f3803a0bca4f8c5a313e11fbe2ac87ee96cb0b6c5b24c57808e087c03d4c3385b63cb23f7c2dd095e059c91e87ee963f1d9452248d38296234a349c6950d261a3c58f4b298336065469442559ade3c0c644819b04a926be9e98aa884ab35bc7818e8504aa26ba4b7c96f18ae392c0cd8d1e92df30cc0c8896e963b2ca424d8b1c9a7b0dbc5424d3186ca476c189851d224534066418d65031e394a4d7c2ff135d3396039807905ad338e1cf8a2c99c3094450d4cdf99be1b143608e2699bf380435f8e048b17) (ReplayFast.packedGroup 6 0x12d40b883770a7a474a268c08d2122436c7e48693226e3df41d283a909a226944cf899d133626444d48997132a1c041f384ad0dea1cb416f81e7250513461a18ced0ad1132e5428a8714be059c6d1447988f239aa230c17b1ae634fc6ab831d19fd10a621485590abe2a6a1efc54f11c10d0e1a1808d077644da1a1c3df011a425c32f8655013203ac0b081b70bbe148c23083430bee0bb431b8bb486870f7c0b0809901d606dc04687371f92425c32f85df226e0e9438384552422195423083d91efa14440e1834287bf023484b80991efa197c0758161249e468c8bc81b712ee0bb42ef82250a8a19ba1bac881022634d20f2c0d71e71070e6a78d81030e337a099d48b220d02660998365011a425c32a81330e8e4574383913703ca197c3308fc921b6424420083970d720c34189872521ee1bc40e182e7044a187421281df0bee11a41eb8ae9118a0f1c1588dd52066128c29385e700be152c014809902ca0f7c16c86931da226b41ba880b10e221a44d284cb0d8e345c24d89da87bf307c26883df187232f47328e5b18b6395c6cb8e451a45134626889b90936284c1c48a5e937328441c48a5c89a31344680847108da3352462c08d226e425c38381330e4a0c4c21282250bee11a418686f121ee19543a3865f077637942ef81b50a8225dc0b9855518e22302265c9b91389079639b8157253d05e62368e2e826702347e488c5226e0edc1d28f7d0d72425c099846907b205e433090910e0e14448db81e50aea05cc26541e5a5d63dbc16b81e5242d23160468fc9212e04cc234842102f20f1c0b185270e423df41ec8511236e36642ba8d2d0685153e46f890b11aa23f401b88da83cb17dc39241798cbe19540bc8f4d08c905e62ef91b682671cdc38388c5011a44dc1d283a914e24244099817907763f841db8d9321b63e0c7be90c71f9210041cb854b0a9e307c2c18c2b0b7228dc0d787bd104a079461c81950322126c6bd9285186d07964638c1f1b9a0f7c680849b25be11b453c8a4d03ca3a7a51bcc9d1d063b2424d8113146d29c621090dd20ae4dba462c08d226e05e484b8655072e424486d874507760e941d48a7082f305e4099808d21223f2489b90ab1972152c1d483a51efa3f8486d8401072e153c7be936b18564dbc61388c519da34b2462ce571d061b144624cb9811a44dc86d909107520e940bc8cb899db1c841e34cbf8ae615c453944799cba11e465f4cb99efa0e5c538cf89185523167208e3b197234644628d9082f3023489b8133212e198432a87070e6e29c42128de5235a177c1d2817902de09dc99e4a71811a44dc38383b90e49225623c8cec8cdf15546c0454f94e2288c51c8a5f151a19bc00944d1a09e293a099c08d212e197c32a913709a2148c292854f0a96177c3a381f10b02152425d86f121ba04cc71f83b7212e19841bf81f10caa1d1c84887070e4a08a43008957068e22522a7c08d212e197c86d8fc90a22151470081f10a9d380604690970caa1d1432f85450aaa3f2489b90db0a220eec2a78c7198e2399a268c08d212e197c32a87470b0615148c084d087bf3c347e284071e0d02361ef926b01190bfe69986c505fe39d26c4c3a521d5361e3458f9902e5359e6cc8d2d98a6063c6a743f38d7e1b1476343df811a0fcc2d083df01121c1c39b934287bf0fcc04685a102e60fcc2ec85a10e0e023439b93210aba34b421a83de9a5b34b43908fdb07e602342d085dd0bb24c8438391c512d64dc42d38f890a22153a696c3f31a5a1d542ee83c09a5b0fcc2d0808d242a05ca53bca470ece290249dc2ef00510fce1f983a512761c1c046873708ab46b425a43f387e624ec8c08707011a4f7c3ac853b08aa4d2c2108a7698e723e45c8c767121524ee5c8808d23023df449d49df93be2a525c8c08d0e0e42349ef493b8a763e2481c44559ede468a046ce73011909960cf905b030e37aa05bd00107663a02046c08d016e24ec13288050af6169c2ec85a10b0a144422a83a507522e444d489a1133a267c4cd8991132e2654336939f096210b411a870510be481442490d1134911562bd932526960f641a142658a4a148c2ec85dd0e6e359c35f8e0101da31cc3aa8d8704522ed4345826504d211543004c739b0e1c841e0493b816e17642ee85a70b420234288846307b21d24265c1f1068726a44d0899d133e266c37a939f095e155c26540b7900a4bac1a18f7d1ede0fcc8c080b70e42058c1b2835f04f6423c86581ff12760edc81c90371a5a36246398c9502fe1afc6af4d8982f606447068d89064637da696cfb31f3a061472a86bf1c9924ee2b49038816f4604046902d1a5a20147b792eb0e6e1ae449d82d70d16099405b83c0a05b10cc8814d43948e28341c58a349a5b460438387370a3a3df40f89038927746041e345699b32337c2b4817b1275251e37a894685ff0bfc6a182f71a5930ae4c98997132a26a44c880371349225e44b81f70302065c6154f77833a067c6254f418306061c0c28c809d4b1a2c13b4e9984123a921a1c70724e6441c011810506be0ea41a14afd87062bf253bc3c3078203b44c244a387560b5a046c08d0b42128c2d38511100a153ca3b9428894702342ec87491d3202342ec85a10aaa317429185251c7a0f1c3908d80811b3b743a490390e0e1cdc046851d0b5a3a6453b8d66816f))) (q (q (ReplayFast.packedGroup 6 0x20bc04285b5091202fc1d6850d0b9220bc04289df0b6a12242358b990dc23c747288dc71e2e3204788841501c2136448f89f515e2215405093e88dc3268c56f8ab6875b0eb41d08453078502fe4318cbd16fe26c44fa86e11e3902f605e8ad322262cac1ca8af515e22bec56e8d73159102f65008a0313ea27ec4e489bf222635cc4dd40858b6a11ac41789df0b922ae455b89a3142a1cbc1ca8f1d1ca2305c66c814d01a606bc3db878f1e2e4a9405f80bd129202144894ad39a520e4c1ca8ad295bf0e5450a49b193622e4c1ca838d15bd2e4e57c838917252dfe08183310997132c4d14b2b979a2f1c5eb8b7f165635ce1cf8448905f20bc2da48698cda2442417c5c910d220bc55a4d5d956e268c1c68a66855b3c74728814d055934d669a8ab6855b39446e38cd901a60ab40d74d359fe20e341c98b3e98ab31540c58dea9a231bac98b9123215d2846375914493bf34442e485b513be28424d8ca01260626c24efd3b713bd27fe50089ff1405344668881b89a5b12d408480fd1ebd26fe4df8391136134a657c8a01071e2d52693c70d25fd28465e189a3156e15c45084d118b92277c5e18739239a16d46888bb9261a347e4ff8a009a3b0b3c1e14d11885e1a9c7b1849125323e6a681c07522bd2d4e5aa8b570ec22d4a613cd03184e0e448174d0396aa2cfc1c58ad2984f2be41c18b92977b521c26084c31ab92ee65de8a1194222ee2503c31d1d6926ce4e98a07071626ca344c689184d33fe14e81911b092b5656a89d299fb2b54570838f168133568d38478998326444d5839f132932f68e6808f28e23e2265cccb715852e1e1c28b86960b2c145a2838d16c5270688289c1140e0e1c4e94cb794ae0e6c5354cb3983e2b0a156c2ad0f6d32965188ca514dd2dde5bb851316e1328e12183a3200d327e89186ed1ebd270e58289c284771a9c21c867f04752b461ca8ad0962b2c5451a8391141d2c561c3838b141926f6a3a8a6c84d726f41358b148f23151c2a184390b6917262e487908dc33c4426c8dc68b9f08c437045c98b96173c2e48e60993b1ce47ef4c4f9cd606542a28f3719350a46353829120c130961cf8ffc9843313c6948c5f030637c2462cc9d118a0a041428c20918b23146124c9d98e2060c64e8281050a32ca64eccb7050637e2638cc9f1a760a0c6514c4f989e34440be8c3c989f063c0bd8c4e98b71a0c90c4c478d4e125a61cc4250da930de210846285230a442484c2d808601242474c2b8ec6243a613d17d1411307e535839d14592eee16d894697673d5c47245918b222e9616e86fb073a23947ab9152973f49a44dc4b83803e4fe25c0cf7d15891ec67be8ac083470b740d187b10f6a3db4456914c819b185c066428f851e0a643344b31895e2402596c6910d1e2afa53cc8ef073e288253bc409092929c61e5840707d904ae6cb8e47025638d252ec18319bd06ae09f81aa949b03dc91f4a3789663d8246cc0e111b100de1cc80369293174c4a44a138e624eaa4abc1471e9123be1cc8cc08b2f053447742cb8d520b2a1b7c59706dd092e048824a823304f408c42a181d60a8248ec14519f9198e331891c8ddf146c5cf46378dd61bba22bc63708ad086610c89568ebf00fc3af447d8d3211f2004c0e30011073e10781ce8c771bdc31d4a118eca1d845dd49db8ece2e5a4e2c9c50eca447a4e2cb81170526b64d68b2b0ec22cb24dcc6370e4926b63b28767166105a60418168921b0c6c18c8daa918b0a0c63248978b9a40d22c5cedf0b163d0a44accbf14fa15bc54d486990d222063b38765158921a655b86938ec22ae2337c66f1b011a2634487670eca282a344ca030ec22802337cd4f033a314a14ece531cd6067c69441999aca06646c2424b853a092a22fcf2308bd16ee8cc9257252e2e64217868889a31344711454f8caa196c1534117828a045a15ec2c1057a01ea2a2c5450a9e37c40cc8e2a8a9f05fc0c68e6a8a8b394c70a81811e4109962a282650a9e349c0bf8d0e8a9f416c0c68d0284cb151413281911bdd15162a28d1d20b6358a2a2c2651ca205ec70944d19c061b0c71644cb896a3e2223cc5bb1f11118681592792019117e61b81971af107de0fb889708be311c0ce8d0288bf062c0c38c2c88af076c4864455871a10061c48a1887bf061c7bb43759ece43941be4343839a07d2150d2410c05072e07e917282673604629818b19bd02ae44a8f3281330d941e3408d9ce60264046813281330264200846108be1344046845708aa44dc3a383970e0e436c1a18737015616ec2a78269076e0ea41d28d3102e630ac2ba8a770cde0a846998d1f0d7e0dd454a40ab81321004230845f0d721344046845708aa44dc3a3839721b6116c07680ab0a4a148c1db83a9074a11e416b82290bf502ae04c840108c2117c35c84d1011a115c22a9137212e19841cb90db01da0edc1d483a51f0602ac97582d68157117c3a38457015609a418983df0afe2ecc0e5896688c3134404c84610a4a148c71e447984d225ec18983de88c3023484b865508021d1c2c14455a1160a3c9894401811a425c1a186550e8a197c86d8fc9080202643839199226e134439b83a507520edc7c184550bce15140dc9039099611e42308ba51a1d134604680990e0e44dc39b84d101120e948d6816e8cdf29dc0898a9b0ece2a522a7c089235a) (ReplayFast.packedGroup 6 0x36140cd8c9a970f3b94705818918f12dee67b8d370646354a41bc471106d2d261408cb49427053c0a38d60923b284c5fb428580760a12156c91d05590a1614290a896772cec5c38b4896df2fbc62849818a0e01244c04b1b99022f3470945599dca355c0c28e0a88db11b45b7855f16e111b62b8855916f5068662e902303423152055c0ab08da11c467442ad96360ab40a18cf297df2fbc617817d1a092fbe0c7817b18912f9664a8de895a3280c6634a1397de05ec5f2434985da0d22271c4e314262b42642ce1903123212673c47119cd343601680311ae93406290851f00f533fe31385fa860318b41804c7f9c2231fc0c18d6099af10542078f08998f39b47264adb870a0e3c56d4c939dc6370c7608c9319ad32f60a6902098fb31f4707817d1c990bde73d8d2f05ee354a65ac285198d32867078d5f030631f264ac1851a312b8e3818ae2992700147504a03940605fc0c88d0c940737b40c28d229403280c5004c8b9d463c041438cd898f732840bd8cb4825b423c09091830259318e0448f8898bf105428b4b4996762d223afc0d50ebd313e7728e07030e354261ecf1f09b23722602d21f1995300e70a8d650306320a5ebc0ed230a472a5e6c1831ac52f1e6a28c69030637f25dec15925012d8e2e085d11de9049637884ab07ce1c044248fd302492c1e923812109763d82571cc0320b12536050894c95a30e345684ad783363c7a135c26b07260e3458344e39426138c5a14a13871e0e141c98ae292831d8c5af493f83c62e4a42dc96d077d20c631a90be89ab135426e8dc48dcf25045b1432783ce0e7c34b85ed05b61bf4373889125061fcc26e8326834f3a140d383d928f91f6e25689008f270d3446b46e78d3e0e7c16d911727f518fe45586f7218618fc37344678cfa119a3becc6318f51b66339863a8d771abc155456f846208d456544518ade11446ff4373870a0b7437c837288a31f6c228461f85c20c3a2c9d2c1091d138e1c2838915ad0fc635683f10c5a4e52270c97b0131137e4bb872289430a1c884449d8e660b7437c8f7288ff0e342b986d888f7157c82581e7202d08de1f386990e0217b42588593085a216c430885f106221c4424847f08f6128468b84df09c61aec24e861f0efa24fc5098793046e02ea190c4ad07ce1c0445488a710e221249d38d171f9e0c8430e909309c12ee639686f50ae244444ff4adf9e263c3c26b8dc090b7164c56f45339142216c453872d0962157c2994bb3870a223a59dc393071a2cea59ec393071a2cf2092c1251f9d086610c830e84df1a2c137846495eb0b6c57a4b938d5a42b25bfc705122115f62be8744965712c42f68910965318c4033823b0e552bd63a98af1916a22cc9e186e286974d1c1a543738e660dca56fc16726b92b766029082802715c40094ad385be2cca564c4ad235d297638491e69423117c72e46d98db23f62501ca0302fe06146954a039a2606446f94a019c2e325472a46798e7619e2447c39d1766223a4ffc38d0cda1bd43a143c98792493a4fac1131a9d27b66498d7f031e39924e8c9d11a01277e0e3896a93a32ca462f8191187926fe0768269176926ee66f8d9902fa314a002c0d500090c463538c2d13620c4436b49b18cb2197c36649659e4e1b147654951861a1bb439249498dd61c9248fce0d1ab6060c63d49139e0a1afc77e482f9a9e297462944cb918a31aa21dc7390cb2197c2199354855b247458d8d248477088c0f041d7a6b620320eac965244502f605e8d42835f12346ca848e83331c34959416d8846315a0b5c71d0de502fe18d8950817b35541c1839114d902167be80bd0b0e172404281af017a132c0cc816d02d64cac05f802908720bbc2a086eb13460754891924683ab3d7c55b8a9526ae29020ccc5c9261d06562b88a94817b02142e4823b035e02142e4816503323c847358195248e02f40ca80fd1e4205b4995833100523dac7b29361234e378c0ea81bf1dee01bc75b8c4f063a27220cacf2119fe268a05ec1951ed602f20cacf21047a072c0ca41d583aa0d9421d419599364f540ca4199835e02140cc81d703710a7655b855f1551075e0b6816b265600a40eb8f64833302142e49247055a4c1414e819f03311e466948ad3137d1b8611e93d48a8b1cec15f83ad9fde3e5c73b41af810a17240d783ad0997161c9d180be875b17240d78085047715144d141df871628520d7c173010a172411d8365035e02fc21c93170a8106be11d85c903be02140d789b11a5a3c847298c831786065c68f4279977a3c2a0efc085265608ec69681df223609e475c4195832a27fa11dc5c9010a08ec05f84390a8212ec92384ca8477172404281af1a6a491c5dc8f211e3e130c6b241af835e0d948a5940f013106be2e48085035e309c11d80bf055b3c8478f8e53248e3594261819313d908ee042932b08721a9c2a086eb091a1c8c31592c0835f19fc16893dd078e0d7ca0340bf99162ae2042cf7d0b92277c04280bf055a26c40d78b9918ba16cc4e889f5140628043c889ed292628444e441af9362394478e814d1c26336406981af0f6e1e3c8c6846b0b6902fe2d98085055a02fc4ef85c90e7216d48e6823b18ba27fa156c9690b6502fe04289df0b9216cc2da823b08d602fc198826513fd02fe55c8ab71542299c54a8d5d29260ab2042c9df0b92)) (q (ReplayFast.packedGroup 6 0x9bc9af81cb08d1004653e85810b26152c05a80110b0210f44d585e90b3e17a42c292b10f9e1adc090825728aa505c187926113ce22cc3b7899d1352263c05e90a2887b160405a843d0bd214ec0909455061e2ca43189453048e0edc395443d802234821c7c90906fd0ca650589aa802329f400842ad8b4e4c445428a8914721c045954011802217a2136ca0d071e286203bc6d91589004605a8d0900220ab403b85810e7214dca0a832880ef16042ce859f07b21f3c03b830f087a1f6c4ea876104da2a6c5528a8d14b2291c5368a030dfa12b4a0d82df0d391f6e65b87e680ef01dc326c53922460d942fb91da855b342400880b50c9a0ab221eca7f158a2a9c54e8a490ce61f6a156d35f0b0201dc2ce859f047a44b49838f6706fe0b6437689610e460d34116861d0c4e0ab45614011816a10f44b38581282e04840084967887a342432680b4887b342405a83d90b021ce42ce859f171a0c3c21e896704da2b424b3ca99158229145518ae70fb510f65618ac5154e292454e8ae90fb500860108027087a259a008c7cf076a0042090d1e500ef0484847802500ed1936a2a8ba1193e514c594934d180a091a1f1c4390c9901de03b83e2975709f4004430f86ca1cac89183650dda17dc1874ba18e762e3629c84230bee0f8c0128d310241274617190a7266a2742575c8cd134929f62f485a10b0120ee16f8399107528061ca8a00941f07c494b8be49417267c2ca89a093cf31b443789e694030e3450749e9953a2a3c5628a7f14de28c437a847e86530b441e383c306520ed2008c01118b127965528595155d27861708346816b40f405a429985322b1236cc395143508b61db8c9115a102d605a822d0a7333a4395422d816a08b215bcefd08e2334a116c5810bd2168411682b70d6e282215bcd19045b1cac1b2872b06be08b2147ccb90fcd08b62c0853b069a152c1168a57148a2b0454c8a7b05b6044c1c986d8845b280435f8ad0816b02d42c085e90b4234842c0873908a225842f485390b3e168429b853b24a24e8411682b722960c2c78a83c7076a17d414749d58ec229b41cd8a5886432e345708a69170a0c845c444518e3a3e5215bd08f024248ec037801d01620adc1e083c7072e0ed415f84e318fa189c3f3826d08a22a3a3f3caa314ae2b0454c93f514d5192e53793f514b50ade09080ff0e1a1bca116c5810bd2167c2d085370a7649449d0864b0fce43a4171935f0e120264158837f21b208b415b445189362eb424d8ba117462dac5758d1117550ade15b8a8f153a2b145618a7f14360e5422847e78b0214ec847923b078e3f948bf823d1ba9192e9288d268b2716742f444b988725174249864b097219842c940b5816a1f9c2f449b590960c3a496c761134d1f9e2c0853b0b4207c469046b78cd6269a0bfc17f141627e44f286b713ad05fe0bf8b7511663d543b787e713aa26d493f89cc8d6f27cca1a89ce8d3b1be4a0f466b8ec226a2136c761189e29f20bfc6910d3a27a205ac0b50bd209b42c086550c7219ac39c854b0a7614dc1e38099069a05ac16c817e84db09b49a6417f9a422b440bf86c515822a645228393022618ea15bc2990ec228b452b8abb15161d2c55142ad85321d845168a57184a2aea14cca8d154a28bc52c874b157902d62c087390a9617a429d85370b4216742cf85391892348c05a83c1078e0a6468940b58bd21a343308585252e0d7c1b2816b020e0bcc15680b1016a497c06780ed049a3eec31383c304b61adc1cb827d056e26a44d58b7511661dbc3b089c10fcf1d844f0912713dd0ade568817f0d8a270415b8be519ae1f9c3af878f1bee24b47194d238b0214ec7f28cff0d6d346668c89a89a4326a468fc9a71a331d844d54d1391ae1ada627c49b151929f653d876114f9312662493a90cd23e641e18239078e0d7c1da4593989e164a190c321214534461909166820304046884d0ba18a4e524ffc57113fd1fbe1c287ee84833ba412042338b1a08ca630c6f518c111e623c82649a1314ec2c041c587160712683c06100be06da682c5df079d13fe27f813699ef1d844de4cf3844a0c2a674c3652475333e08184b4998f005c66347179f464c6c1a087172781331e030811c99771c6495984f91f4532d67548dcf063a3baa25ec53f09791b2e23484908d931b243654c9b94ae4ec45354c918d8a05fa1c7c38f148d0d2e07782d6868b0d2c1a24a0d87260e545064c7b9afa066c6484813a05a1242253c40907d6204c2534c5983e214ec7c44c318ad6295a5f2cc7b19750e76582839d04d5284635292a287bf0e4c1c68a3483170f7c618818b1a150e761ce89bd072628d222fcf9726650646508845f1a42067462c417f99362f940bf81911a0d326e71c8d4502f637f2627c739087245d2602c3bb03e124c69da842f1f360a422b5ca2d157624c45354553905e32e2284c0eb28050a7614e85530ad62aba1f9c3f31e361b04760442b8e16141c2848049199e10aa5a4cb491809203e7048d53030a3b822acc80f279d06362ac8c4f031a067c6844c959ab638340c38f0098a331446db8dbd063a3a72282c50508961caa640c51b20ed31767f48c5c98f3196c8294c5d8da61b5435193f098ab085c74c4c4981da3122628cdb706360c646d24c4997ae4d52617c60f11612fde0ce8d5a97df3a6c4868dba979b) (ReplayFast.packedGroup 6 0x44dc1cb852c84bf33b4916417f88a20dcc2ec873d0b0200849b7851b0a962b9c22c83c3072e05fc1d591eb0c72023432a8a570bf6180439081cd064215bc16f836d1ff6202c37a87d913de2bbc12f8b9c82ff1cf41b983c308b2146c2ec8581004251441da83e302fd116604c8b1482ff0ed41cb845106e6176439e858100424dbc39c851b0a9602648c183c70e420d9c2fd85ff0caa196c7c281e105522e0c05c91cd141e05fc2a584d508b2295ca50800b0a5e4fd45e5452fa9422f02296c73d0fcd135639e84bd8d6e09ba22cc9bb24d6359a1b7d31506de34f2228c3730a4a148c4b69452887b0b8481d884b068d0dbe98a836f0b2a2a0a1d9c4ad05b62b7461943739efa0042187cadf09aa30f215dc237154900869b58020855b084c15d835484df27e44f989cf2722275a0d3c6310e5504060b38a6c80d32a9c3b08aa28023004403481010aea2682080c0691352069c03480110202069c2f485a70b0a01a4894880528ae26744cd8f5310ca3ffc4cb899313223b5c8a841018bd216942d38575074a04041d290010b0a1cc42a591291086269c336899d133e266c4ca89a513261c04216920505b6193a0d3c069135200443198d1f00d309bc0d38069002215d455782ad0bd216942ba854b22522014a2b8a53167a299454f942f14510ab62ba8a9284df069c0088575155e01a4008857504de069c03480110bd216942ba854b074a400454f8a9314a62aac25687050bda44a44218a3f10d22ab2137c3af0201069e03480110aea152c2f485850b4e16940d38a8d1536241c552905910c221944388fff04de2964a3b83a9290a2af4080823714d909be1378abd0e1e1aac8008f7f24020e5c5178a6d046a22fa137c8cd100a28ba0d3c06928ae01a42f485a50b4e1614008854b034e44a440283df04de0ab449e866d202609d2156ca8314be293ca178a2284eb326c3f3426f94c2294441d8a24834f17a42ba854b034d08fe52782db1471069e1d290010b4a16148948805242a210c11f826f034e3d4c0b287731ece22ac5069167127a19b450b41a7895e450c430885f10ca21c442087b5034e09d451e41a78726044c0d34275948628cc4668a1c84df169c5278a8b0cda0ab211fca91153228ec5288a97096219b42f68b7e82034d0417483af0e261ecc1d99159200208fc1a28d0303f502d61d9870722b645641d782e90d564c8411f9347087901a618780110aea2abc05a830f020200442ba8bd10bd21614743913b0a9601a454d8a4714da2a34257905905ba059c1b983850e9e09d2034c5e90b0a3a1c89d870b0a962a6c54684af20b2217c3b988b904de296437f8069283909be39d826e80d32a6c52386f905b60e7c88b8a2f157a44b4034443d91621caa187c011016a0404385857517a2152c89d85e91d0e16142f29145045909be1af82e9262e1bca116c22d0ec22ab2116c7611516295c54c8a451ea61bfc25782db0ee618fa080c101158904861e583ec8203004405a85750bd23a1c558858522762a745248a8f072624f433685e5158502d600885750bd216dc05a867d202a418435391ef17ae24c205ac0110aea152c05a8101155e2b143e781210d222b02090ca6d154a29640b3839b110904062ba85e90b6e16142a587cf02022b045578ac5154a1a4421791910dfa2a6c52c8a4705b62bc43a9839f145e1a0c49c4101861e048205ac0110aea17a42db842f0a9608b405a83d908b224e418787cf020216142a5826f0ec22ebc5168a571532291434f839f0dfe2bd2137c26f0cda2b0a137c26f096229244808a9c861f193464f422d845a0abe5568761156108b62c2822d055e44145618aa30dfa2a644a38a6b05ba2912157d14b051d08b62c2822d0397072c3b08aa6839719b425887611ade14bc3b988ab039508b62db8585225e452c89183650dd21cac30e82af0ec22de42c285b7055e08b4a128bb0855f12c43b08d6f045a14bc5b48b730ee622ac4ff422d9ade14bc430877310e222ac11689ff153908b65c58a6922ce41a457291b5162d04061578aac816b00442ba85e90b6e048405a9317020212f41af822d155a152c157c66d055d08b61af85750bd216dc0908585045a295c5228a99061e2a8a116c22d26823d9c62d40b5802215d42f485b7024216142a59157016a295c5228a9915462ab4187c70507262eea05ad1570bd216dc090866d016a0abe3b08bb7169e2f145be83930226430c16d88a70c764e9c1a68a5d179d09be5d88b311699072e8618a48824310bc64f8f15225e444c04c8539045204843f290c703964b04365412185c64d7c1bf8dd519ca2f8c36840b58ec22a9c3b0866d0bd216148c380b510c222a429790c302ca2a74524916726be286a05ac76122ae21c40908a5b1e2a4d048ab85e90b6e09bc37687230c3a189c4b0836705e20b6421785851b6a02d412186b5054e0abc163917103ad02d63828761153a251c1ca8393016a41a45ae426fa1d6316a090c76122ae09bc0908a5a84df1cec384912f0de61c9c9c18377045904861d1839710e21d848c385e90b6e10bc2c2830f10be1dcc455866d21861d8439d8a9d22ce09bc9d380b50242327c5ae430f90e21f8c296865114620a2455f426f85b61cec8b380b50242327c52441218a7218742289069078e2d7457f8d3104de09a423440b58e762c3c5668c9f1a62))))) (q (q (q (ReplayFast.packedGroup 6 0x330c189440194021002189ca2b122a2aca131c7070e6e1c94212852702ba0c4c13190131ba905fe0bf85a10bcd14be1c3838b158d14b61db83a90e0e14b48098a5714aa13b4393452d8a5a0ea4809876714ad14b61d485039efa296226ac54b25f112f621b83a9074a0eec7be9013097a13540bf85eb14d613b628d808c89ab29ac536876714cd13364bb837312f10a7e10d829e897b0e94250cf7d14d910de1d288e1076e0eac1d483bb094210dc46f44b99efa242a21bcf7d12160e344c8838d0e0e08d425c870303ce1a6c21b87e11fa6181c30e872489730cb446144a187560ac425c84a111a912e61d488de89430cb448a88fc88ff41cc94f44599f5246f42fe445386e6178a228c409088e48cc49744498bb61764008443787820f1c1cb906285234c7c33e843323de41c4148894b0b523e6a1a1c08d22510b663808342838f2aa41af83650ac2071c38584e505b23df42c28a95086e2d545998b470e06318221bcf7d037215840e3870b06ca0d7c27282d90b0a2a1c5718a54838f0d7c3908ab309d61c2c30c91f30c2a25ac32e81c709d90b6616c86f30e762d945698b3e885f1c2c31390d509d61c8a10cc9250e260ea448c93e505c20d64198821886870f9c2f68733096210b444892830f0620b42508640865317b43808ac91a2d0c8628f852110b50b961ac8716853f4774172428f821a2b0a003c0d708de001a137cc79055108b62ec8372843b140c24786ad28a1072e10e9344821b0a7c551407788a20dcc291852500ee1764a45851b0a22152c137822d15860a3c4d58a9d14de509437a89ff071a22a445387d910821334086811306be072c5188a4909c240ec1a18a1a851f11441b980770bb2522c29185250a3609bc1168ac30a2215d4190828f15390c86a4589aa851f522c14784ad154d0a3e1af81cb2916152c53786f513fe0e3445488a70fb221042668113146229fc52493c909c2286a137c70d051d08b63b0845106e6148c292807706be072c2ec948b0e1a146c2a5822d04de0a3e39d929f1a4d09be6598aa3134e16546bb8885089218f432486dd162508b603b845106e6149428d85d9045a0e84693915f13c62ab2116c451155a2a6422883730a46149403b870d0a36176428887390aea1474551929f134e29ec25687390dea152c137822d0a7a0664522422d8e72522c1af81cb19661c345168a6b148a11fc17089870332138481d8a8b068e12e425d81bf0bea212c1258436839725fc426407786e6146c0e5822d02fe1494291828f00ee0c820fac8d7157d01de0468a9d011a1444396854b0dea509455389ab0e0a01dc524811305b61334422863e80ef26ac336873b0e7a13848898d3100ee286c51881cd0e861f740fa4321851e08b41b9851b011a296a147c7610459072e1b9851b045a02340e587611539072e1b985d902fe0a3c2918525039615d4116866d0a360234288854b0ec20c8419489f917462c9c5a68393291a044c16d88a90c761f641a6940d15e625ec1e34329811a26ac256828f0a22152c53f826f14910c864e78b6b16f22ce4256826e851f0d944c4926b21ed09be37a93d7291908b6137845106e617640bf91fb0a4a148c28d8a5703960a3c39e854b0b022b0c54c872d0dea2a8c37f873b0a2212b414f822d0e1214745568807134e28b45458449085e1ab40b2849324ae308214fc595155909be22883730bb205fc8fd836b0a4a148c28d85750016072c52b828f04de2a62147cce3158509be2a58ac315461bd452b873b0a221cb411687090a3a29ec3968a570dea08b425686ff0ce609bc323869f132224444e88b0a84df12b452b86ff04bf1d4c45a884921a108b625686ff12521d4c5168abb116a0c9c4208a45099a0d9408690f683970e8c14f417f88a20dcc2ec817f21b61494291851b0a9609bc0e5822d072e0a7c660422d8e7a08b43b089c318ce13844db41cb8396138412f426f86e617640bf90db04de0a3c1cb83210a4a148c14fc97f07850a3e13783730a3617640bf90db0ec22a9c3258a9c84df11441b985d902fe436c28d873d051d097e39e89cb141226cc12f417f88a20dcc291852502fe25ec28d85d90e7a152c1379137011a0e5c3f3832884df11441b985250a4605fc4bf897b0a36152c1da829f19820ca478a826e86531cf452b89b313a627dc9c889ee853f11441b985250a4605fc4bf851b0e7a0a3c14f83218ec2329214fc73d08a20dcc28d817f0a4a148c147897b0a960a7c2ba87611ade286c54e888314dd0a7e39e845106e6176428d817f0a4a148c4bf828f076a25ec2c0934d0042514414f918312dd0a7e1b2829f091e40cc229894928b90a7e39e876113d109be39e852f045b1d8413741cb8e7a272c50489d313ee27bc4e0949282ff11441b9851b0bb205fc0468321134d05fe0bf857508a20dcc29285230a36176439e854b08b213843459183053e072c29b822c853f05cc1cb8cb9078a1c842c58569065108b628d873d097a072e0b9851b0e7a072c3f385690e420f141da829f123a1d843628d6f17e5072e396873d06de1f9c11681cb156111662a58459078613541cb83b50a5a4e64060827b078d14b61b7852d0cda1d845588d6f153a392c49e8aec8a6f2704297c7611385135622c83c3072e135212fc9d313ee524c4f7417f8e7a0dcc2c085d900424dbc12f817e8643) (q (ReplayFast.packedGroup 6 0x7c621b806100be018c032890e825710dc030805f00c60194487812b03e20652161c43705861b841da41958092237c0ca82570032179447e88e30ace12e433985ed11e21cf4460804311d201343a588d50586328c2c588cf11c210041cb85ce879323042b888ec83e312e421b806100be018c0328c2a825704ac0228d26825713e421b84b91182018402f801700c601942b6811f03e20f249278bb500320b0c23d88e90256243c47e88e111b60f7c2c888d488f723040308017023e07c4032805f00c62ed4161843709721614470838d121e23f446d8ba511a910de3529065086e4a8a1d8c4b9075e024c46088df11fa23c447488d508f623d2161c23905861aa483f40938762024a2b6c70d0ad916be030805f00c601944878761121516562d788e8875f1c4c1d785948127024c6668fe28b63169c61645ad99ce3cc22b6c047008a15b22cac2e920d9164e0248043102616c22c5c04700864f6a2c0c049008601146eb8471195d15be3508f348adb0d744f044f98092011c351918a889f1c0c4b9431389661ce438586f28607042449d816e815702ac22742d9a8b22b0214ec6f926e50a2611a82d8845b176c11641c78d6a2372007cf7d038e1ce40ca812b11f2003c53382e906262ae438983af13061bca007c00f156e1a4c4d18ab7001e2a544ff88a70fe2071c09585ab011a0a24559829d14820c0c1a68a5c853b003c0e3812b0b560d0a144c12b038e16b4543800f0b56023455089a313fe22a443888a7032a4e9c68b82dd0c3a1ca452041c7838e1cdc14489af14ce2aa40ca812b0b0a268c7be835f100a0ea455b829d27c228ac65d838d0db608d436f8a40838f071c0074289832a0ba439d812b07424aa438c8d2709f21bca0cac00f032a071e2b78ab8832b06547be8ab6832b29544d1819514ce0e341444195801e19b44d187d71482071c436876f032a430a0e3c3a520022acc2f692150d622a1c4028a2b0e0e04ac83488cd0c3a2a842d58725038e1c8a144c00f100a28ac52a89a320aa3ffc45689ff152904ae00789a31efa2adc2b68a67071a160451582350b1629541cc905510161f8c438876115720a24095458b9efa2adc007876129162ae22c0cf7d156e003c40286928adb15b48fd8ab88adb3df4189cab70ec2003a095d0db1565003e55a80b915721a940958a2b001e4854533412b85922842007cab501722ae49e58a551346003c50a856d04fa160430e858b056204ac80083128b1702e455c8ab50d4a4a822c0cab501722ae49e58a551346003c50a856d20aa202c4389069156640040e28624801f2ad405c8ab90d4a268c33f82d127961b3c52a889f14ce003c16f90491efe0e5c51585811016454c1c69155156d160630e887120d218ac559400f81722ae455a9155156e1c3c55986a50cfe0b44367861d279629544d18a67071a50540078a2a81732ad4a2a80b888eb45fc0898d3881733df455a9417156e28ac34f8a15045e19d44d185810e5e2a548b388a90fc621c48ca8a55073e23448238ab30bda079c304887d05160f9423a84270172311c54345818b0a28544d18f7d156e4654a0b8a5514561bfc1cf869f0ea622cc3b78580852340542d982910b6916068b38a948adf3df43b08ab68adb0e547fb8ab68ad3040c87a456382a64474965813089eb060480f44d581f604d427a84d48a7b10244aa4537890e4332296c309205513ae4f5861489cb04fc8c744d589d249ea266c17326d6087494d44bd836e15d40b88173021243aa115c22b0895128e3408cb088d33bd417c8d8288cf06d40d9807a87a715b489343ab8e0605fa1c5c8ed127a23d20f0c707038a4122008c0110bd5006e4638d7b098a33ba00cc63100362fb436a89b10032119c33e85fd00c2018c03289be80371b544d8801908ce17ac29285230036018c4df806680371b5400c85eb1362119c33e80ed12ee08842fe401980321b54168838a80331b54292852305a21b5c169801b0032331c033895103c1006e29185250daa19f4366822717c611a436b83650036006411d8dca87171b541c5857b0e56004400c836516510e2e1de909a86532fb41e382d305aa133214fcf85037e3ef49ca42758d6a1abc7da41c5876e10dc09582cf059a1c1c0e28d010e4d098e26a81b883bf169422941c5872e0e941d483ab076e10dc25e852d025607147be8707059a0b3c16882df0e66077c5458a9915822a8c37a84cf12ee2ad42b19391070e291414f87250c3a0ca455d86ab07a6098a0efc3b70e0e077a0e2c7070ac207140efc08d0e4d07167be856105a209d44d3417f8d36079c7ea412b825614b425e843707520e941dd8397038a05fc1b985ea82ff3df4292808d0a4625b45518a1715322b040bf838b27124e420e2c12b076e133c9758f6f2026128a095d013086e0eec09585a50a36114a095cf7d0ac20eac25e852d05be0ea41d283bb0e6e0ac41cb812b0eaa16ac0dc81df09ca13ac54a8ab7142a1bd40e244eb9c9e44a405e44e589ca13ac9ca8d0b23a5077e0ef853d0a6e1d9c5168915157514f63998ac1143228bc5468aaf157a08c4338842d0d0d14de1c58767142d077e0ef831282570eac6ea84d30a5a12f41db83a907761cdc15890db1f0614dca23812b03bf077c55b412b8a7a17142e0812a8a7b14e42eb8e491b360c7471b45399bbe3bcc18e8eb28a6f) (ReplayFast.packedGroup 6 0x3ec063827d17ce11ac0a38c0706660cdc5ff81eb0faa20a41f58c11083a08ac0ea435d8be217b40f581ed04fa0c54062801d1f8d0af6a318ef884e70d7465d40ad857a08e43458ea504e602b40ec80448703235c31383650701041e25991f9020e142a275c52b030227ea270c2cf059a017c3e7406180be0dcc03044df832a08b402344b98e4a1c9c11285250892018c1e344af87260062251c7311139126e3738b56892f2f3479042cb99322b5c6c1426f801a030416584fd04dd0c86190851f0a421c840f844918a36114a23dc4ad0bda1c0442344738d6a24da1fac6ad07e911a62348f1e86b70d6c0ec931a88cf01dc2f543d386b24f941a0871906610e0638490412192235c822935121aa0d9c958900c85870ebc36a85eb05aa0b4c02f40b5926a0862051c35f0742028c05a80ef077d091e3b38ac4816b349c051835f0e1a0ba439d8247016a3fd2123c35f0e1a26e469380a302a6221c1af870d07420ba439d82c30702091c33081fb060213ac7dc42c38e1a02d681488990de5028e1af83a10781006600b89ab0032269c7be866a8033005c4d59299134a1bec05189911efa26a400c88a910e20b0c05a919512e62652161c0170146465466040b587ca3df44d480191142005c4d580a313221a7c05a898f0cea08bc3979299134a17b43bb8427115e21bc2c2847328e6266a051c01713563df44d482c3059202d44c78f7d135200644508f6d002e26ac1d780a3132a52444cb83a3078a1b54390801086070e8c15f8259239a0eb205acf7d1352005c4d5876128aa269a00cc017135624b400c89990606005c4d58763001e5154194898f06ca02d2181c3d31339006600b89ab0ec6006400740b58722264a01bc5db00ed005e7be89a92026269c01b8585002d00de80989a71efa26a405a8017802e00dc4cf90db134a1c0480989a70d1e26742568f7d13521bd43969091291626444ca81e706064a0c1f391eb13350c0ea45899505b60b7c4c99135132d02d680989a7006e02344cf8f7d135219b44ce8303001e169c2d0899b13424e7c49e886110e21c1c8948805132626441c38997016a48044ca86ab15d50c0e80989a71efa36b201bcf7d1352404c4d3907513220c0c2c291fb2916436c4cb8995134a00dc4c9913b002d0c0e83a89910ac2266c3888f7d1352404c4d3866d133a1cb418191fb2916436c3ab8997132a3b5c4d2865f05be08d42f6870303ce31843b889a110f205945d443039efa26a480989a70b4a005a00ac015060508b600a822c865300541944453802a114a008c0150021112600a8466886f005422441df802a077a190c0150641008600a802086e700541b94077802a01da180c015060110c600a8d008803005426f43f7802a1382042c01501090af600a82bc8793005479543b1802a10c21d7c01517d90e2e00a9132865b0054966427b802a239a11bc0151f3d003600a800c83e3005436b41a5802a26320cac0151311064600a898482ef00544ee4097802a260a049c0151fad01ee00a897e80cb00544be4063802a25ea030c01512f1017e00a8976809b00544ba4049802a25c2023c01512d100a600a8028808b005403d4043802a09ea00bc767001d00560218049012e123c4748017065a0054023804d118201140079439120a22f447888fd11ea08dc87f88e0808b005c023805f0b1a0644046804480bf011c478401780c2017c03180650126243a00ac1910b5e011c00b801511e1005e0218049012e123c47440158322011c046832d118205dc00780970092005c00a8043121623f41e4866d07ce02ac0ca8f350936238c2ba8cc7071605c46bd81851c41065602480430b02135c2d6417797220642022c0970092010c022849f0ade128a095c6610cce124204bc06100be025c0268905001e018c032812b00c2017c04b81b7008e23c40268905001e0124196808d11fa05dc474849f07ce396c2ea8f3082ef011c04b81770092010c3ca86b107ee164c2be4177809a24146398097808e0134460806100be018c0328093120a22f4478890f065a16842d888fd11ea23a411b83b111c1024e02689050ec212e2023c04d0092011402389050126141c7be81948127146c023c1771182331c683804d00c2017c0238017002a018c0328905001e23b42b2809702e223d425781a5065a024c1d788fd11aa237c2f6870303ce2dbc5da915526be242c43488da834b003c026890500c2017c03180650255025e007804d120a23046638d07034a025c33d85a90a7610020bbc06100be018c032817703e1100620088e882ef005c00a88c1034a05dc6638d07009a241400788f511c2059c6d185950803127c56841f1921e013441541958b4a16ba0c8c04d120904ae3b2890e81730dfc1dc8960809b0124021804d0172100409585dd0bbe379c05588e882571f3c05c85b9086e018402f806300ca065448740a18a3a0c32026c12b0aba0284026804900861a9c21c8496809b02844608049008606440268cc711d235ec33b89ed031e323c2378c28809b07c402680b900921bba161c763001d064605c8019249d028609580430a7602e4994859d0802006400a88c100be02c40248257002e04ac0b7806111d223c447e88e307ce0644646811f01420b8c2b688cf058643aa200c8c1097215cc2b880b90032257a05cc1f109721d8c0f886b90171))) (q (q (ReplayFast.packedGroup 6 0x4d45f0803b027203c40818bf102f6020c02c4139805204e209ac02902a22f9c0268bf91826013c60a841501c200e46038139005a00a401181031e8e2fc45ff817b007e082468d40598ed21edc0d6404f809a2fe401c8c07182600a45ed81570842013c60e82292066024c5f080ed17ba01648ea813480b317bc26984ef09e6306c6088fcd0f2e4ab2027c15701c200a402585f10bde085c20b804f17f608840228c8901da2f845ee803b0056471c03f813d0ed203c409a404f842e00a4017813d1ef605445f88be704564674280404d8072301c014804f182a108413d804d027e307462a822117f6441c01785ed00b204f402a8826809f03bc0a98039180e304c02585f10bda10540278e31008a2ffc1018229044200fc60e8bfb029a00bc43b887b10ce01743e5849901ae07ac5ee8be104fa4952027c41502a600a42f785ed0846106c60e8c11029a4adc43b403982aa089c027838b00723e4c60e84211822074c1de8bf883a7089c01c8405005217c42f785ed03da2f9c0a884d31ee20fb417a830910422fec3e1821103a507b660a8c130ba603840aa85ef0bda07b45ee81ef17c211bc35f84a683df00a42f88087026e495c269829507de2ffa0f6c18f0031013e6098029009617c42f780cf01de03a40768bf917c22f7401d807f005607b460a8415009e1db43b480f1216d07b60aa802917b607b426a8be683db01fc014804b031e236407dc32b1835013e0778bf9044e055460980290ba6013c5ff82c703f24404013801f00462292027c20517f6013c5f380fb2379013e0768bdd01d22f840778bf90096063c19b83b7181100a60258029182a013c5ff830702aa0cbc60481ef181e0cd45f381ed0406082c1038c1d1802024c07780e901da304c5fc8be117ba174c0c78337850e23aa0f6c029182a07b420a8c1283db0c542f885ed009e2ffc0f68307066a1f5443d87d317ce00b40f78c0f02aa00fc025877b019e0e2c3118c1c866b0c1c0278bff062a17c42f680fb1ee246f417a8bfb040a467a0f7c1ef24a22f9a0f7c029182a1044183832f181205540278bff062a012c2f885ef0bda13140a5881b102a20743e9881f0f3e07b40f7820b040e09f41438c1d18022f8481980e9083e42ec6088bf107d64694235924d17b90c1e0278bff0052305418a85f10bda301c10481ed0f9a205c9288be7060e303c199c41102950c1e18a8c07009e2ffc10485f10bda07b43e68029182a1f5443d814d183a49445f387c3058308ac2fb8bfa845717c4967414f8452024a0a6c5ed042e1064311414b8bde4b12027c333067e1c9c014c157009e00a40a58bff0666301c8a78217041e084c60e8bfb1802109462b902b037e17dc16085f519fe4cfa0a5c0290412082c0a2cc0701a71c8460e4029809e2f9c0168315009617c42f6802917fe00fc0f687cb028a2fe40a5814d17c2034c3b68c13081e102420b8c0f1822466c60e414d82960c542f885ed00522ffc0f687cd007e013c5f3802d0bde3f845f880f50ed602045ee8bdb2399052e18a85f10bda00a45ff81ed0faa20a42f7814a828b0c542f885ed00522ffc0f687d5105217bc0a2814b89a613bc2798c1b18224ab46094145862a17c42f6802917fe07b43e6803f009e2f9c0168bdb0bde40a45f880f50ab900a619f802917f205145ed8e04828b0cfc19d8bdb09d21bca09fc21b009904f62798c110082012c02c840d25ad00a609780290666301c18a8db8825f03846094029809e0cf419d8be702f6064c0c78bf1182e2f740818fe1199e02248d484e906f248748f891f50052199c22d83d680b317bc2f684d309e6304420683ec80af081c1058c0104f63072027c057009e301c5ed820900b1015e7b8831517b617c42f680570f9607b402ccbff067e147202bc04f05ea301c18a804b06a1013e5ed83370a39012e2f885ed00ae012c5fc8145029604fc5f38c0717d2013c18a822a809f012c5fc813f17d205145f3814b180e053460a813b17b61352025c12f009615a45f4813d25162f9a025c12f0096301c0a3814117ce44745f4404b97e2013c0258bdb0be217bc0a78be7029203d460a805910ee075627e876880b31c8460e805900ae17b4311414f825e01645ed85ef0bda0754410814f17d205447b884d3060e0fb427d8c10829f013c025805900ae04ec2f885ef028603dc60a8335029e1f043e48769103a020c0408be117ba039c94b844107b6303c21091c1129e011219acbdb25b642ba0eac0570f8648ec0a7c5f103a904be02b85f10bda0c540978c150292050c0a78be717d2301c115c33317fe07b43e687c31ee2075617a830903a904be18a804f0096015c5ed85f10bde17b40978be9027a05045f38c07066a2ffc0f687cd0f8608ac5f880f70abb1dac27ec083010213e65f0835da39a2f72115c5f11f2221ac1154335825e2fa40a08c07027a2f9c5ed83350a3908ae17a81d583a62fea097c315009e012c02b85f10bde17b40978be103aa03c408180fb17e22f9c04181470ed6301c3e6833303da2ffa0eac31500b2015c09d8bdb0be217bc2f6920723523e9426984e918224acc1f688270fa607b40ea412f80b2015c09d8bdb0bde17b4073812f240e46a47d284d309d2304495983ed104e1f4c1ae81d597fe0ccc6038f71028e2f9a097c05900ae04ec2f885ef0bda009400e812f1c4e) (ReplayFast.packedGroup 6 0xc601a8be7000617bc2078fc307b613242238c1717ba00fc603805717f2175c07085ef0006103c1ed844717ba1104018802917d200f44698c0128ca2fc40bd922b24de0d3c80c405781d6341201fc5ef0006103c1ed844717ba00d45f38fc30992305c01f8bf901d6177ca01403f81a603840b185ef0006103c1ed844717ba00c40148be9007a012c2f6861d25d2080c105821504222ffc6008bfb01da254c4f5829e806b2f6c0ae8035180e4b6c08e4035806a307410b803f17f217bc001841307b611040ae803100522fa401e85f124d604745f880f11826111c2458bdd0ed64a5c0418be080831c2c293403f8bde000c01a8c1d08260f6c22082a117ba111c609403597b61c6c28e4003807e000a019c02917d217c42f6815d046e315c603949d17fd000e01a8bf9025e00c440e8003182a00a45f4803d009601740198053180100ce0148be9007a012c40e803100ba080c0018c1500662f9c0ae803517f220543d0881f102e17bc2f68c1300822f840748c8913d610946088c1d07d60d4c108846b17fe2fec84e829523ba2fc418a84e48083000c60a803317ce057401a8bf910321e2440a881f00620154608804101da2f74052926b17e101562f785ed00b100ce018881d006a2fe40018c15102e1ee440a87a1103e00a45f4803d009617c42f785ed01e61da402b805d00aa014c5f08c0100fe2f740768033180e0644609841d1822016623783ea806700a45f4925b062a083c104803317f62ffc7a58c0880af00d40978bf880ab00a45f4803d009601740298c0100aa30248638bf102f63e3202ac0e900522fa492d831501e602fc1918c0717fe0a544b191dd183a08445fd4053842608540a24003806a2fe440e879f00522fa4288800317ce03cc26281170326304c60b804f8ba600e61b9800e800717b40148be9102a207c02a8c110062207401a8bf900722fc43d0878f1036219c3e3803d0096013c037815b180e053460e805300ba083c104821317f62ffc60081bf0c1e30bc149827d052a30245f080bf000602ea02ac4d914e1014e2f8805301be03646008bdd1e6e232c12681d117f5013e0188815006a2fe401c91a717e100e63d0802917d200f42f885ef149a03dc2cb84d90ed2306c608808301022f8496c8bdc806b00c401f8039009e30542628be702b2469c01a8bf0809f00fc40c8789103a2054018802917d200f402585f10bde304c02780cf01de039c075805d18022f845ee805704260834053807f17fe301c5fd824d0ed214b40798be6809f304c0b0803f102a207c018802917d217bc2f6804118224bbc53883eb1836134c235846f0bba16d45f088050195010640e881b00522fa401e804b0bda10744f5820300ba035c0718be1180240cc02a8c1c807f103c6094039903a1e7c40b8835102a207c018802917d200f42f885ef0bda00e45f380f30f1a1da401f8bf100822f7403f809f013a2f8497e80e708d60fac60892671836304c25285b90b7a0f3c60a4041807220743cf802917d22f9c3c685ef0062205401e85f101e61da408c803f17e2205c428804b17b6473479e8be10082057c60382fd17f609a4600821301aa0172020c03f17e24fac2208bdb239a2f841ec85ef0fa216e40208c150bba306c60980d7106d010601f8bf11e7a1f449f5857b0b721a2c0148be90096145426b8c1b0bb6305ca3f8428807f2f9c5ed8183010613e201cc815006200a45f4803d17b617c42f7860301e203f43b484fd17e100d640a802917d200f45ed85f10bde03dc0ea4029807200a48048be6805300a401c803f183600d4607804b0bda45dc2698041104221445388c1109e6305420884c50a2a16f46094041805200e42b48bf101ea00d460780310be217bc40b8333182a13cc6088041080e1dac1ed8083010211045f083e917b900fe01c8153006a303c01485ed09fe44748bb832b18222f9c2698c15081604844ec814a80732fe4014911d17ce00e460a926d00b22fc201cc039005244745f38035181e012c20884c50296205c40e88510f3e14548df84d3009d00e66098029007100d60148c13020600d45fc80398ba6170c07d8c14806b040c2dc803f17e200a488e8be7007230045ed815322ee43d40828135183a04e409f8c070f8a17dc3cd8bfb006a1f445ee4135805245dc2698153020644745f3802d0072300460980e30bde17b410a84170d8604f43108c1510ee16f440f8c1b07da13fc6084103805244746098039180217b4081917721ea041409a88390f8a04fc60e8215082e1b0c310413f97ce2f6c09c8c0704260b0209ac029020643d4082801d22ee00fc5f8911d17ce2f6c3cd8135183a04e460385f717f6191401a818717ba4af460b4139896e05aa09ac8550052040c8bb84d3223a2f9c01680391802304c071804b042a04f462f8c14820700fc014911d17ce2fc45fc805982f6006201fc029223a2f9c01680391802304c071804b0ad242e4936850d17f2301c60a84d30ba6084c20a804d10ae21543e3886711921dfc115814d182200fc5fd8c1d17fe06fc963404f8a1a2fc2026c04b0a2d00e601c8c07009a2fe4027805909a6040c9288be7031e05ec0c98bdd17e2305c0768e2482072fe46098c150ba610540708c1517f2012c28b88530f7606c202cc04d17f2304c0278c150ba60384014804b0be217bc0a88be7005a)) (q (ReplayFast.packedGroup 6 0x35bc020811b1735014e0c48dc6809b039c02693ec809f0ef45c3404d9d9a2e9c063404b81ce4fb49c0908125e901063a68f7d075e32e43b0803f82022aba01cc0e702b2526c08f801d05e2458c0624035a4a200ce0198b1b1e82062461d40339a1e31340cd8b1a806310a400c402f82b2177c020851c805b1c24a28402985ce0c2a003c361284e0c2a001cbdb0bda001c60a8003005a23ec5f387090a39000e609802f17f203840038c150006303c0148be9009617bc01c8bdd007e306c2e1803117ce03cc0c781ad0f6e1ee43de881f0f421f0c4128179247e30442698034806300cc018403f80722f740178bf9000e305401f85d9182e065c00c403f805e2fe460985d7001d00e6609802f17f200c40018c0f007203947128c170b9a001c60a926b17ce064c0148be901e6038402588970f6e1ee43de87a10f86209491f925b09a601346088035a19a4ac423584410f7e4e5c02d8c1d0bee1c8401a4039806200bc5fc8c1300522fa45f0803317ce03cc02e807f17ba00e460b8193007d00e60038c151826000c607802917d2116c71292b1182200e426e84d3183617647b7403f80522fa4079802f17f22f846098003181e001c60a842100962f6c44b87b70f72207c3d08799247e045426982f5009e00fc608404f8812015201fd0cd1f364ac48cd8e59090e2e4c22e887f20a100ce003926b182900c6609802917d22fc407b803117c2020c02e4031805e2fe40148be917e2304c0708003181e00c403e808117ba0394019803f0a96173427a926f09a601346089265219a306c9d185e709d50136609802f17f2012c44b87b7103e03840018c0f000e3054210802917d200f42f785ed081214f41f5820300a611ac7218c01249a058c14b829518a100fe001803f181d00ce001804d181d00c60178bf900522fa407b8003181e00f402585f10bde1dac3dc803117ba03940438033009b060401fd2bb182d00ce0178bf900522fa460980e1035500c60be8faa805f000c6078007182a1084609802917d200f402585f10bde05840188bf101ee00fc5ee802b01ba02043b587690f0a01345f080e7008a080c019877917ce102401792c2809b00a45f480f700b900ce2f785f100522fa40188bf101ee00fc5ee802b007a02043b587cd182603740018c0f000e3054210804b00e2080c3bc8033082e307201fc007182a05840018c0f08422f6c075832d007e2f9c091860b129e14741c591da807f000c6078007182a015c60b8421065a00c45f8804f039202cc86e87490d0a151c2ad803f0bba0132027c003181e001c60a8057182e1084196803117e2117401f804d0bba379451b8745037101360c38003181e001c60a8421182600a45f4804b183614ac44680390f5e1eac6088be110220f342cd846b253649347da84e709e209d431481f3019900fe0018c0f084200a45f484d31bca177460d84dd18220f3493e8b9e8063000c6078007182a10840148be917b600c42698de50bbe177460d84dd18224ac486686831cb247349b4403180522fa40018c0f000e30549458be701e600b4609803d0be217bc44687a30f4e1dac018803918224ac4341803f009a2f749b4807f25fa2f82026c003181e001c60a928b17ce00b42108c1300522fa401e804b17b60cb48e6820317c2035c3bf403f8006303c0148be91826001c60a928b17ce00e460892b1088222343d1901b0f521f1c2f8805b082e307413d85f718022fec0e88261049a3cf45ee40398bde17b453b403182c2177c02c90ef17c100be22092b11821001e0188bf9182600e45f3802917d2001c07b804c800f304c0188bf900722f9c20a8bdb000e2f84073803f005e4a2c5f8808106b900fe0148be909ae013c60d402f82b2000c607802917d200f42f885ef01921e8c3d3876b104600bc015803f17f6027c5ee4007982600c45fc803917ce056420a8003181e00a45f4806f00ba00bc0158bfb17ba03ac04e80c90f4e001c04fc60b0836304204ec03117f200ac5ee80eb005e2fec0ac85110006303c0148be909b230447c9811104461caa02ec0d70006303c0148be9007a012c2f885ef0ed601743d1846b08de04a460884d3219901be01c8be7010601369458bf08073000c607802917d200f401680f30072306c02684d309b2013c6088be10836433429b848101ae11ac02e807f010601645ee8bf1182e4fac79e85c71b0e167c007405d8be217bc85040598006303c03e807f257a2f72026c039183600a45f480f3005a10540018c0f007a17c42f785ed111a12543d187ab18221dac42c807d009a171c60b92bd17ba01fc0408be112422fc201cc02917d203cc20a84d70b7a213a018cc13082a00a45f480e10ba600c45f380391836135c02c40398a22000c607802917d201745ee805909b2304401c84c32562116c60b403980522fa407981a91f6200e460b405980522fa444680590f5501760c7802917d203cc016803d009617c42f781ad0f6e1e843b4888d00fe013c5f040598096216428b404f8006303c0148be909a613649328c10806300c4609403f8bde17b426c83ec8063174c0708415197a14440018c0f00522fa45ed84d309b2304420d83cd1f36466c93e8a5d269e17e422c40038bde000c0188c1508220ccc1ed83dd17ce11042608c171826111c5ee82a1009e2fe2018c031182500d6603822b17f5) (ReplayFast.packedGroup 6 0x29e04082bf009e051c18d8315077a0eec62880a9051a0a5402b8cab00aa36746cf820f014e3cf461f92451002255a053c37d146a0e6c4028a4881030c6c0278315077a0eec05382f90102402c8ee8c50814f0c5401f83bd0776029c87b8cc91efa003c5248a470ece419452240bba0ca2c2a053c315007e0ef41dd80bf073223bc0078a1d061a31bc05386ed017628ba05fc315007e0ef41dd8a21073e28d40078a6f061a3cbc3768a6d017741243b38c9a814b00fc1649075021e32e43b387651efa2e5a049c3010e5613cc4fe404f809e02060a9806d807e3fe2027c04f003101568ee82bf2055013e1dd83bd009e030c10d831500da01541dd83bd051a00fc07783cf1ad63df44b083791a6a17446b4406d87760ef402780c3062a015c7be803f01de0f3c14683bd077601b44b0837880db0eec27182bf1f024004040405784360ef402ac8d72085013e6a88d5b063633e201fc0ef077a0eec0d98057009e024c8478055045a177401f921d101a3fcc79d80a50ad201b400c80bb033e02fc061cb7b018634ec18e8cfa81870c6c18c8cf4817f28cc1c98a58817700641dd83bd01de06cc02b804f012601542ee803f101a08b47f9921d1e7602942b4806d211e016405d8b37072a2b3c4b090ea81770e4c5888b71022635b465382871a7d01665f7805880db08b48478c5100da02ec4e38279029e1caa05dca590ae22942052cff30366423c7b38375003209b4041403f80aa08b40d9804f211e024c02b83bd077600fc05280191efa0e7449590010b4245dc7c08173031a10a41ef890d14b1029601f8055045a013c1dd80a51d9a24ac80087490b4202f416889c100322cec1ef8a6d157a241c15d8aae814b00fc02a85dd0b0a06cc027809300ae0ef47be80bd00c60b444e0872b0c3a18b40528c771dce2d9c3b08b36814b02941358b050ec21a5437f8753116e21c48348b5b176629a2052c99113861a5437f8753116e21c43b09069140900fe02a85dd045a06cc027908f0126015c2dc83bd077600fc77e8f011dc2356c77f84151426130c28c885710a2200c3cc89570f0e39fc70691dd0ad2314494e8e9c807f024c02b8f7d007e0ebc64d403f80ae024c00c8055045a0ef41dd803f1d9a24ac80085a11f7e45dc7c08c5108da01b66458a1e80ab03bc1de806d077644dc1d78f7d0366013c847809300ae03bc1de82cd0442086c114872b1a0a146c8bb80bb014a02cc6288a57017e3304041805519922ce205fc09d146502ee05e8c5114ae00fc48940b384da0062053d1551fee0d2a02dc05b1e05029679e8374813f0dec17890f4813b0bdc622409380ae0ef41d784e10e1a0d2c114872481233df405e408383162c6a027c3bd036603bc027811d00520884036c44900be01b2040cca5137a29e41c68a4a80ff326c01fccf7194900e66b78039007d01f670687511c2901be291806d8c6a1caa02eccfd15a9015e0d980570c6a01ea02dceff1dfa356c77d8ef902920af41e58bea80af0b14077805f241501567c88057243a015202bcf91170601568448d330d7e39f2029c053071a0e24580405395c20e545ca404f993e2544a16805e809b04c409b84b7020a2562025c7350e761cdc39c8bf51ade00fc3b090151b1d00f63f682b8806b07648ed91d0801300d40049297239a495c2dd91990e761cdc39c8d6f007e4fbc01cc7611b1d00d60048bf5239900ce57d876115f1002601a8c4d006649446c681a101ce05640258dfb009a380c06d820700120ee47058e1302820c74129803904fa031400e8e23023e1b1417a8fae80730ad43f587ff06a9002601a80330342012c6fd804d1c0605649288d8d1c3600e4191828100120074048811f07a600f406582a71fce1acc65c8e230d8a380a01ec06d143d002601a804d1c0600cc0d0804b1bf6386c14092511b1a0c8c01c8207189a039c0ac93ed279a0314766854f1c463fa4004811f07a600ae3628cb880132fd49288d8d001205040a18e0b25b638a2004c0f1004a00f40158bf5009e002420a84091c5a38a470f860d0a39013e01e89230f4e049a026c035006606840258dfb01ce05649288d8d007a313401583bb077a013c70981d700ae0d040a082090c060074062807b057e101456d927101ba388a025c0e702b2494402583bb052a031400f801d1e8e0b9408f404b81ce05649f685b924a2363401e8c4d0056380c06d8e2300a638a42ee80411b021b547158e2d082e012c0a08e0b0772386c026928e80a700ac9288d8d01ce05649f68e0301b6388c2dc803d028610540258c5702da107c70e8e1f09b2114423580528097388c7018e2d09a20854004900f04fa11ac0654035834200d401980e700a6012c1d38ba70189014e5d393cc8097039c01a83b9006605645c3925100a605041dd93ed0b72012c02d806f00aa01f424285a30b4e122402e840b09b2492417a830b00fe0e8c1c7407f80aa1cac1da82250186024c9798a75088a084c7f6851680fb039c01985e127d901be02d80e702b20eec9f683b90bba4924301830b003a03141d1806f062236046c7406f884a08944c5405b80b61bb48e8405d9e220624646405b97be062460c40599d56015e5f78dd1063a3bb201ac035190e06247804035806a068202acc9703123c72029c053188501062128c56806b00cc0ac80e727da00d401c804b009a)))) (q (q (q (ReplayFast.packedGroup 6 0x2762348117013a04642e88b7707263c6208cca9500362db208bc4690a72040e2e8800e8103016429c808108d2174420a8019152a044c6548d410ebe3532040cb53010217443628ed880db0ee4395822506ee4a2c7af83a323ba15a4075842b23f63df42fb903d0c6a112441f858725f63c84081811100d902e605c837c822b15d42f0410f82c247dc075823d021e0dfc94687d103b6017a088cde31d6e0c7477b410fa3ee03ac087872100861084916410f82c247dc07583c8820f177c03b41039b0a0be477b410198a6066c6a740ff80160a3a07ecf8f215e03fc1bd40fb9f0a489486a40f593ca2b12078c70701b618d40da804313721122077c3af010903b61d782c30e420212074c8950031025e04b90e881c3013ca2940df85e6005206ec3e7089a233206dc7070e45036600686d4814f186c99186168143028406a92e48143332c06d8c2280af40541b280a10e1a015a050c365009e0f1c066895d202609f41da82e318f20dfa04fcf7d25f60a6a02bc2e10142448a027c1e105a60b248ca809f014e1664027803f05aa01841689015052241c47be800f0532330c5068018809f029c02b895b00ae027c01f82d505a6018402788f3034d013e33e804f007e0b54169806105a240547be857f0866252c23286c9123602ba06bc739020d034e02989b2805b13c40164027804e0fd2068c6370cf1033e11692c8819b0efc01f83c0819310c428240c78e5a18fa062c72f064d02fe375812481670e140d140a7807e0b5416980611dba013e16a82d3014e00fc030809f009e23cc81e404f85a200fc02740a983ee0062053c03f0b920b541698061001d02161b985ea80af0b4c16a803f00c20b54021809f007e029c02b8084814f0b540218f7d1062160a04fc2d305aa1c2c218907a809f11e400c403f809e00fc07783bd079e069a04ec9cf13921d8c4e6406d96662cd43b38b36809f0ef4053804f007e03bc1de83bb1efa02a4036408192822d82036c1b702a6449402cc9c514ad015e210903c80ab029405f404f809e0564036404f877a02a4040804f077a43dc02a83bb243a0de4875908906f63df418a8051007e0c541468c511e7a46843c88da90b96170402c853b04a901567be83bb062a014401f80ef077a0bc41bc90eb051a0f3c62887911b52174465a40518ad2027a027cf7d01de00fc0db8153079e014415f82c90102013c18a83bd0776201406280bd00063b846058c511dfe36f402a831f062e027473f8fb7018e255c11887fd06da1e6440480d3023101467be80b301020c541de83bb00a23b8402b90011f023a5c0f38a69019e0eec80083bd1dc2032455e83870ece03145ac40c9807e2f4c1c380c516a1015e04083bd0776014477080b3062a00fc02b8f811d2e079c06482d1157603345ea876117a503363b2876717b10326534803f018a309c56c876315fa2d6a02bc081077a0144077805705a602ee984825702c227aa02bc3bd07763b8401f80c5017501460598081062a00fc1de83bb0562014402b80c905be454c40587e301a203340f191dd1fa2027434f8a48819b03bc06640d3898e12fa068c31501de40047c080cda1e63142064c315019240047c090f914d1032618a80ef018e027411091dd18a23a740a9917703ce29a421883010e55031e59f8b430ec62d12028c04f007e0eec02880c505f22cfc5a187630ece2d148328b4080a300fc07790f3018a0c540288f81018e0b4405e40c78776400401f80bb9a6a270434487651609014605980c5046a0b7c02782f9028e020401f80ef077a0eec15880bb063a0c7c063879b0f3a1e2c401835712ae080c10b8e711d5a05fc0648fd10fbe3d5443c81850c620b5c126826900a23192064c68d0d3e1a549928b5d208e2d82063c2f9056217cc4938feb09c60e3440582d120062d7a05dc0ef1b4e02ec1e7872a8177082417c814706ae1ff43cc87c30be6362c9098cad0176368492c8fa1049a3cf462040bb845202ec318834a817709341348c41033603448d540b3809e031c7be80bb018a0be4510803f016502ee0408315007e0ef41dd8c0d00ae02ec04e91dd18a245dca2290f481772c3458487630ece02ec58740c78102013c1de83bb1dc2031c064899102e6066c2bc93eb18e9032604083bd07763b84062826b1321031e04083bd0776203c4c840c5877a254413d8c9e81672c24586852f0ece0b445854081877a00fc0078f7d010202940668767014e2b12040c0c7077a02041dd80c9007e3df487b80c505a202ca066c03f001e0ef40528ac3014f1c1c05384ce81930eec1de803f0102031c06283150192033c0668c9a819f0ef41dd82d120923fdc376830d01790336007876709420e64a1d40c9862a0322062c0cd018a3142066c3151e763e0490e9001019329e465240c5862a03bc2b4917721ea008c00e81051e7603141bd8e9519a20a1c510800f11de400498e87110ad61d643b386550e8e28ba063c03f0592003c0528f7d100a02fe1238ac280af0c541de83bb0ac6015c62840a992c21bb4053c27b0e4902963b187650f610206027803f077a020416480a505f2029c87b8fdb01523df424d40a9963e003a053c081100a020405282bf05920c5401f810f19723df4053876513b5029e1cd94811589029604082c9062a00fc053856922ee3f9483a80a5021e32e41cd87671701) (ReplayFast.packedGroup 6 0x14602887210bfd0146283830f00b62d24513403b9a9e314c0cd83f2803b0d7c0068f91007e014402c91f700a20d9c1af8023003e00347c8801b003a4854358803b036a017c078403b9efa0ee401f8071236e027c58c92fb18f63c5a00ec35f06ce006c0288023003a0d9c028800d1f2200ea00ec00d06be15a47be801f077200fc4408791003900ee01f8449045a18d43374033803e0034431803f007601cc019805d1f2e3fbc002849302e64dac80283fb07fa150438a8685012a0054a24405d806600ec0da8367003e00341dc803f01022e0c02e8f7d06be44dc05e80230ad207e400e405d810201740068b83047600cc01d81b506ce3e441dc835f0046326c77e82550b82003a040c033007606d41b3800d077200fc90e90fd0476021c7be835f003600f42b48a57010239bc3be825115ee2c0c3b18b00810f00cc01d81b506ce01f61dc90fd003e003401f8f7d06be006c011856904da00764d689c5169200740404033801a3e4401f835f00a201648fb803280b3218c0b9936b210a14fc33780df02d500ce01d81b500a20d9c1af80231efa00347c883b9007e487400d823b00661e440678f7d0cde01f444040338772487411d81b506be15a47be83f300fa016444089ad01020acc019407da42a19543588b1d0c0101c67be80ce80a300341af856906ce008c7be801f1f220ee401f8a57007a0144038921d003608ec040877d1ab239ba038cb83210a07e411d808680a33df401e8a5704e23e5c8ee93250efa47dc65c908517ee526201ed0fb23ee270201dc367003e00347c88165007e06dc02289eb1f26112c202803b24ea1d24028403b8b723e441dc803d00760404036cf7d21f600144e0403b986a0ee405083f300da4a3c61a83b919a63e1c77e8f051ed23bfc6ad82b70076085441e406d81420b2c7628f031aca3c9466d821502920a1201ececd007901460d484630cde48b487d8279177e2d2c5778cbf129a29ca01ed0fd200224ac9b58402803f003443191cd24260d7c038401d8d8a33741418ea6801b014400683670c6a05da006cf7d00a200341b3817701d60ee41ba8509007e0074045801f0e6e473405b91ff00f9007e1dc8267003e00e4815803d06be096201ed0bf252d00e61528dbf054d007e07583b906ea142404583f31966383401c843b28ce1bac200401d87720144284800d06ce03ac1ba803f1efa007404583f30162007c6598e0d007215d4583806c803f00fc028800d06ce0ee4284801d01d60dd47be808b016211040bb84050b7209f401e80390aea4cb400f85dd1f7100f67078df51bfa083401e84a8816303ac1dc83750a121cdc9b691cd016e01f2045d23b017501f61dc83f306be01f200ec05101d614247be83b9001a0dd401f9179252e02c4176801d01160aac08f9325017601b42ed8349017102ee4e08d4f030a337a05cc3f31966334c77e8f0308e22a2a036c1c3220a32cc64a400d807e1b5402880eb001901461dc803f1efa48ec028845f18f20df405e86d519421c8463f83af0205014603680e706ce0d7c0118f7d077200fc05d8ca1178e02e436291c91ece014400d8a57047623143be8e6f04a22b2a05dc0bb1ece09b205dc0bd04d609c47cb91dd264a0e74265406d86ce0d7c0118f7d077200fc91d806d013a3e5c7b3932513820e7463586c5190901b61b3835f247606dc02f8023077200fc03680b9978e247c65086c5193501b60db8f7d06be0ee48e4805101fa0df41bd81d722ca069404186610cce0924376843709262604036409d9efa09b2043ca570efa39bc0408251159631c40ce946881033afc6d783231d1901f664d8d8f1c1901b61b78c02804701c47f2803f077201b4040807d016e3df415280bd18ba00ac90d802303fa1c2435d8665177901c61dc803f010e090c038807d00360a92038c0710395023e0b992fd011e3d6c085816e810f0d9c5c1803f077201b411d807d054a4d440fe407d810200fc1dc806d01ce01f40438863268a023c12181c102de0424085816b0bf9021e07381b7075e00fc1dc806d100a3df47f280bd247600ae5e3891f0056328203ec0e7036e0ebc040803f077201b44028f7d20560a8c00d824b017a021c00f85db00fa00e439c9379210219a203ecdfd189637d403e8ce0810f05cc9bc92fc81030ee401f854f2462006c073804501022e0c97e83f103f9020601f83b92462039c0db83af1efa01b42a7801b017a196432a8805003e176c04393cd003a090408f83010101021e0db83af008a006c1dc803f07e21234913844b0046047c040c553123d01b611c82770cae0eb200fc01f04720afc03683b904b2039c0db80450a4602041388f9701f60a9a040c087233236fc7a883f127e5007e00f806da476099200fcf7d1fca02f401f83b900da48ec04192b51732007c0fe82a480db1c2401f83b900da1aec07381b721920112036c665048a4a0495a8082803700fc1dc921d03f207f41218fe50d764bf407383f1008900168fb823d021e02e407593eb000a03344188042800b47dc11e810f017203ac94683b90e5608941bb928b1ebe4c5c98383a323ba15a49f5873b239a47ec036843b022a15043e88e250276006c00785c10b7e3b4c7778ddb19d60014757401b8e5610ac6868f7d049a020464e80bb237202745198539022e2a5400d8b46822f17445b18a071bc1)) (q (ReplayFast.packedGroup 6 0x114c0d9801280e703ac00a9325001e1a9403940b5874a0052009c45300ca44dc1cb909121b61c1c7e4912923fa0ea41dc8019026e1cac1ef91b9061e28f45488a270026298a057c70d06be4bb48a58523097102b6170870d06be465c06483468157000c24e40a98e721c341af898705c2187c0cc847f128617dc25d8347017a07ec1d8838080770d7c01d409587361b947e54065802a146c016404b86be0332024c70d2082189c1ac82e125ee4f9492889b4808b071400ac0150d664c9201ec07b0789005603280490e2641243d88015008a01248d985a10e2640049a082e9007a0d12022c0150092421c8d940159d9a24ac800806500924a9c8d9871320921684116804522b20054346873700962ab4516829b03c62aec5518a8b202e412a025c5850e7e2ab4535872d145a2aec5458aa3046a17b421680950ca6291405f92b2808b012438991b3045a3b3439b91992156032c022851d015101260328ecd20ca1ec489b91ff264a08b4556804b233246dc00c84830091012e766892b200201948328a5723fe2ab489b822d17921ec400a804b0fae4d0400c82010abe0a6c5908b251616513425882db0ee6031a025c7b119362ab400c81730abe363c70d4015807e419403280151d9a4004495804b14ae4a9c8d9868d0b0a16845358a2d0f622ab455d8a8b1546025405a8a44812b0e1c37b82dd0511012e032801520023b343d8807700960ac43d8872d062a326c5358a2d155a2aec5458235122a10b43a08686802b1c1c3ad822d0b42006438387590cc23e9c8b28379019a1f947c78c6300290196495808d226e08b4032803f0bd501961e1892b011a4c9432a87071eba019426740798e0e3d7422b84cf02be05da01ec92b292e1c4c800803d1265012e2d0875b0eba1baca194045812a032c1b94035a172510c85b402d8176077a00bcf89002d00a608387ce803f01540074009801206d47b7400980324fb40ac803f0012177c01480cd001a0c2400f842128de00d2014c159077200fc00485df005a00d40228603249207740144035815e30da016c05f02b200fc0048079006a00b40569248806b0d6c924402d807e043c1dc83b50e6e00d4924400985420f3c68285dd0c6e05648d386030a860094078804b0012474438d802d0daa04cc055848f1515046e1b280cc8233003400c40b7816e006207acf7d01e903a67be80e8822f3df483e40539efa014a02acf7d00a904567be82d882133df413141059efa1152081cf7d178504067be946a81f73df488240f99efa41e207bcf7d204903c67be855481d73df454640e79efa2a6a06fcf7d157903567be8a4681a73df450c40cf9efa39a2064d1890662453a05ec2eb270d02ee28d83b920ed01060b08040817329241c88a1a816f146c4f887cf0163004428d870b092244ec0d981b5001a409c21580c90e56107c098862f216902867be9358813f218c0254095819617aa049d2fd001100c67be803080233df428d80110bba44ec385800d0e4d022e7908f1719b2358c6e381e51e21021e50b8a6b148a0b748ef405b82ae016a040c5a9232501fe070807e804f1c24013407f8ece1d8c561806d80da1d9c52b876700fe020438386110c3a0bd455d839905be08d434d87f91ffa4fdc1d581e720d20504109835701ee21b443a87fb1eaa1dd43c787a10f5a41541458129071a03548c6823302d1020638386270c2101fe036827d285201b43b3807f0d3608d413e836b0e5a295c64d88ff1206291416f81e70e061bdc1c39151202215ac48a880b1012050410987e310e2445c1459069089e03e406a84db081a427a03fc767157501b68ca87670ec601b403acac3148a1cdc1d4948b04e60862036d1950ece1d8c37b82dd00da01d4040808700fe2b0c47b8a8a810f1d9c3b18ac327762a8a040c7670ec651dc561407f8ece1cb455d807d953216346e940758ece2ab2036d1950ece1d8c036807311ee2b0a039c767151501b62a88589070e10b40368167003101c62f68699094501b62ac853080bb0b749d2405ba20e1c3494f40518fd215d49c090e10b3e023c30984cd0bc1012685580088057012402e851b00a2167425994231f5a15242bb83730cc61964333865f277200fc0da81b300b61b4c7f780d30e1644ec096802b076a0ee4154872b043e0322015c03f0056006202ec59d0092065202cc51b00b101262ce80492741016e07392fd2099014602893a080b316742f040518966167402487e9003201442a4843f2572447401f882f21ea04140a9859d09661524a1187390dde05ac93b841f113606d404940518b3a1242024c56924da114a01ed15f00ea3dd201dc3a7019900ce1c180032841008e022823719e5007e1b18361008900360af800c8037006c761401d892e35940ce8c82803731a40ce8d44801b0ee4006801b1e7a4fac3e880eb011212f400e836707c205da00ec68b28fe51b480e817300920de200dc03f28a6007c0068f9107720d3401f836700663df41af80230ad2007489b801b170607e403f80510e421c7c01d8619007a30c2028c507091e01440368e6907be41f44b240518a0e0c3c6698efb28563c0a00dc3b9001a3e4400f8f7d06be0d9c0118569003a00fc002826d243a08ec00d803300a20164283830f154601f401d81b5071501661dc8f7d04da0144390871f08420f44032850f0379) (ReplayFast.packedGroup 6 0x10f406a4021807a0e5c0178b81001a039c28d943d003200d4250810502ea50dc06982310a460e9c281809500e6167c028802107020ffc1f1403581a600f41d1943b045e028c0178b81001a146ca1e86fd0a4614941cb804d00ca03541b2861100ae43dc4a48709022a469c05080351f150196281943d01ce12b40178b8105ea1be406280df21aa4d4438488d704461182026c03d074650ec0518503001a146ca1e80e7095a00bc5c0871b0e42034498580d50df2031446b80de807b003402680a30a060194883811b01aa01ac38d8721084a006406880790a4a039c08980c3043e235c224803d27e101e608d80d500d618c4017801e80d700bc0358079009e007a03cc065005e01ac006801f187206f46f283c480d701ac02786d480d7003407385230a4a01ac3d8807900c6006407382f5001a044c04e91831ab501e617a80192306044c6a386c11ae101ae02680a30a0600bc5c0839f2876505c026836b0146140c0178b81073e040406a943b001a1ec400f85250a46039c03d8019230627d2032c02f001a0c8428d801e809b00340178b8100ca003c026832101490136032800f009a50ec066834d0942012c28182df005e2e041cd86ff287a163c47288b50fea0c940f180a1208e0292032c04d287603341b280d5001a1c841b3834d0942012c281802f1702146c08c805f287a039c25686f9018a037c0328d1d0121019616f839b0dfe4e9444787f3022e24fc192404d819a0d941b4800d00720464291807b078500e6007802f17021d94a0b87b0806b161407a945d022d0036026870b0e4e00340178b8106be140c1cf943b282e0d7c006802f1702140c1cd84a1006a0e7ca1d804d072e019401c9227268200ac00f4039a1b2090c1b4912b0e161bc417787230a16107c03d854f007201ac2a28275243101360178b8101020d7c281836501aa0b6c026800f287a019406f86fb0bda1cbc03c4081801a0e5c066407980321e04073404d801a0e5c066836502320212006c06501be00bc5c0872f009a1cac7dc83650a06035416d8019001a01e4a1e80810b0a163c229800e80f301343858722809b18d402687cf0a0501360178b8100ca037c34b8315009a1cac98b89610c3a41dca1e807910de22dc45988711eaa228c83480a1011a0354080801927fe5004069408d809a41dca1e802f17021cbc16d806501be1cac98b896100f20206053886e80f350f430e802f17021bec2f6872f0b0a163c07a8117001e10e4a2e845301ce11240da928b035e12b44a183e501aa222c3d2886c809b0c540178b8100ca037c34b86fb0bda0d341b2836706d2010c06a82db00f2187438e8ffd2876023402688b7116a21c430283e501ce035c3719436809b0da41b3802f1702019406f86970df601343a987b10b0a4054077944701f20204818408d80f618740178b8100ca037c34b86fb287a02345ba804d022e1ec4353826e811b00bc5c08697116e22cc4388f551a2e228c03981e3018211cc046407986ca035416d8367005e2e0403280df0df61cbc391870b287a01e43d8804d014f22d414e80e6811b071c06992f1094101e61b481f080cb1c243138722806b140c0178b81072e0e7c01a82432875013634887650ea6003c2c2844908a500be8098805005e0454032804d01bd019680987b1100a00bc032834301aa0234a1e86c128761f3c281906905b621b47aa8079072e0e947fe84a10e66415417d83b301cd01e680987b1005e20141588065011a045438387590caa3e5c03c83c280cb0194038c3a90095019603880df0ac201cc80987b100ca003c402802f0d8250ec281906910da217405391fb0942039c9fb854d02ca4ee4a1b40a790e620cc436807101be17b42b0807320261ec401786c50d7a2014a1d86950b0a16aca1b8731085a09fc7a74071a02620140178115009b1aac48c90ce805f013401786ab21b62464217402fa0261ec4026856100e60194073800f100a50ec01780d3045e19c406f8071286e16ac18993bd2772522c68a8397038a42ac28180a117fa1a1c74984771989013680987b1011a0d0c026807320261ec401780d30ce22014a1d869501b6189c3e7861d01be140c0539069001e3f4c24f9236809b00bc402943b0d6223dc90a85030942024448a80df0c4e036a017d0130f621c1c402802f0e461c94820808d09da148428f83670ac2003c0318073093e013405081ff1d1d0136383873726e2451c86d89df09ed00be80987b1100a1cdc30e80a7001e013404685210a3e1c842b0810900c6033403983c707520ce424f85031d763b547608db1005e0c746a48e8f05f2376406a404d8c3a029c00790130f621c1c402943b0d2a1f3c267850306d2013405d83a5113e47ec6c490010d62161437880df00e641a4381849f1fa62224363864301ba11f489e943c81771f3c267834d0a062014a1d84a119e2189c06f40a7a0261ec4383880528761a5439b8015016a41742768065072e0ea42509129099e50f428180f7046a0d341dc83ab0e0a1fdc22980df03c61d5430d83d5014d01ce0758073151e1d8c007876115160ebc03b80ed065101ce05d800f002a0ea403940bb81d61d9c05d407380e602ee8098a8a80e7293c0398fdd15061c140759215212e18e41a18a5f0b0a2a1451c823f070e251c540407380e603ac352875515161d9c336800f09da))) (q (q (ReplayFast.packedGroup 6 0x964a280048043245c002401d80ce001200dd05f0009005e33f8004802b0abca1b40118e760082005c02d0029001e00380cc800b2a6400580550009001e00383c680171ec40028805145a005c1d2801c80074c2c1b284df25160f1c00180cc800b001400d87b0800b006400780050f6229ac1c68025148a0b740058a5700222a8c0388ac31ef200ec60f401186be3202005c025148a044c3d88a6b071a0c540058aa30a3600ac00884531b1e06a4059400b8f62524c00540258f6229ac1c6913b15460094057811b14ae0e5c9c84025a2762a8c17a87b114d60e3450b9167114222bc0128a570e1a01d48a5803b00521bf42928a2d013e4a1c47280a9021900963d886f507f2002e9c88ac3072e0052002c00f0f621bd41b580b51586028c52b86ff000a44ec889930b023603fc5168397000e1a7c04c8753251622cc9af876f292a285a002c0a314ae02d4561836b0f6229141c9811305b60094516839f0d3e002c50b823d22fe358c6ad8077006e001c002400b94ae1ec48b388a1115e517c005810d13e202c2012c1130f620e4c39d83a30042285c33a863b069a0332010d3070605007e1d28016803b01b45354007809e007c001c007000644ec0e283b7007e0214292852300f60ed4976801d0159001e001803f010a001c0838020800f00fc01383a31baa0edc00182e3000e02146728c8921ee44ec0e285e701a249ac08e870909be0dfc0129451025616da013c01f057e000c0e28026803f071400f4027815e429c1da401d91ae212a001c1c5009e0034001801d095e292200ec761095e2912001c1c5009e007c01f8003059a0b3c030401b8ae20062001c003038a013c00f803f001a01dc396801b07460e842f58dd50a36009c03482af0962007450d8a4914b62a7433a86f72406155ca30401d8ec2043437e8a4514ae2eec54c401b8036000c0e283b7072e00fc158801f001a1cb403b801d005e1d8450b8a6b148a021c33a82310dee0b7440588091ffe3fec3ec88bb04ba235c55d86970df621bc221887d112616142948a7b0956419c556402f8e5a000c50d8a4914de2b0c33a86f705ba08c49788ffb10161f6412e809b11ae2cb4221803314fe109c980401d838a007c16682bf059e017c3e783b480370714067809105a200343b0910f14d5005e00b87070eb21ac489b85851d9e4194800801d0e6600bc00d876700da2c945978b211646144c25686f508f63cb416e861d0c222c2a00ec74d006a005c383801527be006c3b3872d002e1c1c3ac86b1226e4194800801d012e00e452b807315462aec52286f705b601f201cc0a3003b006c3b3906514d5005e00d802f2002005c00e8a690bda4ef489b87070eb21ac42c290650ece2e3c5c2811b0096295c886870318c22e2200ec7071d9e419400a874d003a00d4007806d1459007600d874d0ece00d200dc015001d005e9de87070eb2198400a87371f4e45948d68171011220fc06680fd0072005a004c00f0ec60032000c01b036a17742ef803f003a146c0048019075e148c02f804700021c6c1128041007a425c02882ed00a500f62ee85df051e00f497180432701010628d801d0bbe006404f800100b606d402f82250082013402380090bba00e479f8ef71b0a3a2c08880e3028e0ab41278f20800301340238523075e00742ef801b0a36006404f80090bba00e44a480630e0e1c34384805b00ba32e412d80011bc63cfc77b8f451e5205045d583b480c7252400c861101f6014402e8f2080a3522c8f58fc122ee024c045404d808e0ebc00d851b003200742ee85df007e00e476d804d12920174383805080bb0a3c7ad803c80a300fc30880fb1d85013601f85df003a146c0048d4b00723af40da805f0406006404f80410e3608947488e051cf201346d94047836a017c101801d0bbe146c00c809f001200fc01c8d8100821c6c1128e05008e3af46a58db31d2239e4026c31d01e60bf492140478d8a37747448eb11de2398c0a0831d037607a415981ce8087023c10e401d803617742ef8031003a03a4833810b02de12d421a401da42203a200dc51b0bbe00fc087800902c200e42ee81b506d602d487b80cd07460e848bb85230892006406c8043008e42ec04e801b003a03fc1f986c5043e324a023c09d0105010e01c81611e6e43941e4837e807b5284561403986ca046201ac02f1701009e0238019007e3352006c02f001a038400f4021801a00bc010943b00ae007a010c039001b003429285230042018c013803523b2035201ac03d004e0e9c28183a309420b7c00680210a3650f41cb801901ce1be42508239095a00bc5c086fd070a14d402e943711661ce4a0d80730d6a10e472f4027801a148c292802100c6146c013919506be1c3405787b101aa0f1c25c800905fd009e00685230a4a0084031803d005e0ed4087802707ee0352013c00d0a460084017803d076a1494031810f078e010c2818b8128761a7c28d943d01ce12b437c80c501be00d42c280f5022e47dc01380e5043900d6006851b287a039c256802f17021bf401e839704bd0086006851b287a039c256802f17021bf401e8397006a128400c8105004250ec1da804d130e02ac06a404d801a00f41cb802f1702039c28d943d003200d4250810502ea50dc39c8021076a1c3428e835f095a1bf419c86270e1a50ec06f85ed093a) (ReplayFast.packedGroup 4 0xac5538a9d095a296c38280071492000c1b28a6f05be2ee42f681f4800f003400280350ec2000400a800900562a742b88a5b0cda0b6c0074001800e003401a87610012296c0008a4905b619b454e85570032003e86183930226229c31d87930071001e05b80048003001401a8019001a1d8489d8aa706ca002452d8a9d001e29bc171930b000e00040d981b50e5601bc011400f8dea1c1416f853313fd002601a800d0ec219b40518a9d14de1bd40048ab10aae003c524803b00323d645188049072e0dc2007c00d006a1d8454e80091562028c537870d0fde0062004c019001a00d43b08a9d014629bc4ff88a910e2229c39c800d000a00d43b08a9d06be1c3446b80290e4e1c9455f8b2d00b2016c30e8aa711464ebc9d34005801a003c0028767006500160178009001e00343b38005005a296c00e801700362afc0138a6f004208f400880251462079c0068a4900320e4c23a8a9c803b003c00687670012292416d8a1b01722a7408190a3114e1fc400c803d039a007201ec3930609009e004800f001a1d9c03f8026805b002401e802f005a009e0138a30805f00bc01ec00f0ece003201cc00d0e5a2afc553829d1539000e35c8002800b013c002403581c2001200ac6b9002900ce8ca8004805f404c002402d80ae0012013d4170009)) (q (ReplayFast.packedGroup 1 0xc005800d006a19b4022801f08ce06cc00c834300260f7c01b85a100623b0c3628f16800700d400284ed000300640068005006a1d840048001002a) (ReplayFast.packedGroup 0 0x50002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26220 : (runProg 6 (evenMask 217) (s26220,get4 s26220 0) p26220).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6535 := (m.poolC false [29, 30] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h64 h78 h79 h94 h96 h104 h106 h114 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u114 Z2974 114) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s26220 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3585,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z969,(R Z4887 u78 78),Z969,Z969⟩,⟨Z1816,(R Z6453 u94 94),Z1816,Z1816⟩,⟨(R (R u114 (R Z2611 u113 113) 114) u122 122),(R Z7337 u104 104),(R (R u114 (R Z2611 u113 113) 114) u122 122),(R (R u114 (R Z2611 u113 113) 114) u122 122)⟩⟩,⟨⟨(R u1 Z180 1),Z3803,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1134,(R (R (R Z5002 u15 15) u79 79) u106 106),Z1134,Z1134⟩,⟨Z2014,(R Z6844 u94 94),Z2014,Z2014⟩,⟨(R u117 (R u114 Z2784 114) 117),(R (R Z7525 u94 94) u104 104),(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4106 u15 15) u79 79),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1308,Z5188,Z1308,Z1308⟩,⟨Z2234,Z7050,Z2234,Z2234⟩,⟨(R u57 Z3013 57),(R Z7737 u94 94),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z656,Z4658,Z656,Z656⟩,⟨Z1499,Z5493,Z1499,Z1499⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z7161 u104 104),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3644,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1008 68),(R (R Z4923 u15 15) u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1859 68),Z6718,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2689 u50 50),Z7380,(R Z2689 u50 50),(R Z2689 u50 50)⟩⟩,⟨⟨Z248,Z3873,Z248,Z248⟩,⟨Z1172,(R (R Z5022 u15 15) u79 79),Z1172,Z1172⟩,⟨Z2040,(R Z6891 u94 94),Z2040,Z2040⟩,⟨(R u53 Z2822 53),(R (R Z7591 u94 94) u104 104),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4189,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1355,Z5264,Z1355,Z1355⟩,⟨(R u124 Z2278 124),Z7075,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3098 124),(R Z7763 u94 94),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z672,(R (R (R Z4743 u15 15) u78 78) u79 79),Z672,Z672⟩,⟨(R u96 Z1580 96),(R Z5671 u106 106),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2430,Z7206,Z2430,Z2430⟩,Z3422⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3710,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1062 117),(R (R Z4945 u15 15) u79 79),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1924,Z6755,Z1924,Z1924⟩,⟨(R u53 Z2723 53),Z7431,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z317,(R (R (R Z3976 u15 15) u78 78) u79 79),Z317,Z317⟩,⟨Z1211,(R (R Z5052 u15 15) u79 79),Z1211,Z1211⟩,⟨Z2147,Z6943,Z2147,Z2147⟩,⟨(R u64 Z2877 64),(R (R Z7646 u94 94) u104 104),(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u4 Z554 4),Z4325,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1388,Z5336,Z1388,Z1388⟩,⟨Z2342,Z7104,Z2342,Z2342⟩,⟨(R u64 Z3173 64),(R Z7838 u104 104),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4795 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R Z5785 u106 106),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R u64 Z2462 64),(R Z7250 u94 94),(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3488⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3738,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1102,(R (R (R Z4969 u15 15) u79 79) u106 106),Z1102,Z1102⟩,⟨(R Z1971 u104 104),(R Z6800 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u117 Z2745 117),(R Z7474 u104 104),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4068 u15 15) u79 79),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1265 121),Z5111,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2213,Z7009,Z2213,Z2213⟩,⟨(R u57 Z2922 57),(R Z7688 u94 94),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4486,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1431 96),Z5414,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2359,(R Z7132 u94 94),Z2359,Z2359⟩,(R u64 Z3266 64)⟩,⟨⟨Z911,(R Z4845 u78 78),Z911,Z911⟩,⟨(R u114 Z1750 114),(R Z6061 u94 94),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R (R Z2501 u104 104) u128 128),Z7284,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3593,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z978 4),(R Z4900 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1825 4),(R Z6533 u94 94),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2639,Z7344,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z206 65),Z3828,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1151,(R (R Z5007 u15 15) u79 79),Z1151,Z1151⟩,⟨Z2021,Z6853,Z2021,Z2021⟩,⟨(R u117 Z2788 117),(R Z7553 u104 104),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4114 u15 15) u79 79),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1328,Z5201,Z1328,Z1328⟩,⟨Z2238,Z7057,Z2238,Z2238⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7743 u94 94),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z660,Z4718,Z660,Z660⟩,⟨Z1508,(R Z5547 u106 106),Z1508,Z1508⟩,⟨Z2403,(R Z7178 u94 94),Z2403,Z2403⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3651,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1015 68),(R (R Z4929 u15 15) u79 79),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1874 53),Z6728,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u114 Z2696 114),Z7388,(R u114 Z2696 114),(R u114 Z2696 114)⟩⟩,⟨⟨Z254,Z3877,Z254,Z254⟩,⟨Z1178,(R (R Z5029 u15 15) u79 79),Z1178,Z1178⟩,⟨Z2056,Z6898,Z2056,Z2056⟩,⟨(R u117 Z2836 117),Z7600,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4213 u106 106),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1368,Z5294,Z1368,Z1368⟩,⟨Z2297,Z7079,Z2297,Z2297⟩,⟨(R u124 (R Z3102 u122 122) 124),Z7791,(R u124 (R Z3102 u122 122) 124),(R u124 (R Z3102 u122 122) 124)⟩⟩,⟨⟨Z758,(R (R (R Z4749 u15 15) u78 78) u79 79),Z758,Z758⟩,⟨(R u96 Z1586 96),Z5691,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2438,(R Z7221 u104 104),Z2438,Z2438⟩,Z3428⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3719,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1069 117),(R (R Z4951 u15 15) u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1939,Z6766,Z1939,Z1939⟩,⟨(R u53 Z2728 53),Z7441,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z330,(R Z4046 u78 78),Z330,Z330⟩,⟨(R u96 Z1217 96),Z5066,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2154,Z6967,Z2154,Z2154⟩,⟨Z2892,Z7656,Z2892,Z2892⟩⟩,⟨⟨(R u4 Z561 4),Z4342,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1392,Z5371,Z1392,Z1392⟩,⟨Z2347,(R Z7112 u104 104),Z2347,Z2347⟩,(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨⟨(R u65 Z854 65),(R Z4806 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1659,Z5807,Z1659,Z1659⟩,⟨(R u64 Z2466 64),(R Z7254 u94 94),(R u64 Z2466 64),(R u64 Z2466 64)⟩,Z3496⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3757,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1114,(R (R Z4974 u15 15) u79 79),Z1114,Z1114⟩,⟨(R Z1976 u104 104),(R Z6819 u94 94),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u117 (R Z2752 u113 113) 117),Z7479,(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4080 u15 15) u79 79),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1274 121),Z5136,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2219,Z7018,Z2219,Z2219⟩,⟨(R u121 Z2935 121),(R Z7699 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z621 u15 15),Z4506,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u124 (R u96 Z1439 96) 124),Z5430,(R u124 (R u96 Z1439 96) 124),(R u124 (R u96 Z1439 96) 124)⟩,⟨Z2363,(R Z7139 u104 104),Z2363,Z2363⟩,Z3317⟩,⟨⟨Z938,(R Z4855 u78 78),Z938,Z938⟩,⟨Z1787,(R Z6193 u94 94),Z1787,Z1787⟩,⟨(R (R Z2505 u104 104) u128 128),Z7295,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z986 4),(R (R Z4909 u15 15) u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1833 4),(R Z6541 u94 94),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2658,(R Z7357 u94 94),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z213 65),Z3835,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1158,(R (R (R Z5012 u15 15) u79 79) u106 106),Z1158,Z1158⟩,⟨(R Z2026 u104 104),(R Z6870 u104 104),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u53 Z2808 53),Z7574,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z453,(R (R Z4120 u15 15) u79 79),Z453,Z453⟩,⟨(R (R Z1339 u94 94) u122 122),Z5220,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2242,Z7065,Z2242,Z2242⟩,⟨(R u121 Z3037 121),(R Z7750 u94 94),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z664,(R (R (R Z4734 u15 15) u78 78) u79 79),Z664,Z664⟩,⟨Z1518,Z5564,Z1518,Z1518⟩,⟨Z2409,Z7190,Z2409,Z2409⟩,Z3384⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3684,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1032 53),(R (R Z4936 u15 15) u79 79),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1903 117),(R Z6738 u94 94),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u124 (R u114 Z2703 114) 124),(R Z7401 u94 94),(R u124 (R u114 Z2703 114) 124),(R u124 (R u114 Z2703 114) 124)⟩⟩,⟨⟨(R Z276 u78 78),Z3881,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1182,(R (R Z5035 u15 15) u79 79),Z1182,Z1182⟩,⟨(R u57 Z2095 57),Z6914,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2846 117),(R Z7619 u104 104),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z540 u79 79),Z4238,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1374,Z5312,Z1374,Z1374⟩,⟨Z2319,Z7088,Z2319,Z2319⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7818 u104 104),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z784 u32 32),(R Z4761 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1594,(R Z5760 u106 106),Z1594,Z1594⟩,⟨(R Z2449 u79 79),(R Z7232 u104 104),(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3451⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3726,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1088,(R (R (R Z4956 u15 15) u79 79) u106 106),Z1088,Z1088⟩,⟨Z1948,Z6780,Z1948,Z1948⟩,⟨(R u53 Z2735 53),(R Z7449 u94 94),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4053 u15 15) u79 79),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1223 96),Z5074,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2161,(R Z6982 u94 94),Z2161,Z2161⟩,⟨(R Z2908 u104 104),(R Z7667 u104 104),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u68 Z574 68),Z4378,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1415 u32 32),Z5398,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2351,(R Z7118 u94 94),Z2351,Z2351⟩,(R u64 Z3221 64)⟩,⟨⟨(R Z887 u50 50),(R Z4819 u78 78),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u65 Z1694 65),Z5837,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u64 Z2471 64),Z7261,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3503⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3789,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1123 u94 94),(R (R Z4991 u15 15) u79 79),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1986,Z6825,Z1986,Z1986⟩,⟨(R u53 Z2757 53),Z7492,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z387,(R (R Z4088 u15 15) u79 79),Z387,Z387⟩,⟨(R u121 Z1280 121),Z5158,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2223,Z7031,Z2223,Z2223⟩,⟨(R u121 Z2944 121),(R Z7719 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4538,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1471,(R Z5471 u106 106),Z1471,Z1471⟩,⟨Z2367,Z7143,Z2367,Z2367⟩,Z3335⟩,⟨⟨Z948,(R (R Z4866 u78 78) u106 106),Z948,Z948⟩,⟨Z1797,(R Z6253 u94 94),Z1797,Z1797⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7304,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3635,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z999 68),(R (R Z4919 u15 15) u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1838 4),(R Z6556 u94 94),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2663 u113 113),(R Z7364 u104 104),(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨Z225,Z3854,Z225,Z225⟩,⟨Z1164,(R (R (R Z5017 u15 15) u79 79) u106 106),Z1164,Z1164⟩,⟨Z2032,Z6875,Z2032,Z2032⟩,⟨(R u53 Z2818 53),(R Z7582 u104 104),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z464,Z4175,Z464,Z464⟩,⟨Z1346,Z5247,Z1346,Z1346⟩,⟨(R Z2268 u60 60),Z7070,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u121 Z3041 121),(R (R Z7756 u94 94) u104 104),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z668,(R (R (R Z4739 u15 15) u78 78) u79 79),Z668,Z668⟩,⟨Z1564,(R Z5664 u106 106),Z1564,Z1564⟩,⟨Z2418,Z7197,Z2418,Z2418⟩,Z3413⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3692,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1053 117),(R (R Z4941 u15 15) u79 79),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1911 117),(R Z6742 u104 104),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u124 Z2709 124),(R Z7424 u94 94),(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨Z281,Z3885,Z281,Z281⟩,⟨(R Z1207 u32 32),(R (R Z5041 u15 15) u79 79),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2126 121),Z6934,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2859,(R Z7633 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R Z545 u79 79),Z4250,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1379,Z5326,Z1379,Z1379⟩,⟨Z2323,(R Z7097 u94 94),Z2323,Z2323⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7827,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z811,(R Z4773 u78 78),Z811,Z811⟩,⟨(R u96 Z1638 96),(R Z5770 u106 106),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2454,(R Z7242 u104 104),Z2454,Z2454⟩,Z3470⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3732,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1098,(R (R Z4964 u15 15) u79 79),Z1098,Z1098⟩,⟨Z1967,Z6786,Z1967,Z1967⟩,⟨(R u117 Z2740 117),(R Z7462 u104 104),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4058 u15 15) u79 79),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1235,Z5087,Z1235,Z1235⟩,⟨Z2198,(R Z6997 u94 94),Z2198,Z2198⟩,⟨(R u57 Z2916 57),Z7679,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4406,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1421 96),Z5408,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2355,Z7126,Z2355,Z2355⟩,(R Z3259 u128 128)⟩,⟨⟨Z901,(R (R Z4839 u78 78) u106 106),Z901,Z901⟩,⟨Z1712,Z5868,Z1712,Z1712⟩,⟨Z2481,Z7275,Z2481,Z2481⟩,Z3531⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3797,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1127 u94 94),(R (R Z4997 u15 15) u79 79),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1995,Z6835,Z1995,Z1995⟩,⟨(R u117 (R u114 Z2780 114) 117),Z7508,(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4096 u15 15) u79 79),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1300,Z5176,Z1300,Z1300⟩,⟨Z2228,(R Z7043 u94 94),Z2228,Z2228⟩,⟨(R u57 Z2956 57),(R Z7733 u94 94),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4586 u106 106),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1495 u94 94),Z5480,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2382,Z7154,Z2382,Z2382⟩,Z3351⟩,⟨⟨Z964,(R Z4875 u78 78),Z964,Z964⟩,⟨Z1808,(R Z6309 u94 94),Z1808,Z1808⟩,⟨(R u114 Z2605 114),Z7323,(R u114 Z2605 114),(R u114 Z2605 114)⟩,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3586,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z970,(R Z4888 u78 78),Z970,Z970⟩,⟨Z1817,(R Z6469 u104 104),Z1817,Z1817⟩,⟨Z2623,Z7339,Z2623,Z2623⟩⟩,⟨⟨(R u1 Z186 1),Z3805,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1135,(R (R Z5003 u15 15) u79 79),Z1135,Z1135⟩,⟨Z2016,(R Z6845 u94 94),Z2016,Z2016⟩,⟨(R u117 (R u114 Z2785 114) 117),(R Z7529 u94 94),(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4107 u15 15) u79 79),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1311,Z5189,Z1311,Z1311⟩,⟨Z2235,Z7053,Z2235,Z2235⟩,⟨(R u57 Z3014 57),(R Z7738 u94 94),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z657,Z4694,Z657,Z657⟩,⟨Z1505,Z5508,Z1505,Z1505⟩,⟨(R (R Z2400 u78 78) u106 106),Z7164,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3645,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1010 68),(R (R Z4926 u15 15) u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1860 68),(R Z6721 u94 94),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R (R Z2690 u50 50) u60 60),(R Z7384 u104 104),(R (R Z2690 u50 50) u60 60),(R (R Z2690 u50 50) u60 60)⟩⟩,⟨⟨Z249,Z3874,Z249,Z249⟩,⟨Z1174,(R (R Z5025 u15 15) u79 79),Z1174,Z1174⟩,⟨Z2044,Z6892,Z2044,Z2044⟩,⟨(R u117 Z2833 117),(R Z7593 u94 94),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4193,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1358,(R Z5273 u106 106),Z1358,Z1358⟩,⟨(R u124 Z2285 124),(R Z7076 u104 104),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R (R u124 (R Z3099 u122 122) 124) u128 128),(R Z7764 u94 94),(R (R u124 (R Z3099 u122 122) 124) u128 128),(R (R u124 (R Z3099 u122 122) 124) u128 128)⟩⟩,⟨⟨Z675,(R (R (R Z4744 u15 15) u78 78) u79 79),Z675,Z675⟩,⟨(R u96 Z1581 96),Z5679,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2432,Z7212,Z2432,Z2432⟩,Z3424⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3712,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1064 117),(R (R Z4947 u15 15) u79 79),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1933,Z6760,Z1933,Z1933⟩,⟨(R u53 Z2724 53),Z7432,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z323,(R Z4032 u78 78),Z323,Z323⟩,⟨Z1212,(R (R Z5053 u15 15) u79 79),Z1212,Z1212⟩,⟨Z2149,(R Z6953 u104 104),Z2149,Z2149⟩,⟨Z2878,(R Z7648 u94 94),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z555 4),(R Z4329 u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1389,Z5338,Z1389,Z1389⟩,⟨Z2344,Z7107,Z2344,Z2344⟩,⟨Z3183,(R Z7840 u104 104),Z3183,Z3183⟩⟩,⟨⟨(R u65 Z845 65),(R Z4798 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z5788 u106 106),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2463,(R (R Z7251 u94 94) u104 104),Z2463,Z2463⟩,Z3489⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3739,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1103,(R (R Z4970 u15 15) u79 79),Z1103,Z1103⟩,⟨(R Z1972 u104 104),(R Z6808 u94 94),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u117 Z2749 117),(R Z7475 u104 104),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4076 u15 15) u79 79),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1268 121),Z5113,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2215,(R Z7010 u104 104),Z2215,Z2215⟩,⟨(R u57 Z2926 57),(R (R Z7691 u94 94) u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4494,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1432 96),Z5417,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2360,(R Z7133 u94 94),Z2360,Z2360⟩,(R u64 Z3267 64)⟩,⟨⟨Z917,(R Z4847 u78 78),Z917,Z917⟩,⟨(R Z1760 u106 106),Z6101,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2502 u104 104),Z7287,(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3594,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z980 4),(R Z4903 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1827 4),(R Z6535 u94 94),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2645,Z7349,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z207 65),Z3829,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1155,(R (R Z5008 u15 15) u79 79),Z1155,Z1155⟩,⟨Z2022,(R Z6863 u104 104),Z2022,Z2022⟩,⟨(R u117 Z2789 117),Z7561,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4116 u15 15) u79 79),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1336 u94 94) u122 122),Z5204,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2239,(R Z7058 u94 94),Z2239,Z2239⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7744 u94 94),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z661,Z4719,Z661,Z661⟩,⟨Z1509,(R Z5550 u106 106),Z1509,Z1509⟩,⟨Z2404,Z7179,Z2404,Z2404⟩,Z3376⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3677,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1016 68),(R (R Z4930 u15 15) u79 79),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1879 53),Z6732,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u124 Z2697 124),Z7392,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨Z264,Z3878,Z264,Z264⟩,⟨Z1179,(R (R Z5031 u15 15) u79 79),Z1179,Z1179⟩,⟨Z2083,(R Z6907 u94 94),Z2083,Z2083⟩,⟨(R u117 Z2843 117),Z7601,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z518 u15 15),Z4218,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1370,Z5296,Z1370,Z1370⟩,⟨Z2299,Z7080,Z2299,Z2299⟩,⟨(R (R u124 (R Z3104 u122 122) 124) u128 128),(R Z7797 u104 104),(R (R u124 (R Z3104 u122 122) 124) u128 128),(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R (R Z4750 u15 15) u78 78) u79 79),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u96 Z1588 96),Z5701,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2439,Z7223,Z2439,Z2439⟩,Z3430⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3721,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1070,(R (R Z4952 u15 15) u79 79),Z1070,Z1070⟩,⟨Z1942,(R Z6769 u94 94),Z1942,Z1942⟩,⟨(R u53 Z2729 53),(R Z7444 u94 94),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z332 u79 79),(R (R Z4050 u15 15) u79 79),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1218,Z5069,Z1218,Z1218⟩,⟨Z2157,(R Z6972 u94 94),Z2157,Z2157⟩,⟨Z2898,Z7657,Z2898,Z2898⟩⟩,⟨⟨(R u4 Z563 4),Z4350,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1393,(R Z5378 u106 106),Z1393,Z1393⟩,⟨Z2348,Z7114,Z2348,Z2348⟩,(R (R Z3208 u94 94) u128 128)⟩,⟨⟨(R Z859 u113 113),(R Z4809 u78 78),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u1 Z1663 1),Z5813,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u64 Z2468 64),(R Z7255 u94 94),(R u64 Z2468 64),(R u64 Z2468 64)⟩,Z3498⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3763,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1115,(R (R Z4975 u15 15) u79 79),Z1115,Z1115⟩,⟨Z1977,Z6820,Z1977,Z1977⟩,⟨Z2753,Z7483,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4081 u15 15) u79 79) u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1276 121),Z5137,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2220,(R Z7022 u104 104),Z2220,Z2220⟩,⟨(R u121 Z2937 121),Z7700,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z644,Z4509,Z644,Z644⟩,⟨Z1447,Z5453,Z1447,Z1447⟩,⟨Z2364,Z7140,Z2364,Z2364⟩,Z3319⟩,⟨⟨Z940,(R (R Z4860 u78 78) u106 106),Z940,Z940⟩,⟨Z1788,(R Z6196 u94 94),Z1788,Z1788⟩,⟨(R (R Z2506 u104 104) u128 128),(R Z7297 u94 94),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z987 4),(R (R Z4910 u15 15) u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1834 4),(R (R Z6545 u94 94) u104 104),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2659,(R Z7358 u94 94),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z214 65),Z3837,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1160,(R (R (R Z5013 u15 15) u79 79) u106 106),Z1160,Z1160⟩,⟨(R Z2027 u104 104),(R Z6871 u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u53 Z2809 53),Z7575,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z459,Z4122,Z459,Z459⟩,⟨(R (R Z1340 u94 94) u122 122),Z5231,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2243,Z7066,Z2243,Z2243⟩,⟨(R u121 Z3038 121),(R Z7751 u94 94),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z665,(R (R (R Z4735 u15 15) u78 78) u79 79),Z665,Z665⟩,⟨Z1519,Z5570,Z1519,Z1519⟩,⟨Z2412,Z7191,Z2412,Z2412⟩,Z3385⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3686,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1033 53),(R (R Z4937 u15 15) u79 79),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u117 Z1905 117),Z6739,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u114 Z2704 114),(R Z7413 u94 94),(R u114 Z2704 114),(R u114 Z2704 114)⟩⟩,⟨⟨Z277,Z3882,Z277,Z277⟩,⟨Z1186,(R (R Z5037 u15 15) u79 79),Z1186,Z1186⟩,⟨(R u121 Z2121 121),Z6919,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2847 117),(R Z7620 u104 104),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z541 u79 79),Z4239,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1375,Z5320,Z1375,Z1375⟩,⟨Z2320,(R Z7089 u104 104),Z2320,Z2320⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7819 u104 104),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u96 Z803 96),(R Z4764 u78 78),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1597,(R Z5761 u106 106),Z1597,Z1597⟩,⟨(R Z2450 u79 79),Z7234,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3456⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3727,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1090,(R (R Z4958 u15 15) u79 79),Z1090,Z1090⟩,⟨Z1955,Z6781,Z1955,Z1955⟩,⟨(R u53 Z2736 53),(R Z7450 u94 94),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4054 u15 15) u79 79),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1226 96),Z5081,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2189,(R Z6992 u94 94),Z2189,Z2189⟩,⟨(R (R Z2909 u104 104) u128 128),(R Z7673 u104 104),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4382 u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1418 u60 60),Z5399,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2352,Z7119,Z2352,Z2352⟩,Z3237⟩,⟨⟨(R Z888 u50 50),(R Z4822 u78 78),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u65 Z1698 65),Z5845,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2472,Z7262,Z2472,Z2472⟩,Z3505⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3791,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1124 u94 94),(R (R (R Z4992 u15 15) u79 79) u106 106),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1988,Z6827,Z1988,Z1988⟩,⟨(R u53 Z2761 53),Z7501,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4089 u15 15) u79 79),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1282,Z5164,Z1282,Z1282⟩,⟨Z2224,Z7038,Z2224,Z2224⟩,⟨(R (R u121 (R Z2945 u113 113) 121) u122 122),(R Z7720 u104 104),(R (R u121 (R Z2945 u113 113) 121) u122 122),(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z4549,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1472,(R Z5472 u106 106),Z1472,Z1472⟩,⟨Z2368,Z7145,Z2368,Z2368⟩,Z3337⟩,⟨⟨Z950,(R (R Z4867 u78 78) u106 106),Z950,Z950⟩,⟨Z1802,(R Z6272 u104 104),Z1802,Z1802⟩,⟨(R u114 Z2598 114),Z7305,(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3639,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1002 68),(R (R Z4920 u15 15) u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1848 68),(R Z6557 u94 94),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2665 u113 113),Z7366,(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨Z228,Z3861,Z228,Z228⟩,⟨Z1165,(R (R (R Z5019 u15 15) u79 79) u106 106),Z1165,Z1165⟩,⟨Z2033,Z6878,Z2033,Z2033⟩,⟨(R u53 Z2819 53),Z7584,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z487 u78 78),Z4182,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1347,Z5251,Z1347,Z1347⟩,⟨(R u124 Z2274 124),Z7071,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3086 124),(R (R Z7757 u94 94) u104 104),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z669,(R (R (R Z4740 u15 15) u78 78) u79 79),Z669,Z669⟩,⟨Z1566,(R Z5665 u106 106),Z1566,Z1566⟩,⟨(R Z2423 u15 15),Z7199,(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3417⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3694,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1056 117),(R (R (R Z4942 u15 15) u79 79) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1913 117),Z6744,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u124 Z2710 124),Z7427,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R Z302 u15 15),Z3886,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R Z1208 u32 32),(R (R Z5047 u15 15) u79 79),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 Z2128 121),(R Z6936 u94 94),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2871,(R Z7637 u104 104),Z2871,Z2871⟩⟩,⟨⟨Z546,Z4269,Z546,Z546⟩,⟨Z1381,Z5329,Z1381,Z1381⟩,⟨Z2325,Z7098,Z2325,Z2325⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7833 u104 104),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4777 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1640 96),(R Z5772 u106 106),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2456,Z7244,Z2456,Z2456⟩,Z3471⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3733,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1099,(R (R Z4965 u15 15) u79 79),Z1099,Z1099⟩,⟨Z1968,(R Z6787 u104 104),Z1968,Z1968⟩,⟨(R u117 Z2741 117),(R Z7468 u104 104),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4060 u15 15) u79 79),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1239 57),Z5088,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2204,(R Z6998 u94 94),Z2204,Z2204⟩,⟨(R u57 Z2917 57),Z7682,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4407,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1422,Z5410,Z1422,Z1422⟩,⟨Z2356,(R Z7128 u94 94),Z2356,Z2356⟩,(R Z3260 u128 128)⟩,⟨⟨(R u114 Z903 114),(R Z4840 u78 78),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R Z1735 u50 50),(R Z5914 u94 94),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2484,(R Z7278 u104 104),Z2484,Z2484⟩,Z3533⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3799,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1128 u94 94),(R (R Z4998 u15 15) u79 79),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1998,(R Z6839 u94 94),Z1998,Z1998⟩,⟨(R u117 Z2781 117),Z7513,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4101 u15 15) u79 79),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1301,Z5177,Z1301,Z1301⟩,⟨Z2230,Z7044,Z2230,Z2230⟩,⟨(R u57 Z3010 57),(R Z7734 u94 94),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z653,Z4606,Z653,Z653⟩,⟨(R Z1496 u94 94),Z5486,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2388,Z7155,Z2388,Z2388⟩,Z3352⟩,⟨⟨Z966,(R Z4876 u78 78),Z966,Z966⟩,⟨Z1813,(R Z6361 u94 94),Z1813,Z1813⟩,⟨(R (R u114 (R Z2607 u113 113) 114) u122 122),Z7328,(R (R u114 (R Z2607 u113 113) 114) u122 122),(R (R u114 (R Z2607 u113 113) 114) u122 122)⟩,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3589,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z973 4),(R Z4896 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1818,(R Z6471 u104 104),Z1818,Z1818⟩,⟨Z2634,Z7341,Z2634,Z2634⟩⟩,⟨⟨(R u1 Z188 1),Z3806,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1137,(R (R Z5004 u15 15) u79 79),Z1137,Z1137⟩,⟨Z2018,(R Z6850 u104 104),Z2018,Z2018⟩,⟨(R u117 (R u114 Z2786 114) 117),Z7536,(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4108 u15 15) u79 79),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1313,Z5192,Z1313,Z1313⟩,⟨Z2236,Z7055,Z2236,Z2236⟩,⟨(R u57 Z3015 57),(R Z7739 u94 94),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z658,Z4714,Z658,Z658⟩,⟨Z1506,Z5538,Z1506,Z1506⟩,⟨Z2401,Z7167,Z2401,Z2401⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3647,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1012 68),(R (R (R Z4927 u15 15) u79 79) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1864 68),Z6722,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u114 Z2693 114),(R Z7385 u104 104),(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨Z250,Z3875,Z250,Z250⟩,⟨Z1176,(R (R Z5027 u15 15) u79 79),Z1176,Z1176⟩,⟨Z2052,(R Z6895 u104 104),Z2052,Z2052⟩,⟨(R u117 Z2834 117),(R Z7595 u94 94),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z493,Z4194,Z493,Z493⟩,⟨Z1363,Z5281,Z1363,Z1363⟩,⟨(R u124 Z2287 124),Z7077,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R (R u124 (R Z3100 u122 122) 124) u128 128),(R Z7766 u94 94),(R (R u124 (R Z3100 u122 122) 124) u128 128),(R (R u124 (R Z3100 u122 122) 124) u128 128)⟩⟩,⟨⟨Z676,(R (R (R Z4746 u15 15) u78 78) u79 79),Z676,Z676⟩,⟨(R u96 Z1583 96),Z5680,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2433,(R Z7217 u94 94),Z2433,Z2433⟩,Z3425⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3713,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1065 117),(R (R Z4948 u15 15) u79 79),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1935,Z6761,Z1935,Z1935⟩,⟨(R u53 Z2725 53),(R Z7434 u94 94),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4034 u78 78),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u96 Z1213 96),(R (R Z5056 u15 15) u79 79),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2151,Z6959,Z2151,Z2151⟩,⟨(R u64 Z2879 64),(R Z7649 u94 94),(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4330 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1390,Z5339,Z1390,Z1390⟩,⟨Z2345,(R Z7108 u94 94),Z2345,Z2345⟩,⟨(R (R Z3205 u122 122) u128 128),Z7849,(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4802 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5795,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u64 Z2464 64),(R Z7252 u94 94),(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3493⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3741,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1105,(R (R Z4971 u15 15) u79 79),Z1105,Z1105⟩,⟨(R Z1973 u104 104),Z6809,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u117 Z2750 117),(R Z7476 u104 104),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4077 u15 15) u79 79),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1270 121),Z5114,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2216,Z7013,Z2216,Z2216⟩,⟨(R u57 Z2927 57),(R Z7693 u94 94),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z599,Z4498,Z599,Z599⟩,⟨(R u124 (R u96 Z1433 96) 124),Z5424,(R u124 (R u96 Z1433 96) 124),(R u124 (R u96 Z1433 96) 124)⟩,⟨Z2361,(R Z7134 u94 94),Z2361,Z2361⟩,(R u64 Z3272 64)⟩,⟨⟨Z926,(R Z4848 u78 78),Z926,Z926⟩,⟨Z1765,Z6124,Z1765,Z1765⟩,⟨(R Z2503 u128 128),Z7290,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3543⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3595,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z982 4),(R (R Z4905 u15 15) u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1828 4),(R Z6536 u94 94),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2647,(R Z7353 u94 94),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z208 65),Z3830,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1156,(R (R Z5010 u15 15) u79 79),Z1156,Z1156⟩,⟨(R Z2024 u104 104),Z6865,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2806,(R Z7568 u94 94),Z2806,Z2806⟩⟩,⟨⟨Z440,(R (R Z4117 u15 15) u79 79),Z440,Z440⟩,⟨(R (R Z1337 u94 94) u122 122),Z5206,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2240,(R Z7062 u104 104),Z2240,Z2240⟩,⟨(R u124 (R u121 Z3029 121) 124),(R (R Z7748 u94 94) u104 104),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨Z662,Z4730,Z662,Z662⟩,⟨Z1510,Z5555,Z1510,Z1510⟩,⟨Z2406,Z7184,Z2406,Z2406⟩,Z3378⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3682,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1023,(R (R Z4933 u15 15) u79 79),Z1023,Z1023⟩,⟨(R u53 Z1885 53),Z6733,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u124 Z2700 124),Z7393,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨Z270,Z3879,Z270,Z270⟩,⟨Z1180,(R (R Z5032 u15 15) u79 79),Z1180,Z1180⟩,⟨(R u57 Z2086 57),Z6908,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2844 117),Z7603,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z523,Z4226,Z523,Z523⟩,⟨Z1372,Z5297,Z1372,Z1372⟩,⟨Z2316,Z7083,Z2316,Z2316⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7800,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z780 u15 15),(R Z4751 u78 78),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1590,Z5707,Z1590,Z1590⟩,⟨Z2441,Z7224,Z2441,Z2441⟩,Z3441⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3722,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1076,(R (R Z4954 u15 15) u79 79),Z1076,Z1076⟩,⟨Z1943,Z6775,Z1943,Z1943⟩,⟨(R u53 Z2731 53),(R (R Z7447 u94 94) u104 104),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z333 u79 79),(R (R Z4051 u15 15) u79 79),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u96 Z1219 96),Z5072,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2159,(R Z6976 u104 104),Z2159,Z2159⟩,⟨(R (R Z2906 u104 104) u128 128),(R Z7661 u104 104),(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩⟩,⟨⟨(R u4 Z564 4),Z4354,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1394,Z5389,Z1394,Z1394⟩,⟨Z2349,Z7115,Z2349,Z2349⟩,Z3211⟩,⟨⟨Z864,(R Z4811 u78 78),Z864,Z864⟩,⟨(R u65 Z1689 65),Z5821,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2469,(R Z7259 u104 104),Z2469,Z2469⟩,Z3500⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3786,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1118,(R (R Z4977 u15 15) u79 79),Z1118,Z1118⟩,⟨Z1982,Z6821,Z1982,Z1982⟩,⟨(R u53 Z2755 53),Z7484,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4084 u15 15) u79 79) u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1277 121),Z5147,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2221,(R Z7023 u104 104),Z2221,Z2221⟩,⟨(R u121 Z2938 121),Z7701,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z645,Z4510,Z645,Z645⟩,⟨Z1469,Z5457,Z1469,Z1469⟩,⟨Z2365,Z7141,Z2365,Z2365⟩,Z3323⟩,⟨⟨Z941,(R (R Z4861 u78 78) u106 106),Z941,Z941⟩,⟨Z1789,Z6224,Z1789,Z1789⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7301 u104 104),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z989 4),(R (R Z4914 u15 15) u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1836 4),(R Z6549 u94 94),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2660 u113 113),(R Z7359 u94 94),(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨(R u65 Z218 65),Z3839,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1161,(R (R (R Z5014 u15 15) u79 79) u106 106),Z1161,Z1161⟩,⟨(R Z2028 u104 104),(R Z6872 u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u53 Z2810 53),(R Z7578 u94 94),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z461,Z4143,Z461,Z461⟩,⟨Z1341,Z5233,Z1341,Z1341⟩,⟨Z2264,Z7068,Z2264,Z2264⟩,⟨(R u121 Z3039 121),(R (R Z7754 u94 94) u104 104),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z666,(R (R (R Z4736 u15 15) u78 78) u79 79),Z666,Z666⟩,⟨Z1520,Z5582,Z1520,Z1520⟩,⟨Z2413,(R Z7192 u94 94),Z2413,Z2413⟩,Z3386⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3690,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z4938 u15 15) u79 79),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1907 117),Z6740,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u124 (R u114 Z2706 114) 124),(R Z7417 u104 104),(R u124 (R u114 Z2706 114) 124),(R u124 (R u114 Z2706 114) 124)⟩⟩,⟨⟨(R Z279 u78 78),Z3883,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R Z1203 u32 32),(R (R Z5038 u15 15) u79 79),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2123 121),(R Z6922 u94 94),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2848 117),Z7624,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z543,Z4246,Z543,Z543⟩,⟨Z1376,Z5323,Z1376,Z1376⟩,⟨Z2321,Z7093,Z2321,Z2321⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7820 u104 104),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u96 Z804 96),(R Z4766 u78 78),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R Z1605 u79 79),(R Z5766 u106 106),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R Z2452 u79 79),Z7235,(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3458⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3729,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1093,(R (R Z4959 u15 15) u79 79),Z1093,Z1093⟩,⟨Z1957,(R Z6783 u94 94),Z1957,Z1957⟩,⟨(R u117 Z2737 117),(R Z7451 u94 94),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4056 u15 15) u79 79),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1228 96),Z5084,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2194,(R Z6994 u94 94),Z2194,Z2194⟩,⟨(R (R Z2910 u104 104) u128 128),(R Z7674 u104 104),(R (R Z2910 u104 104) u128 128),(R (R Z2910 u104 104) u128 128)⟩⟩,⟨⟨(R u68 Z580 68),Z4386,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1419 u32 32) u60 60),Z5401,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨Z2353,(R Z7122 u104 104),Z2353,Z2353⟩,Z3257⟩,⟨⟨Z895,(R Z4824 u78 78),Z895,Z895⟩,⟨(R u65 Z1700 65),Z5846,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u64 Z2473 64),Z7269,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3506⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3792,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1125,(R (R Z4993 u15 15) u79 79),Z1125,Z1125⟩,⟨Z1990,Z6830,Z1990,Z1990⟩,⟨(R u53 Z2762 53),(R Z7502 u94 94),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4092 u15 15) u79 79),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1288,Z5165,Z1288,Z1288⟩,⟨Z2225,Z7040,Z2225,Z2225⟩,⟨(R u57 Z2952 57),Z7724,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4550,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1473,Z5476,Z1473,Z1473⟩,⟨Z2376,Z7149,Z2376,Z2376⟩,Z3339⟩,⟨⟨Z958,(R Z4869 u78 78),Z958,Z958⟩,⟨Z1803,Z6280,Z1803,Z1803⟩,⟨(R u114 Z2599 114),(R Z7310 u94 94),(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3641,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1004 68),(R (R Z4921 u15 15) u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1853 68),(R Z6561 u94 94),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2666,Z7373,Z2666,Z2666⟩⟩,⟨⟨Z230,Z3866,Z230,Z230⟩,⟨Z1167,(R (R (R Z5020 u15 15) u79 79) u106 106),Z1167,Z1167⟩,⟨Z2036,Z6886,Z2036,Z2036⟩,⟨(R u53 Z2820 53),(R Z7588 u94 94),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4185,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1349,Z5261,Z1349,Z1349⟩,⟨Z2275,(R Z7072 u94 94),Z2275,Z2275⟩,⟨(R u124 Z3087 124),(R Z7759 u94 94),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z670,(R (R (R (R Z4741 u15 15) u78 78) u79 79) u106 106),Z670,Z670⟩,⟨Z1568,(R Z5668 u106 106),Z1568,Z1568⟩,⟨Z2428,Z7204,Z2428,Z2428⟩,Z3418⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3696,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1058 117),(R (R Z4943 u15 15) u79 79),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1914 117),Z6745,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2721 53),(R Z7428 u104 104),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z3898 u15 15) u79 79),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1209,(R (R Z5049 u15 15) u79 79),Z1209,Z1209⟩,⟨(R Z2131 u106 106),(R Z6940 u104 104),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u64 Z2874 64),Z7639,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨(R u4 Z548 4),Z4298,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1384,Z5332,Z1384,Z1384⟩,⟨Z2328,Z7100,Z2328,Z2328⟩,⟨Z3158,(R Z7834 u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u1 Z828 1),(R Z4782 u78 78),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u96 Z1649 96),(R Z5773 u106 106),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2459,(R Z7248 u94 94),Z2459,Z2459⟩,Z3472⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3735,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1100,(R (R Z4967 u15 15) u79 79),Z1100,Z1100⟩,⟨Z1969,Z6789,Z1969,Z1969⟩,⟨(R u117 Z2743 117),Z7470,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4061 u15 15) u79 79),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1242 57),Z5095,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2207,(R Z7003 u104 104),Z2207,Z2207⟩,⟨(R u57 Z2918 57),Z7683,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4418,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u124 Z1424 124),Z5411,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2357,(R Z7129 u94 94),Z2357,Z2357⟩,(R Z3261 u128 128)⟩,⟨⟨(R u114 Z905 114),(R Z4841 u78 78),(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R Z1736 u50 50),(R Z5989 u94 94),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2487,(R Z7279 u104 104),Z2487,Z2487⟩,Z3534⟩⟩,⟨⟨⟨Z175,Z3800,Z175,Z175⟩,⟨Z1129,(R (R Z5000 u15 15) u79 79),Z1129,Z1129⟩,⟨Z2001,(R (R Z6842 u94 94) u104 104),Z2001,Z2001⟩,⟨(R u117 Z2782 117),(R Z7516 u104 104),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4104 u15 15) u79 79),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1302,Z5185,Z1302,Z1302⟩,⟨Z2232,Z7048,Z2232,Z2232⟩,⟨(R u57 Z3011 57),(R (R Z7735 u94 94) u104 104),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z654,Z4607,Z654,Z654⟩,⟨(R Z1497 u94 94),Z5487,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z7159 u104 104),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,Z3353⟩,⟨⟨Z967,(R Z4881 u78 78),Z967,Z967⟩,⟨Z1814,Z6403,Z1814,Z1814⟩,⟨(R (R u114 (R Z2608 u113 113) 114) u122 122),(R Z7333 u94 94),(R (R u114 (R Z2608 u113 113) 114) u122 122),(R (R u114 (R Z2608 u113 113) 114) u122 122)⟩,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3591,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z976 4),(R Z4899 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1822 4),(R Z6493 u94 94),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2635,(R Z7343 u94 94),Z2635,Z2635⟩⟩,⟨⟨(R u65 Z202 65),Z3823,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1146,(R (R Z5005 u15 15) u79 79),Z1146,Z1146⟩,⟨Z2020,Z6852,Z2020,Z2020⟩,⟨(R u117 Z2787 117),(R Z7546 u104 104),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4113 u15 15) u79 79),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1317,Z5194,Z1317,Z1317⟩,⟨Z2237,Z7056,Z2237,Z2237⟩,⟨(R u124 (R u121 Z3026 121) 124),(R (R Z7742 u94 94) u104 104),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨Z659,Z4717,Z659,Z659⟩,⟨Z1507,Z5540,Z1507,Z1507⟩,⟨Z2402,Z7168,Z2402,Z2402⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3649,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1013 68),(R (R Z4928 u15 15) u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1871,(R Z6725 u104 104),Z1871,Z1871⟩,⟨(R u124 (R u114 Z2694 114) 124),(R Z7386 u104 104),(R u124 (R u114 Z2694 114) 124),(R u124 (R u114 Z2694 114) 124)⟩⟩,⟨⟨Z251,Z3876,Z251,Z251⟩,⟨Z1177,(R (R Z5028 u15 15) u79 79),Z1177,Z1177⟩,⟨Z2055,Z6897,Z2055,Z2055⟩,⟨(R u117 Z2835 117),(R Z7599 u104 104),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R Z514 u15 15),Z4197,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1367,Z5284,Z1367,Z1367⟩,⟨(R Z2290 u106 106),Z7078,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R u124 (R Z3101 u122 122) 124) u128 128),(R Z7784 u104 104),(R (R u124 (R Z3101 u122 122) 124) u128 128),(R (R u124 (R Z3101 u122 122) 124) u128 128)⟩⟩,⟨⟨Z677,(R (R (R Z4747 u15 15) u78 78) u79 79),Z677,Z677⟩,⟨(R u96 Z1584 96),Z5685,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2435,Z7218,Z2435,Z2435⟩,Z3427⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3718,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z4950 u15 15) u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1937,Z6764,Z1937,Z1937⟩,⟨(R u53 Z2726 53),(R Z7438 u104 104),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4035 u78 78),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u96 Z1216 96),Z5057,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2152,(R Z6961 u94 94),Z2152,Z2152⟩,⟨Z2882,(R Z7650 u94 94),Z2882,Z2882⟩⟩,⟨⟨(R u4 Z560 4),Z4334,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1391,Z5366,Z1391,Z1391⟩,⟨Z2346,Z7109,Z2346,Z2346⟩,(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨⟨(R u65 Z851 65),(R (R Z4803 u78 78) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z5800,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨Z2465,(R Z7253 u94 94),Z2465,Z2465⟩,Z3495⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3756,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1108,(R (R Z4972 u15 15) u79 79),Z1108,Z1108⟩,⟨(R Z1974 u104 104),(R Z6812 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u117 Z2751 117),(R Z7477 u104 104),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4078 u15 15) u79 79),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1271 121),Z5134,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2217,Z7017,Z2217,Z2217⟩,⟨(R u57 Z2929 57),(R Z7695 u94 94),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z609,Z4499,Z609,Z609⟩,⟨(R u124 (R u96 Z1438 96) 124),Z5429,(R u124 (R u96 Z1438 96) 124),(R u124 (R u96 Z1438 96) 124)⟩,⟨Z2362,(R Z7135 u94 94),Z2362,Z2362⟩,(R u64 Z3278 64)⟩,⟨⟨Z935,(R Z4854 u78 78),Z935,Z935⟩,⟨Z1782,(R Z6129 u94 94),Z1782,Z1782⟩,⟨(R (R Z2504 u104 104) u128 128),Z7294,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3596,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z984 4),(R (R Z4907 u15 15) u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1831 4),(R Z6537 u94 94),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2649,(R (R Z7356 u94 94) u104 104),Z2649,Z2649⟩⟩,⟨⟨(R u65 Z212 65),Z3833,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1157,(R (R Z5011 u15 15) u79 79),Z1157,Z1157⟩,⟨(R Z2025 u104 104),Z6866,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u53 Z2807 53),(R Z7572 u104 104),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z447,(R (R Z4118 u15 15) u79 79),Z447,Z447⟩,⟨(R Z1338 u122 122),Z5207,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2241,Z7064,Z2241,Z2241⟩,⟨(R u121 Z3036 121),(R Z7749 u94 94),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z663,(R (R (R Z4733 u15 15) u78 78) u79 79),Z663,Z663⟩,⟨Z1517,Z5562,Z1517,Z1517⟩,⟨Z2407,Z7185,Z2407,Z2407⟩,Z3382⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3683,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1027 53),(R (R Z4935 u15 15) u79 79),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1900 117),Z6735,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u124 Z2701 124),Z7400,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R Z275 u78 78),Z3880,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1181,(R (R Z5034 u15 15) u79 79),Z1181,Z1181⟩,⟨(R u57 Z2089 57),Z6910,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2845 117),(R Z7618 u104 104),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z535,Z4234,Z535,Z535⟩,⟨Z1373,Z5303,Z1373,Z1373⟩,⟨Z2318,Z7086,Z2318,Z2318⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7805 u104 104),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4752 u78 78),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1592,(R Z5757 u106 106),Z1592,Z1592⟩,⟨Z2444,(R Z7228 u94 94),Z2444,Z2444⟩,Z3445⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3725,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1087,(R (R Z4955 u15 15) u79 79),Z1087,Z1087⟩,⟨Z1944,Z6776,Z1944,Z1944⟩,⟨(R u53 Z2732 53),(R Z7448 u94 94),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z334,(R (R Z4052 u15 15) u79 79),Z334,Z334⟩,⟨(R u96 Z1222 96),Z5073,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2160,Z6978,Z2160,Z2160⟩,⟨(R Z2907 u128 128),Z7663,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z566 4),Z4362,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1396,Z5396,Z1396,Z1396⟩,⟨Z2350,Z7116,Z2350,Z2350⟩,(R u64 Z3218 64)⟩,⟨⟨Z885,(R Z4812 u78 78),Z885,Z885⟩,⟨(R u65 Z1692 65),Z5831,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u64 Z2470 64),Z7260,(R u64 Z2470 64),(R u64 Z2470 64)⟩,Z3501⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3787,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1121,(R (R Z4978 u15 15) u79 79),Z1121,Z1121⟩,⟨Z1984,(R Z6823 u104 104),Z1984,Z1984⟩,⟨(R u53 Z2756 53),(R Z7491 u94 94),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4085 u15 15) u79 79),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1279 121),(R Z5153 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2222,Z7028,Z2222,Z2222⟩,⟨(R u121 Z2940 121),(R Z7718 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4513 u106 106),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1470,(R Z5465 u106 106),Z1470,Z1470⟩,⟨Z2366,Z7142,Z2366,Z2366⟩,Z3331⟩,⟨⟨Z943,(R (R Z4864 u78 78) u106 106),Z943,Z943⟩,⟨Z1790,Z6248,Z1790,Z1790⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7303,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z990 4),(R (R Z4917 u15 15) u79 79),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1837 4),(R Z6553 u94 94),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2661 u113 113),(R Z7360 u94 94),(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨(R u65 Z219 65),Z3840,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1163,(R (R (R Z5016 u15 15) u79 79) u106 106),Z1163,Z1163⟩,⟨Z2029,Z6874,Z2029,Z2029⟩,⟨(R u53 Z2817 53),Z7579,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z462,Z4174,Z462,Z462⟩,⟨Z1344,Z5234,Z1344,Z1344⟩,⟨(R Z2267 u60 60),Z7069,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u121 Z3040 121),(R (R Z7755 u94 94) u104 104),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z667,(R (R (R Z4737 u15 15) u78 78) u79 79),Z667,Z667⟩,⟨Z1553,Z5586,Z1553,Z1553⟩,⟨Z2415,(R Z7196 u104 104),Z2415,Z2415⟩,Z3390⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3691,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1043 53),(R (R Z4940 u15 15) u79 79),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1909 117),Z6741,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u124 (R u114 Z2707 114) 124),Z7420,(R u124 (R u114 Z2707 114) 124),(R u124 (R u114 Z2707 114) 124)⟩⟩,⟨⟨(R Z280 u78 78),Z3884,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R Z1206 u32 32),(R (R Z5040 u15 15) u79 79),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u121 Z2125 121),Z6923,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2857,Z7627,Z2857,Z2857⟩⟩,⟨⟨(R Z544 u79 79),Z4249,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1377,Z5325,Z1377,Z1377⟩,⟨Z2322,Z7096,Z2322,Z2322⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7824,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4767 u78 78),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u96 Z1637 96),(R Z5767 u106 106),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2453 u79 79),(R Z7238 u94 94),(R Z2453 u79 79),(R Z2453 u79 79)⟩,Z3469⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3730,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1097,(R (R Z4962 u15 15) u79 79),Z1097,Z1097⟩,⟨Z1959,Z6784,Z1959,Z1959⟩,⟨(R u117 Z2739 117),Z7461,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4057 u15 15) u79 79),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1231,Z5086,Z1231,Z1231⟩,⟨Z2196,(R (R Z6995 u94 94) u104 104),Z2196,Z2196⟩,⟨(R (R Z2911 u104 104) u128 128),(R Z7675 u104 104),(R (R Z2911 u104 104) u128 128),(R (R Z2911 u104 104) u128 128)⟩⟩,⟨⟨(R u68 Z581 68),Z4394,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1420 u32 32) u60 60),Z5402,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2354,Z7124,Z2354,Z2354⟩,(R Z3258 u128 128)⟩,⟨⟨(R u114 Z899 114),(R Z4825 u78 78),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R Z1706 u113 113),Z5852,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R u64 Z2474 64),(R Z7272 u104 104),(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3527⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3793,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1126 u94 94),(R (R Z4995 u15 15) u79 79),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1992,(R Z6833 u104 104),Z1992,Z1992⟩,⟨(R u53 Z2763 53),(R Z7506 u104 104),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4094 u15 15) u79 79),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1299,Z5174,Z1299,Z1299⟩,⟨Z2226,Z7042,Z2226,Z2226⟩,⟨(R u57 Z2953 57),Z7727,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4574 u106 106),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1485,Z5479,Z1485,Z1485⟩,⟨Z2377,(R Z7152 u104 104),Z2377,Z2377⟩,Z3341⟩,⟨⟨Z961,(R Z4872 u78 78),Z961,Z961⟩,⟨Z1805,Z6304,Z1805,Z1805⟩,⟨(R u114 Z2602 114),(R Z7322 u94 94),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3642,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1006 68),(R (R Z4922 u15 15) u79 79),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1854 68),Z6716,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2673,Z7379,Z2673,Z2673⟩⟩,⟨⟨Z237,Z3868,Z237,Z237⟩,⟨Z1169,(R (R Z5021 u15 15) u79 79),Z1169,Z1169⟩,⟨Z2038,Z6888,Z2038,Z2038⟩,⟨(R u53 Z2821 53),(R Z7590 u94 94),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z490 u106 106),Z4186,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1351,Z5263,Z1351,Z1351⟩,⟨(R u124 Z2276 124),Z7073,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3088 124),(R Z7760 u94 94),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z671,(R (R (R Z4742 u15 15) u78 78) u79 79),Z671,Z671⟩,⟨Z1571,(R Z5670 u106 106),Z1571,Z1571⟩,⟨Z2429,(R Z7205 u94 94),Z2429,Z2429⟩,Z3420⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3707,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1059 117),(R (R Z4944 u15 15) u79 79),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1917 117),(R Z6754 u94 94),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2722 53),Z7430,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z306 u15 15),Z3970,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u96 Z1210 96),(R (R Z5050 u15 15) u79 79),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2140,Z6942,Z2140,Z2140⟩,⟨(R u64 Z2876 64),(R Z7643 u94 94),(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u4 Z551 4),Z4314,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1387,Z5333,Z1387,Z1387⟩,⟨Z2334,Z7103,Z2334,Z2334⟩,⟨(R u64 Z3172 64),(R Z7837 u104 104),(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4792 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z5784 u106 106),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R u64 Z2460 64),(R Z7249 u94 94),(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3475⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3737,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1101,(R (R Z4968 u15 15) u79 79),Z1101,Z1101⟩,⟨Z1970,Z6790,Z1970,Z1970⟩,⟨(R u117 Z2744 117),Z7471,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4064 u15 15) u79 79),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 Z1248 57),Z5108,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2210,Z7005,Z2210,Z2210⟩,⟨(R u57 Z2920 57),Z7685,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4476 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u124 (R u96 Z1427 96) 124),Z5413,(R u124 (R u96 Z1427 96) 124),(R u124 (R u96 Z1427 96) 124)⟩,⟨Z2358,(R (R Z7131 u94 94) u104 104),Z2358,Z2358⟩,Z3263⟩,⟨⟨(R u114 Z908 114),(R Z4842 u78 78),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u114 Z1744 114),Z6016,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2493,(R Z7280 u104 104),Z2493,Z2493⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3801,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1132,(R (R Z5001 u15 15) u79 79),Z1132,Z1132⟩,⟨Z2003,(R Z6843 u94 94),Z2003,Z2003⟩,⟨(R u117 Z2783 117),(R Z7522 u94 94),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4105 u15 15) u79 79),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1305,Z5186,Z1305,Z1305⟩,⟨Z2233,Z7049,Z2233,Z2233⟩,⟨(R u57 Z3012 57),(R Z7736 u94 94),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z655,Z4634,Z655,Z655⟩,⟨(R Z1498 u94 94),Z5492,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2397 u78 78) u106 106),(R Z7160 u104 104),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,Z3355⟩,⟨⟨Z968,(R Z4885 u78 78),Z968,Z968⟩,⟨Z1815,(R Z6409 u94 94),Z1815,Z1815⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),Z7334,(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,Z3583⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26220 ok26220)
