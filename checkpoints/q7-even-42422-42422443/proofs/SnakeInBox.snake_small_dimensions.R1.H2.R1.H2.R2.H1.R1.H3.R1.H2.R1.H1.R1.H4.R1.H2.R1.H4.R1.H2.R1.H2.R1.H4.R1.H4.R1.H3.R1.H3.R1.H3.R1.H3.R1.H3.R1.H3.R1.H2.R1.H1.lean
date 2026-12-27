import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s32543 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3359023) (lf 8191201127926667378710) (lf 90119)) (node (lf 774711505958748292) (lf 138547525812314) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 7047028807) (lf 1116988373153251374) (lf 7047028807) (lf 7047028807)) (node (lf 1013431976714698912) (lf 9298167937122211463254) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 5033271307) (lf 3490139) (lf 8117540257918819696672) (lf 5033271307)) (node (lf 103915460059277) (lf 117653515960348) (lf 103915460059277) (lf 103915460059277)) (node (lf 122609573945547) (lf 1135024762163740724) (lf 122609573945547) (lf 122609573945547)) (node (lf 2072813) (lf 1044936275599843384) (lf 2072813) (lf 2072813))) (node (node (lf 12013707411) (lf 123154362794012) (lf 8560289152679581302844) (lf 12013707411)) (node (lf 29140480991253) (lf 1135030259721961500) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311441748119) (lf 9372080996614564446262) (lf 119311441748119) (lf 119311441748119)) (node (lf 2072821) (lf 8117396131735627300876) (lf 2072821) (lf 2072821))) (node (node (lf 33537319477275) (lf 100064484294710) (lf 33537319477275) (lf 33537319477275)) (node (lf 68723570860061) (lf 963864884297777196) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555767837) (lf 1135019264605634636) (lf 53332555767837) (lf 53332555767837)) (node (lf 1148555360443678942) (lf 7674566191972782178324) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1335435) (lf 3424567) (lf 6789122479731647971354) (lf 1335435)) (node (lf 8486322021408760414342) (lf 1117019160351539302) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5302231115) (lf 9298194936729743179822) (lf 5302231115) (lf 5302231115)) (node (lf 108203214782563297027211302) (lf 1144050653250650202) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 42334217805837) (lf 3539307) (lf 8117396146029278461990) (lf 42334217805837)) (node (lf 1433647) (lf 1144014369366392860) (lf 1433647) (lf 1433647)) (node (lf 5436465229) (lf 1144052852273938484) (lf 5436465229) (lf 5436465229)) (node (lf 7449731119) (lf 5682263784414951669772) (lf 7449731119) (lf 7449731119))) (node (node (lf 47832447000599) (lf 837764092583575559) (lf 8560289163674697580624) (lf 47832447000599)) (node (lf 34638307680295) (lf 837764092583641132) (lf 34638307680295) (lf 34638307680295)) (node (lf 9076798002144061472918) (lf 9298086856935755857978) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114783975) (lf 8560280119092047478796) (lf 17114783975) (lf 17114783975))) (node (node (lf 51131384569877) (lf 1135009369605242938) (lf 51131384569877) (lf 51131384569877)) (node (lf 1432213954964668462) (lf 9298194935630231552044) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 53332690034775) (lf 1144027563506171982) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162371) (lf 6936804515414115024916) (lf 3162371) (lf 3162371)))) (node (node (node (lf 188423) (lf 3195205) (lf 8191201130125690634266) (lf 188423)) (node (lf 11879653541) (lf 783720896249823260) (lf 11879653541) (lf 11879653541)) (node (lf 100344237589254090412032012) (lf 927843783054671924) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136904835915977) (lf 999876089734742028) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13892722831) (lf 3473785) (lf 8117450194722365145136) (lf 13892722831)) (node (lf 96218744414351) (lf 1035940071326973980) (lf 96218744414351) (lf 96218744414351)) (node (lf 1008921229322190992) (lf 9371864823832450269238) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 663601) (lf 8117243009348296425484) (lf 663601) (lf 663601))) (node (node (lf 3825410071) (lf 1135001673158066220) (lf 3825410071) (lf 3825410071)) (node (lf 66524279136309) (lf 8264961094718503436332) (lf 66524279136309) (lf 66524279136309)) (node (lf 136904298930391) (lf 1035930175722438714) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905775456473) (lf 8117396132835138928654) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 999887088542466190) (lf 1135020364117164039) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 13624729795) (lf 6863008546213539004462) (lf 13624729795) (lf 13624729795)) (node (lf 140202699579599) (lf 9371981930616901648462) (lf 140202699579599) (lf 140202699579599)) (node (lf 3211535) (lf 8117459186528457113620) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1253511) (lf 3391829) (lf 8191183119025716002848) (lf 1253511)) (node (lf 11745452195) (lf 837765192095219740) (lf 11745452195) (lf 11745452195)) (node (lf 8707854109071898132676) (lf 963883575726948404) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056429) (lf 1130524463084568602) (lf 2056429) (lf 2056429))) (node (node (lf 9731956877) (lf 3244417) (lf 999900278654746680) (lf 9731956877)) (node (lf 11879686289) (lf 136347495596060) (lf 11879686289) (lf 11879686289)) (node (lf 102762974708232082422267924) (lf 9298122883533751631926) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2007219) (lf 6936696424625011425292) (lf 2007219) (lf 2007219))) (node (node (lf 14563942553) (lf 9060384820) (lf 14563942553) (lf 14563942553)) (node (lf 94905178124558541550600218) (lf 7896125292435443646508) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104576584825608357357895706) (lf 8486430127586663841868) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007675) (lf 5903651739295679725588) (lf 1007675) (lf 1007675))) (node (node (lf 1843361) (lf 117656804606038) (lf 1843361) (lf 1843361)) (node (lf 118210990497987) (lf 7600977388355065577518) (lf 118210990497987) (lf 118210990497987)) (node (lf 6510288929) (lf 1117015860944044116) (lf 6510288929) (lf 6510288929)) (node (lf 3178785) (lf 8560009908611962896406) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 548875) (lf 3211569) (lf 8191237156723686408214) (lf 548875)) (node (lf 56628540203047) (lf 139647037456474) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047159881) (lf 8265105211006091182126) (lf 7047159881) (lf 7047159881)) (node (lf 811075) (lf 9371981935014948159574) (lf 811075) (lf 811075))) (node (node (lf 10403029131) (lf 3514795) (lf 7674638258362913259556) (lf 10403029131)) (node (lf 130304812916909) (lf 136347495333916) (lf 130304812916909) (lf 130304812916909)) (node (lf 131405666967695) (lf 136347495645236) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980484269) (lf 122052435230782) (lf 16980484269) (lf 16980484269))) (node (node (lf 14161207443) (lf 136348502523932) (lf 972891874627551294) (lf 14161207443)) (node (lf 33538661720085) (lf 1144040757645852700) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441649815) (lf 918836584605384762) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147479) (lf 8117414146134136815628) (lf 8121147479) (lf 8121147479))) (node (node (lf 51129237069845) (lf 1135007169977434117) (lf 51129237069845) (lf 51129237069845)) (node (lf 68723570745373) (lf 9298122878036193493036) (lf 68723570745373) (lf 68723570745373)) (node (lf 68725718556749) (lf 9371954907919625748556) (lf 68725718556749) (lf 68725718556749)) (node (lf 1148555360443678942) (lf 8560009907512451268628) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1597603) (lf 3309881) (lf 7969714100451206758426) (lf 1597603)) (node (lf 3288670247) (lf 1144040758115811430) (lf 3288670247) (lf 3288670247)) (node (lf 99739700883462732043010058) (lf 9372080992216517935150) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1108016365787996358) (lf 9371981940512506298464) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 774698310208405636) (lf 3482023) (lf 972868784883220518) (lf 774698310208405636)) (node (lf 25841409253391) (lf 963872580610506780) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436448841) (lf 7896044233139708969014) (lf 5436448841) (lf 5436448841)) (node (lf 17114718415) (lf 6493920523659648335884) (lf 17114718415) (lf 17114718415))) (node (node (lf 118207768879251) (lf 94564040146949) (lf 118207768879251) (lf 118207768879251)) (node (lf 93696104730989123407855638) (lf 94564040212524) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106603593) (lf 1008908577555513402) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577781943) (lf 7305577264003856629774) (lf 16577781943) (lf 16577781943))) (node (node (lf 85837127663781805736230924) (lf 112155823800325) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12416589985) (lf 9372080991117006307372) (lf 12416589985) (lf 12416589985)) (node (lf 69825498701911) (lf 9298122896727891165262) (lf 69825498701911) (lf 69825498701911)) (node (lf 3416479) (lf 8191183112428646236180) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1237127) (lf 3293511) (lf 8191345245313766752282) (lf 1237127)) (node (lf 15637815465) (lf 918828887084204060) (lf 15637815465) (lf 15637815465)) (node (lf 121510062301387) (lf 1008908577555300404) (lf 121510062301387) (lf 121510062301387)) (node (lf 1117020816129196200) (lf 792714904921833492) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 7600842263877932630150) (lf 3416479) (lf 8560181059691454447664) (lf 7600842263877932630150)) (node (lf 8781442908838841073806) (lf 113255335444508) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5839167571) (lf 9150512902146787754038) (lf 5839167571) (lf 5839167571)) (node (lf 958515) (lf 6125012663782550487052) (lf 958515) (lf 958515))) (node (node (lf 5972893717) (lf 1008901983103090734) (lf 5972893717) (lf 5972893717)) (node (lf 12416639145) (lf 9371765739143089799212) (lf 12416639145) (lf 12416639145)) (node (lf 136904298930377) (lf 8486511182484352008250) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905641238713) (lf 8117504219226196017166) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 122056126677134) (lf 117656670355540) (lf 122056126677134) (lf 122056126677134)) (node (lf 97926090784102505085681668) (lf 9297978763947629002798) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1144037465621446862) (lf 117653784674388) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3326223) (lf 8191291198819703324692) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1253509) (lf 3539285) (lf 8191201133424225517600) (lf 1253509)) (node (lf 12550758539) (lf 963865983540641820) (lf 12550758539) (lf 12550758539)) (node (lf 8707854107422429315212) (lf 1117005965339246644) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958091) (lf 972865487086747680) (lf 1958091) (lf 1958091))) (node (node (lf 10805715085) (lf 94566925828124) (lf 8560289150480558047288) (lf 10805715085)) (node (lf 3959857203) (lf 1008923970718318620) (lf 3959857203) (lf 3959857203)) (node (lf 52232775721031) (lf 1116992771199811638) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056403) (lf 8117288045344570212364) (lf 2056403) (lf 2056403))) (node (node (lf 32437539397651) (lf 123151745187845) (lf 32437539397651) (lf 32437539397651)) (node (lf 103916399583387) (lf 9298077842039919706156) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332555817045) (lf 112156226519116) (lf 53332555817045) (lf 53332555817045)) (node (lf 2072701) (lf 6936669407425293664276) (lf 2072701) (lf 2072701))) (node (node (lf 11208532131) (lf 1117010363385823239) (lf 11208532131) (lf 11208532131)) (node (lf 118211393151171) (lf 9150503890549486485550) (lf 118211393151171) (lf 118211393151171)) (node (lf 123710025212113) (lf 1135033558256894036) (lf 123710025212113) (lf 123710025212113)) (node (lf 3293473) (lf 8117315072439892623382) (lf 3293473) (lf 3293473))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375413) (lf 8191291199919214952470) (lf 77978150488493595035746308)) (node (lf 127005338443943) (lf 1117015860944044039) (lf 127005338443943) (lf 127005338443943)) (node (lf 15638012103) (lf 1008901980485795886) (lf 15638012103) (lf 15638012103)) (node (lf 15637979301) (lf 1035951066443415642) (lf 15637979301) (lf 15637979301))) (node (node (lf 11476787339) (lf 3457383) (lf 8117414159328276348964) (lf 11476787339)) (node (lf 130303739076749) (lf 927841584031383580) (lf 130303739076749) (lf 130303739076749)) (node (lf 131405532684431) (lf 1117015860944044084) (lf 131405532684431) (lf 131405532684431)) (node (lf 1040495) (lf 999917871176597592) (lf 1040495) (lf 1040495))) (node (node (lf 29139004497941) (lf 139646432673797) (lf 1044956066809086014) (lf 29139004497941)) (node (lf 93091568025198314593337364) (lf 783720896652492844) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 118211661586583) (lf 9298077849736501100602) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523800631) (lf 1044912086343729164) (lf 8523800631) (lf 8523800631))) (node (node (lf 18143888187405) (lf 1144014369836744758) (lf 18143888187405) (lf 18143888187405)) (node (lf 16980091053) (lf 1116987273641672748) (lf 16980091053) (lf 16980091053)) (node (lf 139103322218701) (lf 9372062994310682837068) (lf 139103322218701) (lf 139103322218701)) (node (lf 1040505) (lf 6494001592850987663380) (lf 1040505) (lf 1040505)))) (node (node (node (lf 303109) (lf 3473723) (lf 8117315074638915878938) (lf 303109)) (node (lf 3825541157) (lf 1135043453861691399) (lf 3825541157) (lf 3825541157)) (node (lf 13893198019) (lf 100061195714612) (lf 13893198019) (lf 13893198019)) (node (lf 1108016365720617126) (lf 9298276032309361573990) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 918828891648401540) (lf 3391859) (lf 8117504232420335550502) (lf 918828891648401540)) (node (lf 91277957880799342247591950) (lf 1116994970222805020) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 114912858316945) (lf 9150422830154240180278) (lf 114912858316945) (lf 114912858316945)) (node (lf 909417) (lf 7305577262904345001996) (lf 909417) (lf 909417))) (node (node (lf 12282159251) (lf 1008900880973791239) (lf 12282159251) (lf 12282159251)) (node (lf 135802102669463) (lf 1135001672419278892) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287332425) (lf 1144016568389894202) (lf 53332287332425) (lf 53332287332425)) (node (lf 8121147449) (lf 8191029986742780477454) (lf 8121147449) (lf 8121147449))) (node (node (lf 10805764239) (lf 1135019264605519877) (lf 10805764239) (lf 10805764239)) (node (lf 12617908384) (lf 95663149187118) (lf 12617908384) (lf 12617908384)) (node (lf 69825364451407) (lf 1117005965339344974) (lf 69825364451407) (lf 69825364451407)) (node (lf 3383707) (lf 8117414150532183326740) (lf 3383707) (lf 3383707)))) (node (node (node (lf 139271) (lf 3440973) (lf 6494001599448057430048) (lf 139271)) (node (lf 3020251171) (lf 94564040146972) (lf 3020251171) (lf 3020251171)) (node (lf 121510062301381) (lf 1144016568389681204) (lf 121510062301381) (lf 121510062301381)) (node (lf 909411) (lf 1130506870495608852) (lf 909411) (lf 909411))) (node (node (lf 3288473615) (lf 3539325) (lf 8117540266714912718896) (lf 3288473615)) (node (lf 1450033) (lf 1035941170838618140) (lf 1450033) (lf 1450033)) (node (lf 5839151123) (lf 100061598613558) (lf 5839151123) (lf 5839151123)) (node (lf 1007667) (lf 693631312589963276) (lf 1007667) (lf 1007667))) (node (node (lf 10268893333) (lf 1135002772669693998) (lf 10268893333) (lf 10268893333)) (node (lf 136901614297241) (lf 7896044227642150830124) (lf 136901614297241) (lf 136901614297241)) (node (lf 1117015867454570648) (lf 9150620990736868098106) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1121531563521933496) (lf 5903633724897170210836) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10625756950164750401552) (lf 126450682986501) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 13758931139) (lf 837765193840148526) (lf 13758931139) (lf 13758931139)) (node (lf 53332690018337) (lf 1135024762163740756) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211543) (lf 8560280123490093989908) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1384593) (lf 3473751) (lf 1044923081460006944) (lf 1384593)) (node (lf 33538393350157) (lf 1116988373152940060) (lf 33538393350157) (lf 33538393350157)) (node (lf 52232238784583) (lf 6040485940) (lf 52232238784583) (lf 52232238784583)) (node (lf 1126030764565676202) (lf 846773493613166640) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 14027071633) (lf 9060122652) (lf 999902477678002236) (lf 14027071633)) (node (lf 12550856883) (lf 1144031961552699420) (lf 12550856883) (lf 12550856883)) (node (lf 48934106488855) (lf 9150593966940080570422) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007157) (lf 8117315066942334484492) (lf 2007157) (lf 2007157))) (node (node (lf 50031738724379) (lf 136347495333893) (lf 50031738724379) (lf 50031738724379)) (node (lf 9224218816401005428890) (lf 9371873825534146887724) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 51133398294605) (lf 1144026463994544204) (lf 51133398294605) (lf 51133398294605)) (node (lf 139104127525053) (lf 8117261028144852451348) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 801734203301724323) (lf 1144031961552699397) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 7896134315035445444742) (lf 8265069182209072152622) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 123710025113761) (lf 1144052852273938516) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227943) (lf 8191147084731138834454) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1597573) (lf 3506485) (lf 8560280124589605617686) (lf 1597573)) (node (lf 127005875298467) (lf 1135030260460388448) (lf 127005875298467) (lf 127005875298467)) (node (lf 14564335817) (lf 9150593962542034059310) (lf 14564335817) (lf 14564335817)) (node (lf 134155989450916) (lf 1117019159478976602) (lf 134155989450916) (lf 134155989450916))) (node (node (lf 7453250302387237781643) (lf 3391851) (lf 7305703377987562766374) (lf 7453250302387237781643)) (node (lf 8707655931444491223180) (lf 1008906378532012060) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781650092566125297806) (lf 1135033558256894004) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449927759) (lf 5903597691702104670220) (lf 7449927759) (lf 7449927759))) (node (node (lf 83572884127876) (lf 94566925893676) (lf 8117540284307098763344) (lf 83572884127876)) (node (lf 34638441930791) (lf 8486285994806401679404) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798002144061571270) (lf 927843783860142138) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114800375) (lf 8191291194421656813580) (lf 17114800375) (lf 17114800375))) (node (node (lf 51129505521677) (lf 102263507550266) (lf 51129505521677) (lf 51129505521677)) (node (lf 69823216705583) (lf 9150593961442522431532) (lf 69823216705583) (lf 69823216705583)) (node (lf 138553499295948) (lf 1008919572671791182) (lf 138553499295948) (lf 138553499295948)) (node (lf 8389599329) (lf 7674638249566820237332) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 1351813) (lf 3244351) (lf 8117396139432208695322) (lf 1351813)) (node (lf 11342766245) (lf 1144050653854679160) (lf 11342766245) (lf 11342766245)) (node (lf 42336231399437) (lf 1035927976698888244) (lf 42336231399437) (lf 42336231399437)) (node (lf 7047274537) (lf 666609717308719116) (lf 7047274537) (lf 7047274537))) (node (node (lf 9961593089371192508422) (lf 3539315) (lf 990888681219276848) (lf 9961593089371192508422)) (node (lf 97318524510351) (lf 112155823800348) (lf 97318524510351) (lf 97318524510351)) (node (lf 123709085556881) (lf 918834385179476022) (lf 123709085556881) (lf 123709085556881)) (node (lf 7315726417) (lf 8191020978444014092300) (lf 7315726417) (lf 7315726417))) (node (node (lf 7896026202252887867526) (lf 1116987273641295879) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076626847213796245654) (lf 7600878308063751618604) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103971162662587912732344344) (lf 9150548933142830039098) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8121032793) (lf 8117315068041846112270) (lf 8121032793) (lf 8121032793))) (node (node (lf 14966546583) (lf 113258623828046) (lf 14966546583) (lf 14966546583)) (node (lf 4765294659) (lf 1035923578652360750) (lf 4765294659) (lf 4765294659)) (node (lf 15101321431) (lf 9298167932724164952142) (lf 15101321431) (lf 15101321431)) (node (lf 3293449) (lf 972858889278570516) (lf 3293449) (lf 3293449)))) (node (node (node (lf 204817) (lf 3440975) (lf 7674638256163890004000) (lf 204817)) (node (lf 3959775243) (lf 1135001672419213340) (lf 3959775243) (lf 3959775243)) (node (lf 130306155323533) (lf 112156226453556) (lf 130306155323533) (lf 130306155323533)) (node (lf 811051) (lf 999880487781253140) (lf 811051) (lf 811051))) (node (node (lf 5435957261) (lf 3441023) (lf 846777889176649784) (lf 5435957261)) (node (lf 11879702701) (lf 117653516222492) (lf 11879702701) (lf 11879702701)) (node (lf 51132995510293) (lf 963870381855916086) (lf 51132995510293) (lf 51132995510293)) (node (lf 111830139851395718072385586) (lf 8559982881516640485388) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805780629) (lf 102258474123269) (lf 10805780629) (lf 10805780629)) (node (lf 1531963) (lf 9150422824656682041388) (lf 1531963) (lf 1531963)) (node (lf 51133398278219) (lf 9372062984415078187066) (lf 51133398278219) (lf 51133398278219)) (node (lf 1121530463204868280) (lf 7969669061156398088212) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1319065) (lf 138546787287045) (lf 1319065) (lf 1319065)) (node (lf 47834058006599) (lf 8486340039101441851438) (lf 47834058006599) (lf 47834058006599)) (node (lf 6510321745) (lf 136347495645268) (lf 6510321745) (lf 6510321745)) (node (lf 3375389) (lf 6789122477532624715798) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1646761) (lf 3359067) (lf 7969930276531855818784) (lf 1646761)) (node (lf 90673421238057828838834188) (lf 102258474123292) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 52232104501263) (lf 139646433132596) (lf 52232104501263) (lf 52232104501263)) (node (lf 892973) (lf 101161714040888) (lf 892973) (lf 892973))) (node (node (lf 1812111379) (lf 5637373957) (lf 8560226102284798001212) (lf 1812111379)) (node (lf 12550824083) (lf 138546787336220) (lf 12550824083) (lf 12550824083)) (node (lf 103367511405016791359471638) (lf 9298194941127789690934) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8389566517) (lf 7674638245168773726220) (lf 8389566517) (lf 8389566517))) (node (node (lf 12550627467) (lf 139646432870405) (lf 12550627467) (lf 12550627467)) (node (lf 33539064504349) (lf 1035922479140995116) (lf 33539064504349) (lf 33539064504349)) (node (lf 51133398229021) (lf 9371909871923351961676) (lf 51133398229021) (lf 51133398229021)) (node (lf 1139548160517701820) (lf 6493974571253223391252) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 88253503491431971867082756) (lf 126450683035653) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486466157489704943750) (lf 9371873826633658515502) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 123709622460577) (lf 1135024762163773526) (lf 123709622460577) (lf 123709622460577)) (node (lf 3440941) (lf 8117396137233185439766) (lf 3440941) (lf 3440941)))))) (node (node (node (node (node (lf 286727) (lf 3408175) (lf 936831191234363414) (lf 286727)) (node (lf 1368103) (lf 139646433181701) (lf 1368103) (lf 1368103)) (node (lf 5973286981) (lf 1135002771931168814) (lf 5973286981) (lf 5973286981)) (node (lf 1013431976446263456) (lf 9371954913417183887446) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1812062219) (lf 3539291) (lf 8191327234213792120864) (lf 1812062219)) (node (lf 103915728511141) (lf 6040223772) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912858267791) (lf 1144031961552699444) (lf 114912858267791) (lf 114912858267791)) (node (lf 1941709) (lf 138001326260284) (lf 1941709) (lf 1941709))) (node (node (lf 14161191059) (lf 126450682527749) (lf 990899676335603774) (lf 14161191059)) (node (lf 33538930286629) (lf 1144037459110920220) (lf 33538930286629) (lf 33538930286629)) (node (lf 122610110881991) (lf 7600977394952135344186) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023543) (lf 8191183108030599725068) (lf 2023543) (lf 2023543))) (node (node (lf 51129505521691) (lf 1008906381149601846) (lf 51129505521691) (lf 51129505521691)) (node (lf 33538661785629) (lf 8265105209906579554348) (lf 33538661785629) (lf 33538661785629)) (node (lf 68725987057741) (lf 1144026463994593356) (lf 68725987057741) (lf 68725987057741)) (node (lf 140204511772910) (lf 7969714097152671875092) (lf 140204511772910) (lf 140204511772910)))) (node (node (node (lf 1597579) (lf 3522871) (lf 6936696432321592819738) (lf 1597579)) (node (lf 8486322024707362447494) (lf 1135033558256893957) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 6107537483) (lf 9371981913024715604014) (lf 6107537483) (lf 6107537483)) (node (lf 131407277777063) (lf 1144052852273938522) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 80999653353768227677749252) (lf 3285391) (lf 846767993571999782) (lf 80999653353768227677749252)) (node (lf 34637904994343) (lf 918836583665713180) (lf 34637904994343) (lf 34637904994343)) (node (lf 5436465225) (lf 7527109351664846848054) (lf 5436465225) (lf 5436465225)) (node (lf 17114718439) (lf 5903624713299868942348) (lf 17114718439) (lf 17114718439))) (node (node (lf 10256632912558071889926) (lf 918828887084204039) (lf 8191345279398627213400) (lf 10256632912558071889926)) (node (lf 34638307680279) (lf 918828887084269612) (lf 34638307680279) (lf 34638307680279)) (node (lf 9076798001593970114710) (lf 9371873833230728282170) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783959) (lf 8560289126291302236172) (lf 17114783959) (lf 17114783959))) (node (node (lf 51131384569869) (lf 1135009369739460666) (lf 51131384569869) (lf 51131384569869)) (node (lf 12685090993) (lf 9371981911925203976236) (lf 12685090993) (lf 12685090993)) (node (lf 53332690034767) (lf 963883575995449422) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227907) (lf 828743699457835028) (lf 3227907) (lf 3227907)))) (node (node (node (lf 319495) (lf 3342661) (lf 990876586591371290) (lf 319495)) (node (lf 12416524453) (lf 94561490010140) (lf 12416524453) (lf 12416524453)) (node (lf 100344827939109294114947084) (lf 102260219002932) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136904835915945) (lf 675621314609987604) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 113811198713999) (lf 3187075) (lf 8560172052492199690288) (lf 113811198713999)) (node (lf 131403384938639) (lf 1117004865827602460) (lf 131403384938639) (lf 131403384938639)) (node (lf 1008921229322158224) (lf 927841584434233398) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 13577299093589848621104) (lf 8191029985643268849676) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 5972893719) (lf 1144008872278605868) (lf 5972893719) (lf 5972893719)) (node (lf 11511025036863824265240) (lf 8486322023603420708908) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 123709622509721) (lf 1116994970223067194) (lf 123709622509721) (lf 123709622509721)) (node (lf 136905775456441) (lf 8117414147233648443406) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 122056529363094) (lf 1135020364855738446) (lf 122056529363094) (lf 122056529363094)) (node (lf 14161600707) (lf 819750795330633774) (lf 14161600707) (lf 14161600707)) (node (lf 14967038159) (lf 9298276019115222040654) (lf 14967038159) (lf 14967038159)) (node (lf 3244303) (lf 8191246162823429537812) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1384583) (lf 3424597) (lf 8560118000500578123808) (lf 1384583)) (node (lf 12550791339) (lf 918829986595848220) (lf 12550791339) (lf 12550791339)) (node (lf 8117504253868195217548) (lf 113255738097716) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941707) (lf 828750299010629664) (lf 1941707) (lf 1941707))) (node (node (lf 10805715087) (lf 138547525812229) (lf 8117504242315940200504) (lf 10805715087)) (node (lf 797232803100295312) (lf 138546787287068) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 102762974726246480931749908) (lf 9371909859828724056118) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056439) (lf 720652910354235404) (lf 2056439) (lf 2056439))) (node (node (lf 14564139161) (lf 6040223749) (lf 14564139161) (lf 14564139161)) (node (lf 94905178115550791936065562) (lf 918828888023990316) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 104576584816600607743361050) (lf 9298086866831360507980) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2072827) (lf 6125012668180596998164) (lf 2072827) (lf 2072827))) (node (node (lf 15100813465) (lf 1008923973335646294) (lf 15100813465) (lf 15100813465)) (node (lf 118211393167559) (lf 918829987132964910) (lf 118211393167559) (lf 118211393167559)) (node (lf 6510223393) (lf 1135030259721961556) (lf 6510223393) (lf 6510223393)) (node (lf 3211553) (lf 8191093041535610290198) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 286739) (lf 3244337) (lf 7969885235038023893014) (lf 286739)) (node (lf 88858040197222780681601030) (lf 1035951066443415557) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13490512069) (lf 9150548926545760272430) (lf 13490512069) (lf 13490512069)) (node (lf 811043) (lf 9298276023513268551766) (lf 811043) (lf 811043))) (node (node (lf 11476770955) (lf 3359079) (lf 8117360116132747804708) (lf 11476770955)) (node (lf 130304007577741) (lf 138546787024924) (lf 130304007577741) (lf 130304007577741)) (node (lf 113813078204559) (lf 138546787336244) (lf 113813078204559) (lf 113813078204559)) (node (lf 15906480301) (lf 990906273875329104) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013756563) (lf 138546786828293) (lf 990906273405468734) (lf 12013756563)) (node (lf 64324987297813) (lf 1135043453861691420) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804250415255) (lf 8265060181606887161914) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121147447) (lf 8191201122429109239820) (lf 8121147447) (lf 8121147447))) (node (node (lf 33537051025421) (lf 1135007170581987382) (lf 33537051025421) (lf 33537051025421)) (node (lf 12685107373) (lf 9371909854331165917228) (lf 12685107373) (lf 12685107373)) (node (lf 51132995575837) (lf 9298194953222417596492) (lf 51132995575837) (lf 51132995575837)) (node (lf 8523849849) (lf 738671706910261268) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 7158066364012550996100) (lf 3359035) (lf 8117288053041151606810) (lf 7158066364012550996100)) (node (lf 3825541159) (lf 1144040758250029158) (lf 3825541159) (lf 3825541159)) (node (lf 13893214411) (lf 837769590141796404) (lf 13893214411) (lf 13893214411)) (node (lf 1108016365787996326) (lf 9298276029010826690656) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 918813498284261508) (lf 3506545) (lf 990883183661137958) (lf 918813498284261508)) (node (lf 34637770743823) (lf 102260621656092) (lf 34637770743823) (lf 34637770743823)) (node (lf 6510223437) (lf 837769592289312822) (lf 6510223437) (lf 6510223437)) (node (lf 17114718383) (lf 6789068428839538032652) (lf 17114718383) (lf 17114718383))) (node (node (lf 12282175639) (lf 94566926204972) (lf 12282175639) (lf 12282175639)) (node (lf 93696104730988573316399126) (lf 1008900880973856812) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 66526426882133) (lf 1035930175722389562) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577650871) (lf 8117234003248553295886) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805797015) (lf 112159246417996) (lf 10805797015) (lf 10805797015)) (node (lf 103366442483872) (lf 837765192095268910) (lf 103366442483872) (lf 103366442483872)) (node (lf 69825498701903) (lf 9371909873022863589454) (lf 69825498701903) (lf 69825498701903)) (node (lf 3482023) (lf 8560117993903508357140) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1368199) (lf 3342663) (lf 8560280126788628873242) (lf 1368199)) (node (lf 15637881001) (lf 927836086473162780) (lf 15637881001) (lf 15637881001)) (node (lf 114912724082829) (lf 1035930175722176564) (lf 114912724082829) (lf 114912724082829)) (node (lf 893027) (lf 828743701940862996) (lf 893027) (lf 893027))) (node (node (lf 1187857) (lf 3441021) (lf 8117504237917893689392) (lf 1187857)) (node (lf 1071953480082866318) (lf 963883575726948380) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 6107603027) (lf 9298086854736732602422) (lf 6107603027) (lf 6107603027)) (node (lf 974947) (lf 6493947545257412608012) (lf 974947) (lf 974947))) (node (node (lf 3825475609) (lf 1035923578652311559) (lf 3825475609) (lf 3825475609)) (node (lf 12416639129) (lf 7527109346167288709164) (lf 12416639129) (lf 12416639129)) (node (lf 136904298930329) (lf 9150593969139103825978) (lf 136904298930329) (lf 136904298930329)) (node (lf 136905641107641) (lf 8560226076996030562318) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1318945) (lf 6040485893) (lf 1318945) (lf 1318945)) (node (lf 11953832472922519257092) (lf 9371765740242601426990) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1843297) (lf 1008923970718318676) (lf 1843297) (lf 1843297)) (node (lf 3195157) (lf 8560226080294565445652) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1384581) (lf 3359063) (lf 936836688792502304) (lf 1384581)) (node (lf 1417261) (lf 95663551791132) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898083468) (lf 1135020364117164084) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958059) (lf 1130524463487221792) (lf 1958059) (lf 1958059))) (node (node (lf 11879456909) (lf 95666437472284) (lf 891816085010497596) (lf 11879456909)) (node (lf 3557187619) (lf 1035945568885194780) (lf 3557187619) (lf 3557187619)) (node (lf 65427317923927) (lf 1135007169977729078) (lf 65427317923927) (lf 65427317923927)) (node (lf 2056371) (lf 8191075021639542636556) (lf 2056371) (lf 2056371))) (node (node (lf 50029725442067) (lf 123154228576308) (lf 50029725442067) (lf 50029725442067)) (node (lf 1126003273486450858) (lf 9371864818334892130348) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 53332555817037) (lf 1008918473160163404) (lf 53332555817037) (lf 53332555817037)) (node (lf 114852565098911132447113276) (lf 693635710636474388) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12013838499) (lf 1135024762163740677) (lf 12013838499) (lf 12013838499)) (node (lf 127007486173379) (lf 9298077843139431333934) (lf 127007486173379) (lf 127007486173379)) (node (lf 123710025212065) (lf 1144040757645852756) (lf 123710025212065) (lf 123710025212065)) (node (lf 3195173) (lf 8191102048734865047574) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138821) (lf 3391797) (lf 8560226081394077073430) (lf 1138821)) (node (lf 127005875314855) (lf 1117015861950873696) (lf 127005875314855) (lf 127005875314855)) (node (lf 14027399365) (lf 1116988373153300526) (lf 14027399365) (lf 14027399365)) (node (lf 134156258181316) (lf 1117015860944044122) (lf 134156258181316) (lf 134156258181316))) (node (node (lf 13624270987) (lf 3506535) (lf 999889283538468900) (lf 13624270987)) (node (lf 130304812884109) (lf 100061195714588) (lf 130304812884109) (lf 130304812884109)) (node (lf 8781650092566125297862) (lf 1135030259721961524) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 909391) (lf 999917872787210328) (lf 909391) (lf 909391))) (node (node (lf 46732801187861) (lf 139646903238684) (lf 8560226106682844512324) (lf 46732801187861)) (node (lf 93091568007182266614972436) (lf 783720898799976492) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 135804653068487) (lf 9371864826031473524794) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986798679) (lf 7305793435686459179020) (lf 7986798679) (lf 7986798679))) (node (node (lf 33537319477269) (lf 1144014369970962486) (lf 33537319477269) (lf 33537319477269)) (node (lf 138551150198956) (lf 1135001672419590188) (lf 138551150198956) (lf 138551150198956)) (node (lf 138553499295948) (lf 9372081008709192351820) (lf 138553499295948) (lf 138553499295948)) (node (lf 8523817057) (lf 8117315071340380995604) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 565253) (lf 3506491) (lf 7674638252865355120666) (lf 565253)) (node (lf 7046766629) (lf 1135043454599921784) (lf 7046766629) (lf 7046766629)) (node (lf 13893197963) (lf 963870381587218484) (lf 13893197963) (lf 13893197963)) (node (lf 1908841) (lf 9372063008604333998182) (lf 1908841) (lf 1908841))) (node (node (lf 1171471) (lf 3424627) (lf 8117396151526836600880) (lf 1171471)) (node (lf 91277957943850287122169870) (lf 1135009369000722460) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 123709085573321) (lf 9297996782744185028662) (lf 123709085573321) (lf 123709085573321)) (node (lf 909361) (lf 7674512144379207122956) (lf 909361) (lf 909361))) (node (node (lf 14429642899) (lf 1035922479140667397) (lf 14429642899) (lf 14429642899)) (node (lf 828762948696850582) (lf 1144008871808237612) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 66526963769429) (lf 963872580879171642) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528440164409) (lf 6493974567954688507918) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 14966595735) (lf 1135019265209892940) (lf 14966595735) (lf 14966595735)) (node (lf 12349472928) (lf 963865983540690990) (lf 12349472928) (lf 12349472928)) (node (lf 69825364418639) (lf 1135020364117262414) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178761) (lf 8191201126827155750932) (lf 3178761) (lf 3178761)))) (node (node (node (lf 204807) (lf 3457357) (lf 747685503234785312) (lf 204807)) (node (lf 3959791659) (lf 1008900880973791260) (lf 3959791659) (lf 3959791659)) (node (lf 114912724033677) (lf 927853678659469364) (lf 114912724033677) (lf 114912724033677)) (node (lf 909387) (lf 81370504740884) (lf 909387) (lf 909387))) (node (node (lf 5435957263) (lf 3359103) (lf 8191345257408394657840) (lf 5435957263)) (node (lf 3288719405) (lf 1117005965339246620) (lf 3288719405) (lf 3288719405)) (node (lf 14430134467) (lf 1008906378532257846) (lf 14430134467) (lf 14430134467)) (node (lf 811091) (lf 7969687071156861091852) (lf 811091) (lf 811091))) (node (node (lf 10805780631) (lf 1144009971319816197) (lf 10805780631) (lf 10805780631)) (node (lf 16711622825) (lf 837764094731173932) (lf 16711622825) (lf 16711622825)) (node (lf 1117012018962432152) (lf 9298194943326812946490) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1121531563521802424) (lf 6493929535256949604372) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1297089471455658008) (lf 126452763508820) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 13758963909) (lf 7896044228741662457902) (lf 13758963909) (lf 13758963909)) (node (lf 6510338129) (lf 1144031961552699476) (lf 6510338129) (lf 6510338129)) (node (lf 3227927) (lf 8560289130689348747284) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1646737) (lf 3490135) (lf 7674737335355692335136) (lf 1646737)) (node (lf 90671650296583557193433100) (lf 1135002771930857500) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535523106831) (lf 123151745450036) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941613) (lf 96763667529776) (lf 1941613) (lf 1941613))) (node (node (lf 14027202705) (lf 100064618266652) (lf 1044938474622795836) (lf 14027202705)) (node (lf 12282388643) (lf 123151745499164) (lf 12282388643) (lf 12282388643)) (node (lf 52232641372183) (lf 9298167919530025418806) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121131093) (lf 6936768482219049484300) (lf 8121131093) (lf 8121131093))) (node (node (lf 50031738707987) (lf 136348368306228) (lf 50031738707987) (lf 50031738707987)) (node (lf 1126002723126591642) (lf 963864884029325356) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 68725718605909) (lf 963882476483821644) (lf 68725718605909) (lf 68725718605909)) (node (lf 1139548161054703836) (lf 8191048004439824875540) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1351717) (lf 1144031962022789206) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 8486430111093989425198) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 123709890961617) (lf 1008923970718351446) (lf 123709890961617) (lf 123709890961617)) (node (lf 3260711) (lf 8560081966206000955414) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1138823) (lf 3522869) (lf 8560289131788860375062) (lf 1138823)) (node (lf 127005875364007) (lf 1144037459580928096) (lf 127005875364007) (lf 127005875364007)) (node (lf 15638077641) (lf 9298167915131978907694) (lf 15638077641) (lf 15638077641)) (node (lf 134156257886372) (lf 1135033558256894042) (lf 134156257886372) (lf 134156257886372))) (node (node (lf 1155085) (lf 3441003) (lf 8117360117232259432486) (lf 1155085)) (node (lf 8707709976289488486540) (lf 1035927976698888220) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8781650092566125265038) (lf 1144040757645852724) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7449927727) (lf 6493893502061884063756) (lf 7449927727) (lf 7449927727))) (node (node (lf 10000416900) (lf 94567060111404) (lf 8191327260602071187536) (lf 10000416900)) (node (lf 34638441930775) (lf 9150368781461153497132) (lf 34638441930775) (lf 34638441930775)) (node (lf 8191327264458147414166) (lf 8265069188806141919290) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130791) (lf 8560226075896518934540) (lf 16712130791) (lf 16712130791))) (node (node (lf 51131384602653) (lf 102260621656069) (lf 51131384602653) (lf 51131384602653)) (node (lf 69823216672815) (lf 9298167914032467279916) (lf 69823216672815) (lf 69823216672815)) (node (lf 16913244364) (lf 1035941170838667342) (lf 16913244364) (lf 16913244364)) (node (lf 1024097) (lf 8117360107336654782484) (lf 1024097) (lf 1024097)))) (node (node (node (lf 1613957) (lf 3309887) (lf 8560117997202043240474) (lf 1613957)) (node (lf 11879653543) (lf 1144052852273938437) (lf 11879653543) (lf 11879653543)) (node (lf 44535388872717) (lf 1135007169977434164) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712016103) (lf 792710506875322380) (lf 16712016103) (lf 16712016103))) (node (node (lf 9961593105863934074886) (lf 3252619) (lf 999895880608235568) (lf 9961593105863934074886)) (node (lf 97318524477583) (lf 963882476215304220) (lf 97318524477583) (lf 97318524477583)) (node (lf 1008921229322191048) (lf 918834385582129206) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 860241) (lf 8559955859918876213260) (lf 860241) (lf 860241))) (node (node (lf 1253401) (lf 1135001672419213317) (lf 1253401) (lf 1253401)) (node (lf 1107986675685179542) (lf 819749695819005996) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 103972048137830297584074776) (lf 9298122885732774887482) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8121032761) (lf 7674638246268285353998) (lf 8121032761) (lf 8121032761))) (node (node (lf 14966546575) (lf 1117005965339246597) (lf 14966546575) (lf 14966546575)) (node (lf 13356277955) (lf 1116988373152989230) (lf 13356277955) (lf 13356277955)) (node (lf 140202833862863) (lf 9371954909019137376334) (lf 140202833862863) (lf 140202833862863)) (node (lf 3326217) (lf 990873288056487956) (lf 3326217) (lf 3326217)))) (node (node (node (lf 598057) (lf 3457359) (lf 8117360113933724549152) (lf 598057)) (node (lf 11745468587) (lf 1144008871808172060) (lf 11745468587) (lf 11745468587)) (node (lf 130306960629957) (lf 1008918473160097844) (lf 130306960629957) (lf 130306960629957)) (node (lf 614443) (lf 1044916484390543380) (lf 614443) (lf 614443))) (node (node (lf 3288604689) (lf 3473791) (lf 8117414170323392626744) (lf 3288604689)) (node (lf 11879702697) (lf 6040485916) (lf 11879702697) (lf 11879702697)) (node (lf 102762974726248130400632900) (lf 8265105215404137693238) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023669) (lf 6125039685380314759180) (lf 2023669) (lf 2023669))) (node (node (lf 12416393365) (lf 112155286732805) (lf 12416393365) (lf 12416393365)) (node (lf 34638710399003) (lf 9297996777246626889772) (lf 34638710399003) (lf 34638710399003)) (node (lf 52232909840411) (lf 9372080998813587701818) (lf 52232909840411) (lf 52232909840411)) (node (lf 1024123) (lf 8117243013746342936596) (lf 1024123) (lf 1024123))) (node (node (lf 15100813465) (lf 138547391594580) (lf 15100813465) (lf 15100813465)) (node (lf 47834057990211) (lf 9150422825756193669166) (lf 47834057990211) (lf 47834057990211)) (node (lf 6510321697) (lf 138546787336276) (lf 6510321697) (lf 6510321697)) (node (lf 3440925) (lf 7969714098252183502870) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7379454317793767374980) (lf 3391835) (lf 8117504229121800667168) (lf 7379454317793767374980)) (node (lf 90673421238059478307602444) (lf 112155286732828) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100949364644900102929465414) (lf 117653784674356) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389501005) (lf 936849884207251512) (lf 8389501005) (lf 8389501005))) (node (node (lf 1812127763) (lf 6040027141) (lf 8117540273311982485564) (lf 1812127763)) (node (lf 837769598262853778) (lf 139646433181724) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 103367511432038389123694614) (lf 9371981917422762115126) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7852433461) (lf 8117360102938608271372) (lf 7852433461) (lf 7852433461))) (node (node (lf 102264984453258) (lf 139646903238708) (lf 102264984453258) (lf 102264984453258)) (node (lf 68723570860085) (lf 1116987273641623596) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725718605853) (lf 1008918473160212556) (lf 68725718605853) (lf 68725718605853)) (node (lf 2089087) (lf 6789122476433113088020) (lf 2089087) (lf 2089087))) (node (node (lf 10773096719422698307588) (lf 136347495645189) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 4899528773) (lf 963865983540953134) (lf 4899528773) (lf 4899528773)) (node (lf 1013431976714764496) (lf 1144031961552732246) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3457325) (lf 8191183113528157863958) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 155659) (lf 3457327) (lf 990874387568115734) (lf 155659)) (node (lf 30239724216359) (lf 139646903238746) (lf 30239724216359) (lf 30239724216359)) (node (lf 7047028805) (lf 1144009971320127534) (lf 7047028805) (lf 7047028805)) (node (lf 1013430876934635680) (lf 9150621006130030886998) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 2885804043) (lf 3318163) (lf 8191345248612301635616) (lf 2885804043)) (node (lf 97318390243469) (lf 123151745187868) (lf 97318390243469) (lf 97318390243469)) (node (lf 131406606508239) (lf 123151745499188) (lf 131406606508239) (lf 131406606508239)) (node (lf 1941677) (lf 990895278759051324) (lf 1941677) (lf 1941677))) (node (node (lf 10403111059) (lf 126452897726492) (lf 972886377069330494) (lf 10403111059)) (node (lf 33538930286613) (lf 1117019159478976540) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804653084887) (lf 918836584202731578) (lf 135804653084887) (lf 135804653084887)) (node (lf 8523817079) (lf 8560117989505461846028) (lf 8523817079) (lf 8523817079))) (node (node (lf 15944730714125) (lf 1035927976698888199) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570810925) (lf 8486466138791496826924) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332555702301) (lf 9150593979034708475980) (lf 53332555702301) (lf 53332555702301)) (node (lf 140204511772894) (lf 8117288049742616723476) (lf 140204511772894) (lf 140204511772894)))) (node (node (node (lf 1335443) (lf 3178809) (lf 720660606935629850) (lf 1335443)) (node (lf 8486322024707295297670) (lf 1135033558861054054) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6107553867) (lf 9298276001523035996206) (lf 6107553867) (lf 6107553867)) (node (lf 128108608413863) (lf 9150621011627589025888) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 81000833945388945089052676) (lf 3408241) (lf 8117414160427787976742) (lf 81000833945388945089052676)) (node (lf 26941189316623) (lf 927843783054671900) (lf 26941189316623) (lf 26941189316623)) (node (lf 6510223439) (lf 7600896327959819272246) (lf 6510223439) (lf 6510223439)) (node (lf 16040911055) (lf 6051198665889813790732) (lf 16040911055) (lf 16040911055))) (node (node (lf 10256777027746147745798) (lf 94563637493765) (lf 8560289168072744091736) (lf 10256777027746147745798)) (node (lf 34638307581975) (lf 927836086473228332) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777753) (lf 963872580610719802) (lf 1777753) (lf 1777753)) (node (lf 17114783927) (lf 6493920524759159963662) (lf 17114783927) (lf 17114783927))) (node (node (lf 85837127663781805736280084) (lf 1144016568860000314) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12685090977) (lf 9298276000423524368428) (lf 12685090977) (lf 12685090977)) (node (lf 69825498701915) (lf 8265105228598277226574) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260675) (lf 7969822183543728963604) (lf 3260675) (lf 3260675)))) (node (node (node (lf 581639) (lf 3211591) (lf 8117504225823265783834) (lf 581639)) (node (lf 15637749925) (lf 819749693805658140) (lf 15637749925) (lf 15637749925)) (node (lf 100344827939107644646129676) (lf 963872580610506804) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16712016073) (lf 720657310883774484) (lf 16712016073) (lf 16712016073))) (node (node (lf 13892706443) (lf 3219847) (lf 7674737344151785357360) (lf 13892706443)) (node (lf 792729753094504590) (lf 1135019264605519900) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1008921229187940496) (lf 927841584836886582) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 958563) (lf 8559964867118130970636) (lf 958563) (lf 958563))) (node (node (lf 2214797333) (lf 1144008871808172039) (lf 2214797333) (lf 2214797333)) (node (lf 11511308765289750265880) (lf 9150404810258172526636) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 136903762043081) (lf 1135009369000984634) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905775325369) (lf 990869989521604622) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 122056529363086) (lf 1144027563506122757) (lf 122056529363086) (lf 122056529363086)) (node (lf 945866985711370435) (lf 8264961095818015064110) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 17114587351) (lf 9372062995410194464846) (lf 17114587351) (lf 17114587351)) (node (lf 3260687) (lf 7969930269934786052116) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1646727) (lf 3473749) (lf 846764695037116448) (lf 1646727)) (node (lf 11745452171) (lf 927837185984806940) (lf 11745452171) (lf 11745452171)) (node (lf 8707800064226900869260) (lf 1008919572671742004) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941675) (lf 1130506871300915232) (lf 1941675) (lf 1941675))) (node (node (lf 11879456911) (lf 139647037456389) (lf 8191327247407931654200) (lf 11879456911)) (node (lf 1466419) (lf 139646433132572) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400518164) (lf 1008906378532306998) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2023635) (lf 7674566187574735667212) (lf 2023635) (lf 2023635))) (node (node (lf 7969822190145161576596) (lf 6040223751) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 94905178124557991190806554) (lf 8486421102795223040044) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 104576584825607806998102042) (lf 9371873843126332932172) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2089211) (lf 6493947549655459119124) (lf 2089211) (lf 2089211))) (node (node (lf 15100813457) (lf 1117010363385823237) (lf 15100813457) (lf 15100813457)) (node (lf 127007486189767) (lf 918829987535618094) (lf 127007486189767) (lf 127007486189767)) (node (lf 106389051217826615441096736) (lf 1144037459110920276) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3244321) (lf 6936723451720333836310) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 548883) (lf 3260721) (lf 8191246163922941165590) (lf 548883)) (node (lf 127004935774371) (lf 1117015860944044037) (lf 127004935774371) (lf 127004935774371)) (node (lf 14027399367) (lf 9298122879135705120814) (lf 14027399367) (lf 14027399367)) (node (lf 15906709701) (lf 9372062999808240975958) (lf 15906709701) (lf 15906709701))) (node (node (lf 13624254603) (lf 3408231) (lf 828752495550857252) (lf 13624254603)) (node (lf 103915460010125) (lf 139646432870428) (lf 103915460010125) (lf 103915460010125)) (node (lf 131406606491847) (lf 139646433181748) (lf 131406606491847) (lf 131406606491847)) (node (lf 1957999) (lf 999913473130086480) (lf 1957999) (lf 1957999))) (node (node (lf 14161240211) (lf 138547391594524) (lf 990910671452045374) (lf 14161240211)) (node (lf 93089501971846011145191444) (lf 1144050653250650140) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 122609976631495) (lf 8486421110491804434490) (lf 122609976631495) (lf 122609976631495)) (node (lf 8523800679) (lf 936825693676224524) (lf 8523800679) (lf 8523800679))) (node (node (lf 51129237069837) (lf 1135007170716205110) (lf 51129237069837) (lf 51129237069837)) (node (lf 16980091067) (lf 1008900880974168108) (lf 16980091067) (lf 16980091067)) (node (lf 68725718556701) (lf 9371981929517390020684) (lf 68725718556701) (lf 68725718556701)) (node (lf 1040509) (lf 8117306064141126238228) (lf 1040509) (lf 1040509)))) (node (node (node (lf 106501) (lf 3391803) (lf 8191075029336124031002) (lf 106501)) (node (lf 7046766631) (lf 1135043453861691397) (lf 7046766631) (lf 7046766631)) (node (lf 13758980291) (lf 918834384642424884) (lf 13758980291) (lf 13758980291)) (node (lf 1071984270166769830) (lf 9372063005305799114848) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 7527046280383705464964) (lf 3539313) (lf 999890383050096678) (lf 7527046280383705464964)) (node (lf 34637770711055) (lf 1008908577555300380) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858317001) (lf 8264979114614571089974) (lf 114912858317001) (lf 114912858317001)) (node (lf 16040714415) (lf 6936642381429482881036) (lf 16040714415) (lf 16040714415))) (node (node (lf 14429659287) (lf 94567060422700) (lf 14429659287) (lf 14429659287)) (node (lf 101717107957911) (lf 1035922479140732972) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106603545) (lf 1116994970223018042) (lf 48934106603545) (lf 48934106603545)) (node (lf 2039929) (lf 8191020979543525720078) (lf 2039929) (lf 2039929))) (node (node (lf 10805797007) (lf 112156226453509) (lf 10805797007) (lf 10805797007)) (node (lf 12617973936) (lf 918829986595897390) (lf 12617973936) (lf 12617973936)) (node (lf 52232909938767) (lf 1008919572671840334) (lf 52232909938767) (lf 52232909938767)) (node (lf 3514795) (lf 846758097967349780) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1630343) (lf 3244363) (lf 8117306070738196004896) (lf 1630343)) (node (lf 1400875) (lf 94563637493788) (lf 1400875) (lf 1400875)) (node (lf 121509793849541) (lf 1116994970222805044) (lf 121509793849541) (lf 121509793849541)) (node (lf 893003) (lf 846758100450377748) (lf 893003) (lf 893003))) (node (node (lf 1140973581) (lf 3473789) (lf 8191291214212866113584) (lf 1140973581)) (node (lf 1071953480082833550) (lf 113255738097692) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 6107619411) (lf 9371873831031705026614) (lf 6107619411) (lf 6107619411)) (node (lf 974931) (lf 6789095450437302304780) (lf 974931) (lf 974931))) (node (node (lf 5972959257) (lf 1135002771930857477) (lf 5972959257) (lf 5972959257)) (node (lf 16711622839) (lf 7600896322462261133356) (lf 16711622839) (lf 16711622839)) (node (lf 1117015867454570696) (lf 9298167921729048674362) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 136904835801273) (lf 8117540248023215046670) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 53328528777233) (lf 8926216276) (lf 53328528777233) (lf 53328528777233)) (node (lf 11953868501719538221060) (lf 7527109347266800336942) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 6510338141) (lf 1035945568885194836) (lf 6510338141) (lf 6510338141)) (node (lf 3293461) (lf 8117540251321749930004) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1646725) (lf 3408215) (lf 972865486348337184) (lf 1646725)) (node (lf 24741897609229) (lf 1008901980485435420) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 1144027563506122804) (lf 1695823) (lf 1695823)) (node (lf 2056395) (lf 990882084619517988) (lf 2056395) (lf 2056395))) (node (node (lf 14026940557) (lf 95666571690012) (lf 936852081955291196) (lf 14026940557)) (node (lf 3557187603) (lf 1117010363385823260) (lf 3557187603) (lf 3557187603)) (node (lf 52232775720983) (lf 1144014369366687798) (lf 52232775720983) (lf 52232775720983)) (node (lf 1728691) (lf 8560009903114404757516) (lf 1728691) (lf 1728691))) (node (node (lf 32437539397643) (lf 123154362794036) (lf 32437539397643) (lf 32437539397643)) (node (lf 1126003273486450842) (lf 9150512896649229615148) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 68725987057755) (lf 1117004865827668044) (lf 68725987057755) (lf 68725987057755)) (node (lf 139104664527069) (lf 7674539170375017906196) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 11476983971) (lf 1135024762768031830) (lf 11476983971) (lf 11476983971)) (node (lf 127008023044291) (lf 927837186387722286) (lf 127008023044291) (lf 127008023044291)) (node (lf 123710025179345) (lf 1135043453861691476) (lf 123710025179345) (lf 123710025179345)) (node (lf 3227941) (lf 7674638250666331865110) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 8191327228716233981974) (lf 1204357)) (node (lf 100617059360931) (lf 1135030259721961477) (lf 100617059360931) (lf 100617059360931)) (node (lf 14564270277) (lf 1135002771931217966) (lf 14564270277) (lf 14564270277)) (node (lf 134156258181284) (lf 1135030259721961562) (lf 134156258181284) (lf 134156258181284))) (node (node (lf 11476885643) (lf 3539303) (lf 1044925280483262500) (lf 11476885643)) (node (lf 6936768500368374268044) (lf 963870381587218460) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8191291231262545068174) (lf 1144037459110920244) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 909359) (lf 999920070199853148) (lf 909359) (lf 909359))) (node (node (lf 83417800140907063963435012) (lf 139646432673799) (lf 8117504250012521594950) (lf 83417800140907063963435012)) (node (lf 93091568025196665124454420) (lf 7895990184446622285868) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122609976533143) (lf 927843783457488954) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986798647) (lf 8117459182130410602508) (lf 7986798647) (lf 7986798647))) (node (node (lf 51129505521685) (lf 918836583665713157) (lf 51129505521685) (lf 51129505521685)) (node (lf 34638576148527) (lf 1144008871808548908) (lf 34638576148527) (lf 34638576148527)) (node (lf 15034196172) (lf 963883575726997582) (lf 15034196172) (lf 15034196172)) (node (lf 1040481) (lf 792714902438805524) (lf 1040481) (lf 1040481)))) (node (node (node (lf 1155205) (lf 3522875) (lf 8117360110635189665818) (lf 1155205)) (node (lf 7046832169) (lf 1144050653250650117) (lf 7046832169) (lf 7046832169)) (node (lf 1679437) (lf 100061598367796) (lf 1679437) (lf 1679437)) (node (lf 8121032807) (lf 9372081023002843512934) (lf 8121032807) (lf 8121032807))) (node (node (lf 43433863553039) (lf 3473779) (lf 7231970450385677025328) (lf 43433863553039)) (node (lf 91277957943849737030778894) (lf 1144016568389681180) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 123709085573265) (lf 9371783759039157452854) (lf 123709085573265) (lf 123709085573265)) (node (lf 7449747505) (lf 7969660049559096819724) (lf 7449747505) (lf 7449747505))) (node (node (lf 118209782145171) (lf 1035922479140667399) (lf 118209782145171) (lf 118209782145171)) (node (lf 1107986675685277862) (lf 6863008545114027376684) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 53332287332377) (lf 8265105217603160948794) (lf 53332287332377) (lf 53332287332377)) (node (lf 8121131113) (lf 7674566188674247294990) (lf 8121131113) (lf 8121131113))) (node (node (lf 14966595727) (lf 1144026463994478597) (lf 14966595727) (lf 14966595727)) (node (lf 103366442483872) (lf 95663551840302) (lf 103366442483872) (lf 103366442483872)) (node (lf 123710025162959) (lf 1144027563506221134) (lf 123710025162959) (lf 123710025162959)) (node (lf 3227913) (lf 891794094777942036) (lf 3227913) (lf 3227913)))) (node (node (node (lf 335879) (lf 3490125) (lf 8117315077937450762272) (lf 335879)) (node (lf 3020251147) (lf 1035922479140667420) (lf 3020251147) (lf 3020251147)) (node (lf 130306960662733) (lf 112155823800372) (lf 130306960662733) (lf 130306960662733)) (node (lf 909355) (lf 990873288526495764) (lf 909355) (lf 909355))) (node (node (lf 2214731789) (lf 3383707) (lf 8560280138883256778800) (lf 2214731789)) (node (lf 3288703017) (lf 1135020364117164060) (lf 3288703017) (lf 3288703017)) (node (lf 14430134419) (lf 1135007169977679926) (lf 14430134419) (lf 14430134419)) (node (lf 811059) (lf 8117261023746805940236) (lf 811059) (lf 811059))) (node (node (lf 12416393367) (lf 1144009971790233646) (lf 12416393367) (lf 12416393367)) (node (lf 16711622809) (lf 8264979109117012951084) (lf 16711622809) (lf 16711622809)) (node (lf 9150593986187843141784) (lf 9371981919621785370682) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 9187586568371679461560) (lf 6789077440436839301140) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1297089471455658000) (lf 136347495596037) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 918844288368394372) (lf 837765194242801710) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 6510338081) (lf 123151745499220) (lf 6510338081) (lf 6510338081)) (node (lf 3277079) (lf 8191048005539336503318) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1384601) (lf 3178841) (lf 7969885240535582031904) (lf 1384601)) (node (lf 90673421238059478307651620) (lf 1144009971319816220) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 52232238784527) (lf 126450682986548) (lf 52232238784527) (lf 52232238784527)) (node (lf 1024109) (lf 936845486160740400) (lf 1024109) (lf 1024109))) (node (node (lf 7674638256168252850316) (lf 102258473926661) (lf 8117459208518689669180) (lf 7674638256168252850316)) (node (lf 12282388627) (lf 126450683035676) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151174) (lf 9371954895824997842998) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121131061) (lf 792710504392294412) (lf 8121131061) (lf 8121131061))) (node (node (lf 50031738707979) (lf 138546787024901) (lf 50031738707979) (lf 50031738707979)) (node (lf 1548349) (lf 94564040474668) (lf 1548349) (lf 1548349)) (node (lf 51133398294557) (lf 8486466156383682871372) (lf 51133398294557) (lf 51133398294557)) (node (lf 1139548161054703804) (lf 8559982885914686996500) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 29140078338083) (lf 1144031962157006934) (lf 29140078338083) (lf 29140078338083)) (node (lf 8486466154191170060422) (lf 9150512897748741242926) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123709890961569) (lf 1035945568885227606) (lf 123709890961569) (lf 123709890961569)) (node (lf 3375405) (lf 6936804516513626652694) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1204359) (lf 3359031) (lf 6125039693076896153626) (lf 1204359)) (node (lf 6715398561535624495238) (lf 1144037459715145824) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15638143177) (lf 9371954891426951331886) (lf 15638143177) (lf 15638143177)) (node (lf 108203214782563847118798918) (lf 1144040757645852762) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 24740957888523) (lf 3457387) (lf 6936804525309719674918) (lf 24740957888523)) (node (lf 8707709974640019669132) (lf 1116992771199516700) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8781650092016033906830) (lf 1135043453861691444) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8523735119) (lf 7674485122781442850828) (lf 8523735119) (lf 8523735119))) (node (node (lf 10201768068) (lf 819749693805658119) (lf 8191345275000580702288) (lf 10201768068)) (node (lf 65425170178103) (lf 9297942734051098345516) (lf 65425170178103) (lf 65425170178103)) (node (lf 9076798002144061571222) (lf 8486430117691059191866) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130775) (lf 8117540246923703418892) (lf 16712130775) (lf 16712130775))) (node (node (lf 33537050976269) (lf 1008908580172857402) (lf 33537050976269) (lf 33537050976269)) (node (lf 1432179320012849198) (lf 9371954890327439704108) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 138553499295948) (lf 1117005965339295822) (lf 138553499295948) (lf 138553499295948)) (node (lf 991329) (lf 8191147083631627206676) (lf 991329) (lf 991329)))) (node (node (node (lf 1105927) (lf 3350935) (lf 846761396502233114) (lf 1105927)) (node (lf 12416524455) (lf 1144052852743716988) (lf 12416524455) (lf 12416524455)) (node (lf 51132458639373) (lf 1144014369366392884) (lf 51132458639373) (lf 51132458639373)) (node (lf 15638257865) (lf 1130506869958737932) (lf 15638257865) (lf 15638257865))) (node (node (lf 96216999387275) (lf 3408249) (lf 1044931877553029168) (lf 96216999387275)) (node (lf 131403519221927) (lf 112156226453532) (lf 131403519221927) (lf 131403519221927)) (node (lf 8265082710607389065360) (lf 9150503894947532996662) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 860209) (lf 6493929530858903093260) (lf 860209) (lf 860209))) (node (node (lf 1677910037) (lf 1135001673023848492) (lf 1677910037) (lf 1677910037)) (node (lf 1107986125593821334) (lf 7896026213243641315372) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 103972048137830297449857048) (lf 9371909862027747311674) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8120901689) (lf 8117360104038119899150) (lf 8120901689) (lf 8120901689))) (node (node (lf 14966513807) (lf 1117005966212005966) (lf 14966513807) (lf 14966513807)) (node (lf 13624713411) (lf 1135002771930906670) (lf 13624713411) (lf 13624713411)) (node (lf 15101321423) (lf 9150621001731984375886) (lf 15101321423) (lf 15101321423)) (node (lf 3195149) (lf 999880487445446676) (lf 3195149) (lf 3195149)))) (node (node (node (lf 79791760605869320014184452) (lf 3490127) (lf 8560081971703559094304) (lf 79791760605869320014184452)) (node (lf 11611234467) (lf 95661001654300) (lf 11611234467) (lf 11611234467)) (node (lf 121509793800333) (lf 1144026463994478644) (lf 121509793800333) (lf 121509793800333)) (node (lf 109412288176133264657432618) (lf 990874388038123542) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5436088337) (lf 3506559) (lf 936849882932035640) (lf 5436088337)) (node (lf 11879702673) (lf 123151745450012) (lf 11879702673) (lf 11879702673)) (node (lf 102762089264516544363790356) (lf 8486466144289054965814) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2056437) (lf 6493974566855176880140) (lf 2056437) (lf 2056437))) (node (node (lf 14563877013) (lf 112159246352436) (lf 14563877013) (lf 14563877013)) (node (lf 94905178124558541550665770) (lf 9371783753541599313964) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 104576584825608357357961290) (lf 927853679062138956) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1040507) (lf 8191029990041315360788) (lf 1040507) (lf 1040507))) (node (node (lf 1319057) (lf 139646433132549) (lf 1319057) (lf 1319057)) (node (lf 56630687948871) (lf 9297996778346138517550) (lf 56630687948871) (lf 56630687948871)) (node (lf 6510288977) (lf 139646433181780) (lf 6510288977) (lf 6510288977)) (node (lf 3490077) (lf 8117288050842128351254) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1006739467) (lf 3440987) (lf 8191291205416773091360) (lf 1006739467)) (node (lf 103915728511147) (lf 113254932578332) (lf 103915728511147) (lf 103915728511147)) (node (lf 100949364644900102929465358) (lf 1008923970718318644) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389500973) (lf 990893079735795768) (lf 8389500973) (lf 8389500973))) (node (node (lf 10134659219) (lf 9060433948) (lf 8191345264005464424508) (lf 10134659219)) (node (lf 31339638579237) (lf 1035951066443415580) (lf 31339638579237) (lf 31339638579237)) (node (lf 122610110882003) (lf 9298276005921082507318) (lf 122610110882003) (lf 122610110882003)) (node (lf 16980582645) (lf 8560081960708442816524) (lf 16980582645) (lf 16980582645))) (node (node (lf 18143888236565) (lf 139647037456436) (lf 18143888236565) (lf 18143888236565)) (node (lf 33539064438813) (lf 1135001672419541036) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332555767885) (lf 1035940071327088716) (lf 53332555767885) (lf 53332555767885)) (node (lf 8523604031) (lf 6936696429023057936404) (lf 8523604031) (lf 8523604031))) (node (node (lf 10773132748219717271556) (lf 138546787336197) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 5436416071) (lf 95663552102446) (lf 5436416071) (lf 5436416071)) (node (lf 8302034753247350751392) (lf 8486511197877514797142) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3506477) (lf 846759197478977558) (lf 3506477) (lf 3506477)))))) (node (node (node (node (node (lf 286731) (lf 3522863) (lf 999881586957074454) (lf 286731)) (node (lf 30239724199971) (lf 139646433181703) (lf 30239724199971) (lf 30239724199971)) (node (lf 5973352521) (lf 963865983809404974) (lf 5973352521) (lf 5973352521)) (node (lf 843875) (lf 9298194958719975735382) (lf 843875) (lf 843875))) (node (node (lf 9597722763) (lf 3440993) (lf 8560280130087163756576) (lf 9597722763)) (node (lf 103915728511117) (lf 126450682724380) (lf 103915728511117) (lf 103915728511117)) (node (lf 122609573945487) (lf 126450683035700) (lf 122609573945487) (lf 122609573945487)) (node (lf 16980484301) (lf 120952923586622) (lf 16980484301) (lf 16980484301))) (node (node (lf 12013723795) (lf 136347495137285) (lf 990900775847247934) (lf 12013723795)) (node (lf 31339638464533) (lf 1135033558256893980) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110881943) (lf 7896125300132025040954) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121147495) (lf 846753699920838668) (lf 8121147495) (lf 8121147495))) (node (node (lf 33537051025429) (lf 1116992772072472630) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570810909) (lf 9150548925446248644652) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725987057693) (lf 9298167931624653324364) (lf 68725987057693) (lf 68725987057693)) (node (lf 140204511707358) (lf 8191075026037589147668) (lf 140204511707358) (lf 140204511707358)))) (node (node (node (lf 1597587) (lf 3277113) (lf 7674566195271317061658) (lf 1597587)) (node (lf 1384489) (lf 1144040757645852677) (lf 1384489) (lf 1384489)) (node (lf 6107521091) (lf 9372062977818008420398) (lf 6107521091) (lf 6107521091)) (node (lf 131407143297191) (lf 9298194964217533874272) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81000834017446539126980612) (lf 3457393) (lf 936839987327385638) (lf 81000834017446539126980612)) (node (lf 34637904994319) (lf 102260219002908) (lf 34637904994319) (lf 34637904994319)) (node (lf 5436465169) (lf 837769591886659638) (lf 5436465169) (lf 5436465169)) (node (lf 16040911023) (lf 6124985642184786214924) (lf 16040911023) (lf 16040911023))) (node (node (lf 10256777044238889312262) (lf 94567060373548) (lf 8560289170271767347292) (lf 10256777044238889312262)) (node (lf 93696104730989123407855654) (lf 963864884029063212) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287348821) (lf 102260621869114) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577781975) (lf 6936642382528994508814) (lf 16577781975) (lf 16577781975))) (node (node (lf 85837127663780156267462668) (lf 1144016568994218042) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12685025441) (lf 9372062976718496792620) (lf 12685025441) (lf 12685025441)) (node (lf 53332690001999) (lf 9150548944137946316878) (lf 53332690001999) (lf 53332690001999)) (node (lf 3326211) (lf 8117396136133673811988) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1171591) (lf 3260743) (lf 8560226083593100328986) (lf 1171591)) (node (lf 12416589993) (lf 837764092583575580) (lf 12416589993) (lf 12416589993)) (node (lf 100344827939109294114897932) (lf 102260621656116) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16712016041) (lf 747678910258659348) (lf 16712016041) (lf 16712016041))) (node (node (lf 13892968591) (lf 3375485) (lf 8117459201921619902512) (lf 13892968591)) (node (lf 1071953480082866342) (lf 1144026463994478620) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1728595) (lf 8265069186607118663734) (lf 1728595) (lf 1728595)) (node (lf 958547) (lf 5903651734897633214476) (lf 958547) (lf 958547))) (node (node (lf 3825410069) (lf 95661001654277) (lf 3825410069) (lf 3825410069)) (node (lf 11511308765289616048152) (lf 9297978762848117375020) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 136903762043033) (lf 1144016568389943354) (lf 136903762043033) (lf 136903762043033)) (node (lf 136905641238745) (lf 8117459183229922230286) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 122056529330318) (lf 1144027563976278094) (lf 122056529330318) (lf 122056529330318)) (node (lf 1613893) (lf 9150404811357684154414) (lf 1613893) (lf 1613893)) (node (lf 17114587343) (lf 9372081009808703979598) (lf 17114587343) (lf 17114587343)) (node (lf 3293455) (lf 8117504222524730900500) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1187973) (lf 3490133) (lf 8117414157129253093408) (lf 1187973)) (node (lf 12550758563) (lf 95663149137948) (lf 12550758563) (lf 12550758563)) (node (lf 8707854109071898132620) (lf 1035941170838618164) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056431) (lf 936836690067718176) (lf 2056431) (lf 2056431))) (node (node (lf 14026940559) (lf 94560953008133) (lf 8560280143281303289912) (lf 14026940559)) (node (lf 3691421747) (lf 117653784674332) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 1035927976699183158) (lf 1761367) (lf 1761367)) (node (lf 2023603) (lf 7969714092754625363980) (lf 2023603) (lf 2023603))) (node (node (lf 1269787) (lf 9060433972) (lf 1269787) (lf 1269787)) (node (lf 103916399648923) (lf 9150503889449974857772) (lf 103916399648923) (lf 103916399648923)) (node (lf 1810525) (lf 963882476215369804) (lf 1810525) (lf 1810525)) (node (lf 2056379) (lf 6789095454835348815892) (lf 2056379) (lf 2056379))) (node (node (lf 2617548835) (lf 1117010364258517078) (lf 2617548835) (lf 2617548835)) (node (lf 127008023060679) (lf 8265060175009817395246) (lf 127008023060679) (lf 127008023060679)) (node (lf 123710025212121) (lf 1117019159478976596) (lf 123710025212121) (lf 123710025212121)) (node (lf 3277089) (lf 7674593214670058078230) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 548899) (lf 3309873) (lf 8117504223624242528278) (lf 548899)) (node (lf 100617059377319) (lf 1117015861816655968) (lf 100617059377319) (lf 100617059377319)) (node (lf 14564270279) (lf 9371909855430677545006) (lf 14564270279) (lf 14564270279)) (node (lf 15906709669) (lf 9372081014206750490710) (lf 15906709669) (lf 15906709669))) (node (node (lf 10403045515) (lf 3424615) (lf 846766894060372004) (lf 10403045515)) (node (lf 130304812884133) (lf 837769590141796380) (lf 130304812884133) (lf 130304812884133)) (node (lf 122609439662223) (lf 1035951066443415604) (lf 122609439662223) (lf 122609439662223)) (node (lf 909415) (lf 1130524467245318232) (lf 909415) (lf 909415))) (node (node (lf 7748434236364146507923) (lf 138547525812252) (lf 999920069864292414) (lf 7748434236364146507923)) (node (lf 93091568025198314593337380) (lf 1144052852273938460) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122609976631447) (lf 9150503897146556252218) (lf 122609976631447) (lf 122609976631447)) (node (lf 8523800663) (lf 990868890009976844) (lf 8523800663) (lf 8523800663))) (node (node (lf 51131384569883) (lf 1144014369366392837) (lf 51131384569883) (lf 51131384569883)) (node (lf 139100906021037) (lf 1035922479141044268) (lf 139100906021037) (lf 139100906021037)) (node (lf 68725718491165) (lf 9298276018015710412876) (lf 68725718491165) (lf 68725718491165)) (node (lf 8523849825) (lf 8191093040436098662420) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 172037) (lf 3440955) (lf 8560009910810986151962) (lf 172037)) (node (lf 3288670245) (lf 1135043454465704056) (lf 3288670245) (lf 3288670245)) (node (lf 13758980235) (lf 927841584031383604) (lf 13758980235) (lf 13758980235)) (node (lf 1108013067185733798) (lf 9372081019704308629600) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 918828891447050372) (lf 3359091) (lf 7969885243834116915238) (lf 918828891447050372)) (node (lf 91277957943850287122169894) (lf 1035930175722176540) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 123709085573325) (lf 8486340043499488362550) (lf 123709085573325) (lf 123709085573325)) (node (lf 1144045712428351662) (lf 666609714825691148) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 118209782161559) (lf 1008900880973791237) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107859607) (lf 1116987273641361452) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769431) (lf 1135009369000935482) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147481) (lf 8117243010447808053262) (lf 8121147481) (lf 8121147481))) (node (node (lf 14966595739) (lf 1117004865827602437) (lf 14966595739) (lf 14966595739)) (node (lf 12617973920) (lf 927837185984856110) (lf 12617973920) (lf 12617973920)) (node (lf 69825364451415) (lf 1035941170838716494) (lf 69825364451415) (lf 69825364451415)) (node (lf 3547567) (lf 7969840197942238478356) (lf 3547567) (lf 3547567)))) (node (node (node (lf 57349) (lf 3375437) (lf 8191093047033168429088) (lf 57349)) (node (lf 3154485291) (lf 963864884028997660) (lf 3154485291) (lf 3154485291)) (node (lf 121509793849485) (lf 1135009369000722484) (lf 121509793849485) (lf 121509793849485)) (node (lf 892971) (lf 846758102060990484) (lf 892971) (lf 892971))) (node (node (lf 2214731791) (lf 3506557) (lf 8560226095687728234544) (lf 2214731791)) (node (lf 1071952929991475342) (lf 1008919572671741980) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5839151171) (lf 963870381587464246) (lf 5839151171) (lf 5839151171)) (node (lf 974899) (lf 6936669403027247153164) (lf 974899) (lf 974899))) (node (node (lf 5973155865) (lf 1135002772535476270) (lf 5973155865) (lf 5973155865)) (node (lf 136901614297257) (lf 837764094328520748) (lf 136901614297257) (lf 136901614297257)) (node (lf 1008925627905540248) (lf 9371954898024021098554) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1121531563521933528) (lf 8560280120191559106574) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1297054836503805968) (lf 123154228576340) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 112713432342723) (lf 7600896323561772761134) (lf 112713432342723) (lf 112713432342723)) (node (lf 6510338137) (lf 1117010363385823316) (lf 6510338137) (lf 6510338137)) (node (lf 3162391) (lf 8191345242015231868948) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1253521) (lf 3424599) (lf 990879885126254624) (lf 1253521)) (node (lf 26941055082509) (lf 1035923578652311580) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535523139599) (lf 117653516222516) (lf 44535523139599) (lf 44535523139599)) (node (lf 1663147) (lf 792724802137096230) (lf 1663147) (lf 1663147))) (node (node (lf 11879587985) (lf 3489890309) (lf 990895278289043516) (lf 11879587985)) (node (lf 3959873587) (lf 1135024762163740700) (lf 3959873587) (lf 3959873587)) (node (lf 65426915254343) (lf 8486511180285328752694) (lf 65426915254343) (lf 65426915254343)) (node (lf 1126035163149123762) (lf 8191093036038052151308) (lf 1126035163149123762) (lf 1126035163149123762))) (node (node (lf 50029725442059) (lf 126450682724357) (lf 50029725442059) (lf 50029725442059)) (node (lf 1126003273486385306) (lf 9298086849239174463532) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 53332555816989) (lf 1135019264605585484) (lf 53332555816989) (lf 53332555816989)) (node (lf 139104664395965) (lf 7969687075554907602964) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12013854883) (lf 1135024762902249558) (lf 12013854883) (lf 12013854883)) (node (lf 127008023109831) (lf 927837186790375470) (lf 127008023109831) (lf 127008023109831)) (node (lf 123710025179297) (lf 1144050653250650196) (lf 123710025179297) (lf 123710025179297)) (node (lf 3309861) (lf 8117360108436166410262) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335429) (lf 3473717) (lf 8191345243114743496726) (lf 1335429)) (node (lf 127005338427555) (lf 1135030259721961479) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638012101) (lf 1144009971320176686) (lf 15638012101) (lf 15638012101)) (node (lf 129757942939812) (lf 1144037459110920282) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 13624369291) (lf 3359083) (lf 8117504231320823922724) (lf 13624369291)) (node (lf 8707709976289488486564) (lf 100061598367772) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8781587041621250719886) (lf 1117019159478976564) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523735143) (lf 999920071810465884) (lf 8523735143) (lf 8523735143))) (node (node (lf 83572884127876) (lf 139647037456412) (lf 8117540278809540624454) (lf 83572884127876)) (node (lf 1499191) (lf 783720899202629676) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 7896134307331279798330) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986667575) (lf 8117504218126684389388) (lf 7986667575) (lf 7986667575))) (node (node (lf 33537319477261) (lf 102260219002885) (lf 33537319477261) (lf 33537319477261)) (node (lf 69823216705591) (lf 8486511174787770613804) (lf 69823216705591) (lf 69823216705591)) (node (lf 16913268957) (lf 113255738146894) (lf 16913268957) (lf 16913268957)) (node (lf 1024121) (lf 7305703368091958116372) (lf 1024121) (lf 1024121)))) (node (node (node (lf 1220741) (lf 3162431) (lf 8560081968405024210970) (lf 1220741)) (node (lf 7046897705) (lf 1144050653720461432) (lf 7046897705) (lf 7046897705)) (node (lf 44535388921925) (lf 1008906378532012084) (lf 44535388921925) (lf 44535388921925)) (node (lf 7047274569) (lf 9372081032898448162936) (lf 7047274569) (lf 7047274569))) (node (node (lf 9961448974183116652550) (lf 3506547) (lf 8117414165925346115632) (lf 9961448974183116652550)) (node (lf 97318524510375) (lf 927853678659469340) (lf 97318524510375) (lf 97318524510375)) (node (lf 123709085556937) (lf 7600977392753112088630) (lf 123709085556937) (lf 123709085556937)) (node (lf 893033) (lf 8117234002149041668108) (lf 893033) (lf 893033))) (node (node (lf 14429905047) (lf 1116987273641295877) (lf 14429905047) (lf 14429905047)) (node (lf 1107986675685277846) (lf 7527091331768779194412) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 66526426865689) (lf 8486466146488078221370) (lf 66526426865689) (lf 66526426865689)) (node (lf 8121131097) (lf 8117288046444081840142) (lf 8121131097) (lf 8121131097))) (node (node (lf 10403111055) (lf 1144026464464650316) (lf 10403111055) (lf 10403111055)) (node (lf 1597507) (lf 1008901980485484590) (lf 1597507) (lf 1597507)) (node (lf 140202833862871) (lf 9150593980134220103758) (lf 140202833862871) (lf 140202833862871)) (node (lf 3260681) (lf 936830091722735636) (lf 3260681) (lf 3260681)))) (node (node (node (lf 598023) (lf 3408207) (lf 792721499508572192) (lf 598023)) (node (lf 3959808043) (lf 1116987273641295900) (lf 3959808043) (lf 3959808043)) (node (lf 121510062301325) (lf 963882476215304244) (lf 121510062301325) (lf 121510062301325)) (node (lf 811083) (lf 1130524462681915412) (lf 811083) (lf 811083))) (node (node (lf 3288473613) (lf 3408255) (lf 8560289146082511536176) (lf 3288473613)) (node (lf 11215841098488869093392) (lf 1144027563506122780) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 117661905731730) (lf 1144014369366638646) (lf 117661905731730) (lf 117661905731730)) (node (lf 679987) (lf 8191048000041778364428) (lf 679987) (lf 679987))) (node (node (lf 14563877015) (lf 1144009971924451374) (lf 14563877015) (lf 14563877015)) (node (lf 1116994424628641944) (lf 8486340038001930223660) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1117015867454455960) (lf 9298276008120105762874) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1121531562716496056) (lf 6936651393026784149524) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1297089471455625232) (lf 136348368306260) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1630279) (lf 8264979110216524578862) (lf 1630279) (lf 1630279)) (node (lf 6510321753) (lf 126450683035732) (lf 6510321753) (lf 6510321753)) (node (lf 3293463) (lf 6493974572352735019030) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1646745) (lf 3227993) (lf 8117459193125526880288) (lf 1646745)) (node (lf 90673421238059478307651596) (lf 100059182432284) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 43435743043599) (lf 138546787287092) (lf 43435743043599) (lf 43435743043599)) (node (lf 893005) (lf 1044931877553332272) (lf 893005) (lf 893005))) (node (node (lf 1543675923) (lf 102263641554972) (lf 8117504244514963456060) (lf 1543675923)) (node (lf 12550824099) (lf 136347495645212) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215151126) (lf 9150620988537844842550) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389566549) (lf 7231916387398939181068) (lf 8389566549) (lf 8389566549))) (node (node (lf 12550627475) (lf 138547391594548) (lf 12550627475) (lf 12550627475)) (node (lf 33539064504365) (lf 1008900880974118956) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725718605901) (lf 9150548943038434689100) (lf 68725718605901) (lf 68725718605901)) (node (lf 1139548161054572732) (lf 6125039689778361270292) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 29140078370853) (lf 123154362794074) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486466157489772093574) (lf 9298086850338686091310) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 123709890896033) (lf 1117010363385856086) (lf 123709890896033) (lf 123709890896033)) (node (lf 3391789) (lf 7674674279463350894614) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1204363) (lf 3408183) (lf 6493974574551758274586) (lf 1204363)) (node (lf 8486285992611741450374) (lf 1117019159478976517) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1663051) (lf 9150620984139798331438) (lf 1663051) (lf 1663051)) (node (lf 108203214782563847118798886) (lf 1135043453861691482) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 24740957921293) (lf 3506539) (lf 7674674288259443916838) (lf 24740957921293)) (node (lf 8707709976289488437388) (lf 1135007169977434140) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1712209) (lf 1144050653250650164) (lf 1712209) (lf 1712209)) (node (lf 8523735087) (lf 8117206980551277395980) (lf 8523735087) (lf 8523735087))) (node (node (lf 1237015) (lf 837764092583575557) (lf 8560280156475442823248) (lf 1237015)) (node (lf 31339772698647) (lf 819749693805723692) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076770979996205891734) (lf 9150512904345811009594) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712130743) (lf 8191345237617185357836) (lf 16712130743) (lf 16712130743))) (node (node (lf 51129237020685) (lf 1135009369000722437) (lf 51129237020685) (lf 51129237020685)) (node (lf 1432213954964701238) (lf 9150620983040286703660) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 1826911) (lf 1135020364117213262) (lf 1826911) (lf 1826911)) (node (lf 1729451534465302624) (lf 8560081965106489327636) (lf 1729451534465302624) (lf 1729451534465302624)))) (node (node (node (lf 122887) (lf 3547567) (lf 8117414153830718210074) (lf 122887)) (node (lf 15637749927) (lf 1144052852877934716) (lf 15637749927) (lf 15637749927)) (node (lf 100344827939109294114947140) (lf 918836583665713204) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638257833) (lf 972854491970469900) (lf 15638257833) (lf 15638257833))) (node (node (lf 11745239183) (lf 3449251) (lf 7674728336952530599984) (lf 11745239183)) (node (lf 131403519221903) (lf 1008918473160097820) (lf 131403519221903) (lf 131403519221903)) (node (lf 941365585509941392) (lf 9298077847537477845046) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7047094321) (lf 675616914080448524) (lf 7047094321) (lf 7047094321))) (node (node (lf 2214797335) (lf 1135001672419213319) (lf 2214797335) (lf 2214797335)) (node (lf 1515577) (lf 819749696221659180) (lf 1515577) (lf 1515577)) (node (lf 123709622509769) (lf 1008908577555562554) (lf 123709622509769) (lf 123709622509769)) (node (lf 113643491687329514818043960) (lf 8560081961807954444302) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 87971266216078) (lf 1135020364117164037) (lf 87971266216078) (lf 87971266216078)) (node (lf 14161584323) (lf 1144009971319865390) (lf 14161584323) (lf 14161584323)) (node (lf 17114603743) (lf 9298194954321929224270) (lf 17114603743) (lf 17114603743)) (node (lf 3162383) (lf 1044916484390240276) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1187975) (lf 3375445) (lf 8117396142730743578656) (lf 1187975)) (node (lf 12550774955) (lf 819750793317302300) (lf 12550774955) (lf 12550774955)) (node (lf 130306960629901) (lf 113255335444532) (lf 130306960629901) (lf 130306960629901)) (node (lf 1958125) (lf 1130525562327777302) (lf 1958125) (lf 1958125))) (node (node (lf 5436219409) (lf 3539327) (lf 990893079265787960) (lf 5436219409)) (node (lf 11879686313) (lf 126450682986524) (lf 11879686313) (lf 11879686313)) (node (lf 102762974726248130400632852) (lf 9150548930943806783542) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007251) (lf 6789122472035066576908) (lf 2007251) (lf 2007251))) (node (node (lf 12416458905) (lf 5637570565) (lf 12416458905) (lf 12416458905)) (node (lf 94905178124558541550665754) (lf 918828887621337132) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584825608357357961242) (lf 927853679464792140) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007707) (lf 8559964871516177481748) (lf 1007707) (lf 1007707))) (node (node (lf 15100813457) (lf 139646903238740) (lf 15100813457) (lf 15100813457)) (node (lf 98530627489893313900199942) (lf 9371783754641110941742) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 53332287299617) (lf 1035951066443415636) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522845) (lf 8191075027137100775446) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1812045835) (lf 3473755) (lf 8560226086891635212320) (lf 1812045835)) (node (lf 97318390292621) (lf 5637570588) (lf 97318390292621) (lf 97318390292621)) (node (lf 100949364644899552838074382) (lf 1117010363385823284) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7315497005) (lf 990893081346408504) (lf 7315497005) (lf 7315497005))) (node (node (lf 10403094675) (lf 123151744991237) (lf 8560280145480326545468) (lf 10403094675)) (node (lf 33538661834773) (lf 1117015860944044060) (lf 33538661834773) (lf 33538661834773)) (node (lf 119311441748167) (lf 9372062982216054931510) (lf 119311441748167) (lf 119311441748167)) (node (lf 2040053) (lf 828739301411323916) (lf 2040053) (lf 2040053))) (node (node (lf 18143888236557) (lf 837769590141796357) (lf 18143888236557) (lf 18143888236557)) (node (lf 68723570860077) (lf 1144008871808499756) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725987057749) (lf 1117004865827717196) (lf 68725987057749) (lf 68725987057749)) (node (lf 115457101795695841518534718) (lf 720657308400746516) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 11611218085) (lf 138547391594586) (lf 11611218085) (lf 11611218085)) (node (lf 5973286983) (lf 1008901980485746734) (lf 5973286983) (lf 5973286983)) (node (lf 1013431976714764448) (lf 9150593984532266614870) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3522861) (lf 8117414151631694954518) (lf 3522861) (lf 3522861)))))))
set_option maxRecDepth 524288 in
private def p32543 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1094897501da03e3de40c28edc9eef095c89b4edba03a3b6c0c28f76a4df09f4338526d899a16bc2af485b9152216a935cfbf1e2206448385269a4ce3b840c29022a4cf05f40c88ecea4cb1d8412b839506b9498e4028830a2bb457436c480191aa2002930c34d0669497e1a683b2a4bb1c742a0874ea4b70d3438f8750911f223c45f8858a4b31a5c30e47b591761ed402e525782aa01ea92ac5030a12071a929c14d0bc2100c917c1d7245e14ea43ac8750f9f230c3e752518a9601ea927c89110fd488e0af92229163232445886d8a49b0744916d22d0fa51f2e46287caa4971f940eb524986f62d52921c56d2485491e40788850f8d49166ea85891af5490e2bb85731ad525264ab878f1291490607b81249b4b36942d085a30b4a36aa6d2cda51b7616b47014da58b5e16c46d2523f9b5a16cc6f9523d9bf6169c6da523b8b5216ac6d15239a47248ec6c385711bc548ee2b4856b1add48e670a8d810afa376a91bce2f1c2a16bc70052358e1a1c54680523385d20bbc61d4821917e2082459c8bf11661b62409c8c9102521de45d8876a4631f843dfc8c30f7d48be43b922d91761f92908d22d242237e2916c5af0b6636ca915c70d0d2e147c28e859f07ae1dfc8e4861ca45322444185227872a34028dac71309ea46d430e47bd918a1ef2912c161244703bc03d5221872e0e645e4521f82c61d4290ec7bd118a1f4290dc85f09bd486689d881e8fdb22ec3f6521781ce01ea90ac16300f5484e1a6847691031c3c2d784cd0abe2204444883311ba0d8432a877ea42316c46d4414f8282053c27b520f85f20bdc216516b8eca45aa41ac835107e220a906c7650e421a8c3c151f3a3e61e0a437c8bf10dd226634984a10cba226423d485d91122172902d2050d023272905c0f300f545a63b081710af245a2904c83f1069481e16c82c6912322a444852058f1a327c32f879b1922480e2df8786a35b1d841cb91aca403454446351ff899a16842ae51f98ece47e28dbc607236d47f61ee861ca3f706ec16751f986d61b843ba43738ece0bc41b951f79f76064c83751f5882e01ea44cc8991192215a414c88510511ec63d887f4a3e71b9c1b551f182be0d5a8f7c38d22cd472e1c691ca913b227432e51cb8ece1de43bb8665239547b61788476a3d71d9c131836ea3d3098c33851e7818e12628ecd1d910dd21e646a8878a15b0e6c10490aca3cb1d9c178836aa3c70b441d545518ece0bc41b6454d8a9a01dc2a851e18ece1e228efc38d0b2d47763b38372a3b71d9c3c245218e5604dc19e451b8a421b9428d51d9917e23628ebc433086200aa310c6070c41475635283ef23a71c9c31847818e461e028e8c23f047218520f1c1e306960eba44bc7b1112e19728e7c5b90c05473642a88890ff9472e370836a8f5b1eb4440487b919221ea216c42f085a00aa260c4c110f547268e088d890a722a442951c78cf2128421080a10885462e345918aa38b132c2b8855ca3871c043408614905b031c3d5c26305951ea6342918a88ef1cac09b8336856b181c41688310f521eac401888d113a0ad423b8620900f1bb4291447788ee19723d7c7af100d46ee17891baa38322fc44751bf84ae0aba8dec24f05a60aba8ddc66b0cce0e341b55133a26619728dcc39122cd46de1ee8620a36b22444548870a3671dfc8cf82aea363197443f88a9113946be335866706d5451e8a3877ea35b0bbc1ae51ab84ae0bbc1b251a9899213d28d3c55d0886469643c88d5109d468e36086bb21ad468643c88d5118d20164548804a33f201445488daa33b038c07283b2a33708743538220a333012c10e86a722ed1ede1a2805d104e228c3db519785ea1bbc0848336a32b0eec1f946238096188c15e821e815300d414380a8820703540e7410182060404377411d806e0472896c7292259464e37386ed0a3141d627e85050ddd41ce839907507fa41e28c8c10d09ad41ce1ff840720e5461631284112309463e3138670a31b01341e0842b07e10976025825b04ba087a8c5c76704be19c28c4c6a5085619c2148c035052211640565185809646128c3c04b047a01ea08bc0ff02b6045a8c2c22100520fd2289c5130a1a1bba8c1c04d082201ea83fc6bd0d8241fa8c0c7650e421bba8bfc28d22f145f607f8116a2f745e4055868b052d45e601a80a88da31b5436886cf0cba187c44c88c911191fae46287eaa2eb012c8ba51778472012c0f48220a2eb088400b807aa2e7012c11d8222a2e31d9438c916aa2df12dc03d516d8eb620ac41987b10f5a231c440855f0ac21b1c326876aa2d71aac3c1516986c61b5c2b151678ec61a043808774a2cb0d4c1aa807aa2c70d341d75161883601ea8afd15f0ed6231c3d8882b115e0d7432c86d8a2bf192c32786d906ba457645988bf105d456e07e811aa2b31fe442891390cb611128abc06f0a9d4556264852709e9454e356849ca2a32354415514f83b204ac0e344c18f52235a25dc4bb00e613028a6c1370391452e1f4802aa2931d9c12f838b06dd44e633f9138a28f44f41b051458226137a8a1c7d311761f0a8a0c72b0ddd44fe20a874ea27b235c89dc8c9105944e60508278a26f0ba41ae51358cba235c899c8c911311e1e3b28786a2630bbc1b1512f8ebe132c2b9855c91a72354469512d8d4e086c318512b8e4a1e22894c3dd08f5) (ReplayFast.packedGroup 6 0x181c38a88b2a36b1a848da532d84d20dba22dc45b0ce14cae42688c6a6531ed43e1532780f24c9603a8556a647196496a532185de0d7a98fd16d06bd4c7640d86d8a63708f411147658cbe19943b253198db61b848d78782a62f1aac1318764a62b01bc26252dd89924b72989c6850c354c461748362a61f1ab4338530d84be0daa985c2310f6d4c261298362a60f022c8bc52f78e364bda982c3ef09254c0e31d874ea6030efc1ea52ff8e424bf63518788a5f71bec45952f980420bea97bc63b25d718a4317865f0d4e4744975821ca5eb1a9c31452f38dfa1c6c31d868122ce490430a839106a64bc60f58200a5df044c1c384e30ed6219c46752ed8e3618ec3a787510a4a0d4c27a83d70c5218bc32f919b25d707a430a52e987760fc2973c59125714b963518721081e107431452e38a9219043a740bd84ca02f416552e1847e087296fc3870ed54b7629584f4a5b71a043808772a27f191489f43d38d060f4c30952d99162235a96bc263059d4b563d6889ea57f1a0495f52d38dfa490420e8752a5a312d430152cf83ca4592966c24b0c914b2e16582cd04c20882964c4f510de21f23d9c80f0f654496131836aa1d31cf439c90e8a1cb449487251fd8ae247f444e52c7895e164430052c591ae21ec44e52c3a3421daa960c67d0ed54afe3808612a57b1c742a392bb8dfe1d4a95cc6870ee54ade257842b09254ad638c8788a5631c4c46d92b111b14ace16e82db00f54ac6448886f116e13d4957c633255b14943ab47818d561e02955c6ab0f0d4aa63558788a53b1c8c8b55259884a4964897528790b621fa939c6870ee949b63548780a24b1cec8925267899a15dc211855ca4c31aa42dd8788a4b321fc42d847ca4831bf43a8522b8996488e212855ca3ff0b8416f807aa3fb136c8f9c84310f947161248648a37b1c64354878890b3216443784f4a36b093c44244958cd212528d9c3bb07e946ae0a587b6913b108c44e51a78eba48aa15ac6a1056922662108898a3231d748d9517b8ebe469a8afc75b22bd45a630391b4a263108c8b448818ec222027bbc03522f5235638991fc8ecb1d948f948c98c0e4a72462c6e524e5230e0ca9286917f064c93348bb8ec23dda45cc041248122de3039258916b091c91148af85e24982454c75d24d9229e3af91fe91471a548de48a1872a46aa44ec75f2389222e27e919086c31d841b04115805e045230ec6070c3907ee01881fa83fb00c40fe41f9806207e21e5c03307950f2601983c8879b00cc1e640a7805a029a051c02d0145029601680a4824b010409241278082049a091c041024502de01f80b6817300fc05c40bb807e02ea105c043041522263b0913087bf01141ef461f8c0e187a3fbc8c90fed21864648860909b2354426486b91aa222a423c8d510d5207646a881c8f4b228c3d247f391461fca406c8a310191f1645187c4907f228c42347a391761e8a3f8c8bb0fe11f4e45d87d2904720fc411481b907e206a3ffc83f0ffd1f7e41f87de90e7222443948679112219a42ac88910a91f7644487dc910b22a444e48639152229a40ac8bf1029210e45f8862907b20f4421484b907a212a41dc8851075203e442880e8fdf22143f74841918a21023d0c8c30f4120de46188368db322e436c489f916e1b6244dc8b50db1213645786d88cbb228432e47bb913e19723dcc89b0cb910a6426842880bb1eec02e47b38f7201723d3c7b300b900463d380108f4b1e9400847a38f4600428a3c3990d3e1d740b88257228d0d763b0835c86cb1d841b2435f8ec20d7a1b1c76106c51dae3ad876a8eff1d743bf45618ebe15822b2c75f0ac915763af855c8abf1d7c2af45638ebe158a94dc04d25351e063b287808c4708ec3115199847246628cdc04b233502a607580a8a32b01348ca482d8d5a20b208bc037022d461611f9184a2fb00dc8be429181da0a428bfc08922fd0876025821c843f012c10f422180960882112c04b04490fd602683f487f301341fc43f3809a0fca1f8c04d07e10fde02683f68f0b1d943c247838eca1e0a3c4c7650f1144ae3b2912a8447012c11147778ec61dda057c035015d02ae01a80aa823700dc08d40c9808e03228adc03722b504e60248138815b00d405640b1806a02c208cc0370231080601c820087ab00ec1ea436b8ece0daa1b6c76706d90dbe3b3836e86e31d9c1b847798ec61de23bac7630ee91dce3b18772a5331d6c94c52958eb64a52953c5530c051e863d08010a54b024c33852a387ea0f0c37752a184d2099c377929f89a61354015529d8d2e187a94dc3c107e54a663af87611a894a5e1788520a52b1d7c3ae8e22a527013428d52918e1a1c3c703513f8dfe44fc309528f8e3a147436f87528eb316ac2d28db28eaf1d5c36d8758a51b4944302528b9e1e3eec0c8906ea513103c20a83c4a4a31524928527ba4f62b146b785751b014a1e0be81911da94a160ab81550ea54a0e2a58602a0c341840ca81991d7141867e781911e3d413e8278f87060e4182940cee31efe067c8374fc39f923cb42398fc2a4ff18140d785faa4fb0124025833ca4f749ec2c585791bb549ee571857115f10d4638f835102560cda93cc399072a2642415c6070d361c5441552778e3e498293ac1e1076520ae104861e8f631ec441552738dbe14043a95271902e1fee45487faa26f)) (q (ReplayFast.packedGroup 6 0xee41ef83c9108221122e0c5c124d9160e2c49239248a15fc2c18d688b13490c91c4491a4f61244a37858d0b122af2a37c49115b6163c6b444918af615cc2bb8ab88917122c248867085730ae415f867084f700a41f5821e84e709cc327827aa5371044312929aa8db0fdc1fc8073004603228abc07322ad51ae12582430c2950de06d9436a8d34b542b1546781220ae4064516181e64582a32c2bb043e00840645463810602da45fc8bf1d4206047565461827a03dc091545f90c621fa14ec039006a0a72a2ec4570155516e00d805f0155516604380c8a8af058c2078556a8ab1f540925453910a20c41b154518bee1dca0acc1590239513e0d2944d8fba20caa25c12510ea14e2a24c0ff0235511e0608498a88b0d8ca21c65b0ac551068f984dea87f1684266855ea87b1334997543b82b60472a1cc41301da114c26254378f6a492a3d9c7b305ad48fe3bd8da5247d50d6441920906bd50ce2128560a863106ca17c0f3098544ae35485c7225550b62d785a51a6950ae69985a91a7d50a632f86650595509e3428612a84b055c2848138a847055c284840f0aa550860f48200a83f03ac8bc462f84760924317541d85ee099c1b552e18c624b84314541b8c3609143095419895612945f0541782ba45f2a0ac7190f05504e07580f308c95046024804703914db62668564a6671bf49b652678e3e0cda41ed2670aee4cca008c83d0021235630388d4a8135024a02c32114e6501453a879714e2503e2df9340a81b1aec23d51e18d52171c8f0540b8e2e2132a04ca6d0f3629cca02876514e9501e391878490d721ac46354058f2a29b4190878d14e5500e1f787270a315006044836ea7ff0e348f253658ece4d929fdc5730ad229b41908a72a7f3170c09b851aa7eb035c16b80a30f7a2022190c701064147f639386288643459c340832094d7225c3fa48ed8b6e4bfa475c88511350c869738a630ee629ac2118a6709961d7c2b3832114e24f94475887f0aba167c3c88a7525fe29bc303870711360e3452e82e914c123ae9738a6314d6108c3af832111d629bc538879114ea1a8c90148eb8cee181c347888507222904129838d14c10c869f292e714c6299c9fa856714d61d7c26584230d021dd41ba88ed078e23ac309861b0aba18cc31d81f310fe21f43d68a6f1122205446e86070d1e0c841c68a6114ba0ba444f830f0e260cfc53485410ea50c8630393e50e061c6438f88b30c3e29d452f83210efd23b69738a630cee4b9c53193f514d6108c53384cb0ace4f94475855d23fa21fc2928853087e127c25088ed14c94d5638f935491db16f49fb48eb91d623b42cf93f914d21c742a087530e9e19149fd8a750b6229948b293fd83be4b429fdc71d0f094fe62cf85af0b5a29d48de8a64a7ef078430153f58d021dca9f9c2e710994fc642d847aa7df047c19453e5a7ca29729f6c33f0a4a1d4a9f5c3dd22d14fa60f9861aa7cf094c1ae53e58df6299a9f1c25314814f8639486ee86e307a410e41098dce0dc2083c10702124f7e3a387410ddd04a6012801f02524e729eec30703f14f6e09c87c98212041c377400d801a001423980b907be212c3e453d9842e0b1e35382c688d7197c334846488c711ac3318462889f117c2278670a7af0bdc13383708f9b04541a188290f994f563428614a7a7055411e832f06ad474e2a6855700ea474c32453bb8cca19bc233449b883a4eea24ac49509354036022804120194f4607984c4a79f03b426153cd8246002c10553cb8cbe19a423353c980f201c426153c78e4a1e12403c72b026e201c29053c58e521a9c10d862a8677112c22c867086670cec3738332a787120c06453c1821602241b3817aa77f224444d53bd82161bba9ddc74d0c914ee6273854e865b0cc419686eea76f022405541018202046a9dacdcf0f22374a9d9c63b23654ec603e80b9014a1f063de87c0a75f01bc25f53ad87760f529d5c74d0765452e94f939d0a3204cc8a553a98e3e0cd28fac03b23e94e9e26b86eea74b13342648ddaa747457445d53a1810602e29cfc4cd099237729ced29f0a394bbe37c92eea7371bb428e51b3881646ca9ccc3d709f54e5e3b382f122814e560ae811ca72702840d442eb85d607d418a539184c60dca9c7c52702264e3626484dea71703a405853898d4a0864318538781c202c29c2c69f0efd4e0e40a8310a703044c188537f871a15429bec26322d61b9c8ee537b87124b0637b92c0a6f30bc49b4936aa6ef0db41b786e70cd61e0a9bac42308894dce08984e2a6e321e43ec536fa5420daa9b6c689071e1dd219ec21b06794dae3928782a6d319ac8ee53678d121dd29b2c2f10ddd4d8e0f983c70c354d8634483910ee9464634f9190a6bf1a9439383ef0c514d7632d8364a6b71b3c3bf535986f622ea98cc38b26191d961c693190eca1dd29abc72522d54d561a686fd0ea54d4e179821ea6a3096c165534f84b619c29a6c4cb0abd4d2e1b386eea63f0e040b8931ea6934a841b851af8f0a1e1c37391aea68f10ac982c6a526094bde37f92f6a68b195c2ae53318df219f4998534390c221b29a0c7190f094bb637f92eca67f0e5c1c0933d82e2220299dd2b305954ce616c83b0a5bf1be496f533784be0ebc1d8836b06aa47fc37092e2a6071bfc98153358a5613da999c67b25854cc61c2876aa65f) (ReplayFast.packedGroup 6 0x4544a225589821a05eaac3d54b26e34dc40d3558590761f5aac1d0db28763ec2ac0d4ed2a951ff63ee87fcaaff21e42b1557d905e55ee2b195798cae22caa97c575207251247d3429baae2552a14bc25b053654bc8cc8296aaef1c4c45955758c0e1c1ca8d555989961a5412b87610cee552caac86cb0daa55c2ab9c52b09bd55c63b0887d110622cc904865906c955be20a83d4aa9715c4aa5556d884a158aaacc57108465562aa7c42b2a9d55ae130821703e155a601c803505294cd63849334aacf105c1ea55658856119aab1c6d51109558610a939caabf20643ee81a6aabb0dc40e2555b814219fc13b5559a362552aaabcfb11e1206448335555833a067c8335553961618d45835551884a1592aa7c4af093140d681a81851df5553630387150412538aaa5c4cb2a8d55260898fb0aa8f108c2b15545a4f602aaaa1c42b23cd54f607580b0aa77197c3348460a03f54eca9e8195203d550631d953f8e3618aaa8fd5132a3e0f52945c6ff0c764bdc30a861908160eec34183d4a03f54f40c4901ea5034a2c940819503323abaa9ecf6503063de2a9dd05b1f3605f481a5539809a0fb4015553785e211dc94b823d043d54d6173951a9cff03b4a5142c784360b1a19ec729067939f673f8e7d109954ce2c585751b050a6e14d947f058954c62658562aa5f0a6ca3f9350aa5b012402381c6aa5752243098411283554a631f82410c29549e7108dc50b5a3832a92ce1d1c1216b46e0541ba836192430955238aa6055c0b18332aa3f544c03c84172a3d54868e8821eaa3f080430a551d8cf209daa8dc75f099622c2a8cc7170c0e0f74a15889f064a545e43984faaa2b16f406381c4aa27186ca0d8200aa23224431051e78d5a479aa87c26323b91976211865d110a482443f9130aa1b1fec44286b304ed542e3d68560aa1302240574781818212522dbc5b70f01541e5708d6d01422deaa82c11f0381540e10c81f0aa031a2c234516f897245baa29c76128a553fe12f91e4a9fb44b49e283f188220fc2a7dc65f0db61e0aa00c75d0d3e095c1cc8885106221fc1b286d70ac529ae169824f14d609da045c0af011650028fcc68904be47e2a7cc7ff11a151ce0f083b0a7cf0ba41bb93e6a85b0cfc1d6542b8c0e51ca8e9c41d23a5452e2e1914aa6931d9c9a4536f8ece4dba8d3c607234d1f360a387cca5431d9c95052a3809a4a8a44cc677113145ee211917aa49b03ec926531fa85a50aa006c0d3001904a603481288937092c24d50e98af64c7a872d0e921c953d617794f486630554198524381a6490aa32c0e528c94ec606693b0a7bb08c49ee53fb8aea4fea9fec5bd27f94b8e38d92e2a6730e2c99c54d9882a154a97ec72125f9524e20894d8a713106c8e2526d8bda49b29bdc24b2925235634c88d4a4731ca49c448c98b1a4dea45cc70d119122de09e88b8915f1c3445b48a18e3e22ba445c76111410efe1df888a94c350245304371810e48e211cc23906e1519e0729466a8b30384a2c52e988164ba28ccc1e9233146562059194a9ef1ab406382cea9eb094c1cb835ca9e705c42b054f18b621582a77d4ef0cf22ddaa77d1b90cea378aa76c83506c553ae260877ea9d31ca431852fd8b8a4bf2a73c41d0aad48561239214a9cb090410054e39162207c19341fb83f60f52a70c0ed01610cc619883570e3a04e2a6fc07900ee08740128138a9bb01040a187b4a9b71bfc30a52a581ca0324a3392a4a9b318941f954d78cc61262a6ac5410a35534e3568496a9a303aca5146238042188c93d54cf8cd619bc24e54cd81da115c9db549782ba525c08c54cb8cbe19ac14b480d901a1f9aa4ec56d293a2bcaa64c0e7019145861249160812f025c04a8670a98f03cc12482e2a98b03c4262521985de0cac90c835ca987196c32a885b112211ec35d861c887f108421f54c18dfa4b9aa5fd2df05ce4caaa5ec6df0dca1d4a462c51b0e3a231428c524b819e492a166c7bf0f9e02e40028122858b0b3433582c485671a5415954bb8c764f12a5cc5c71a3552de3408778a96b0bc498c54b38d06119aa58c6ff07761bbc17b802aa94b0bc4a5254af85e24492a56c37906bd52ae07494a3811245e28d9c1e1294615b68d985690ade15b457154a383c2528ca54caf31baa529e2c68e14a94b0d3419b54a3a93a161ca50c5811bb5527e37286df0e9d527656d857f15f1526e3ca8b0ea36746cc580857315b946ce2bd85751bc5463624a91b3291246343528498877b0f54a4483bd0925526603c80750a9d4ef61f8942107e9043608693bc83f71a0c30a400f801e07eaa4bc01d002a057420c807aa92b103c03d545d881a120c1f8482981da51721a3c829068d0a7e2fa81610aad0a5614a8665053d4f86012821d043e0bd49f0549382c61d341ab5491a45a075aa47d427040152360b1874d083a154aa45c0e922f152261dd840b07a9029620a854e80ff01fc052524d827e49340925487849601ea11bc141046e048c1a2948590521f5aa41c6630939520603e80cd017151fe04380e1015551f61229182a8f71aa43c35479802a007403d54778026006c03d547580de01cc2ab54739162223431054718e3a1c6c1fa546f896a4942a10c6a50c5549ee045808d0ce149b620c81570a0e153a922c2392841490e23980b8a47303848bc4845806a03a403d43c987f6))) (q (q (ReplayFast.packedGroup 6 0x22f442f887d09b656fc1e3941b2a26184c039841b004218cc8bc873f08ca0d042158c64ac0754d4397c7912bea39a43978b02abeb1e9473482ef0e161d84b01920d25b6159ca9a8e11190a2bccafa8df2a5d7184ca4492eaac2f1d84574873318f957d608986072c5d54d639195f4aa330df4a7a429785b20a5aa5cc209105e208419354438aea1cca9a2c8d90efd4cd61c883b0a533044c426961e9cd31e949bf86f3195a1c2c734877b241a352431a92991a6a14ac99a92ab17ae20ac448961711820d0439f53358a56132434786350b3e45a41ee94b8a53348346a486070ef61c8c69f916b17ae20ac44695352c2d39a63c88d4e8fcf170c06396508f4b4dfcb2692992c86510c1778797266a38520eac6090c1639a402cc7a500b1074e46588c7116621e49a240598fce074c02c81d4aa231a64a8c5443a6fe510c1cb87971c5d21c6a888870ac8f591c6a656518d5a4d7c1f79153299e125421582cb08364f42b27c12d29cd59363cb8cf2a887510c679564b8f2e588ab24c70b041220ac39d8326a45318d44459229105558f6162823f2595510e3c58cf4a5334a64b1e9643294e165c743937f0de61e5c6798e1516021c2c2658171116655c44179442ac8f1e2c6a7533589961c2c379920d1c4e55d4436888d117a18d4ad7882b183645ac95587230b3e38042959335063e1cfab22c5c71b7158f69bf963d05de590e3cb8d4cac7b32b41748c36ac7705c4a21d44306c95896a24811b05f20db2b0fc8110621581635485c70f0d579e94f95390a3e539c314537f8f224dfa9f5c86709bd4dfeaf396250996587cb02937f0eca1c9469a8785241a1e0c295859f1a921a34354863527d6346ab02d61f0e5658ec9ff876504d2099c50d8a1d253e5812b1dd5e70e5657d46a7561798921d9464a55e7ac4a58ecb1e95e70f2215d43af8e03192a1c2439955e7ac4a58ec2ba81712c7a132c3af87250f0a48342cf85c70abe21f4421886f2c2e1c1c3998c7d2bce3192b1dd63d15d214acb1284cb2c762ba43928785241a1e0c2cf85c715fa1a34567863527d558f6b12963d2c861e44397c5750ebe32541bc872eac871cacafa564191661eb432b8562ac7f025c0bd563d8e5657d4b1dc7911605558e1be82530cf2558a9bfcb031a9e52d49bf55df8e52577ab1cc2e906294dfe396854d2c3e32546a78b9d1c06044c1c1937f071a14aca248faeac6f0b4419f83b2ac6b21844465625ac4a580ab19d29f0a3d58963928783241a1e1434686a90b3e57d4b12544da89a069ab18c7092c5f1bcc264852b2437213490d5559873255623bcc6890ef158b643e855cac57137c8f9855cac53479c33782caac4f1d74303869711d558967088dad1be60f7431a84c90a5645a2a48c0db2921587e3cb961f2c471e44717561f8f2e483471386070e4a1e0c3548db90d1a4d5c60d8e150ebe1094b0f8d4d296a4de45cd8167049e19e4a539621a36255b2b0fc7970e4a1e0c354920d1c4e18d43c28e1509961d7c71387070c0e36e43798c9305d217144588e01111a2352adec1cb07651cc621295bc8e5f132c37982e90e66044c397873109be569418847338996044c37982e902e20de439985630cb6195c8ae8362ac3b031c0e3561b86da51247d85549870e5522b0cd4af283a087ab0bc6f3191e37f40899572ac2b1474a2b8522913f095c1b1473385d21bcc43e88830f5a210c40a920909be0c441b187330cb2227ab09c25b05b20b1aa32c23b28c95846077960f84760b8a62dd60f18b5564e1799592ac1f1284632560d87de1c9c35292e0abdb182430595ecac1716c49155609893e479ab03c3d7225957663b0913b2bb122060b885751101581638093648983130491156038f22385ab00c1c70386023c06455ff884a46d2afec07d019a029aa53c56d294e5272afdc4150aad57e6208851aabef1b7c29155998c0e1094acc55f58b8a1e12aecd5d9116157ce2158464abcf14acaf355f1812e5622af7c19d1d8d3d3678e93b11e994fce38593f2abd315a4af4534f8d124d3aaf6d5a102490a6e265829aabd700ec01c861aabd3168c9155573899255caaf3c3dd09e957960f48298abc7181c34c8425110904d609a84d5021d57863948334a2bf0bbc37b915eaac7558c1b155438b7a550aaefc6a50c51577637b875b2bb71324abb55d98cb21b541ae515f8992457aaebc077097d13ae27588b2abab16b489b55d38ae64d32ae8c54b0a8204e2a98c5732a61573e37f9512ab9b15cc2c68afaab97061477455c9822625eaaa1c4af2a85571e9978b08ab8b1c6c31455c38a4a137aae0c6e10dce1d52adfc5ad245556f63508884a2bf1c5c8af55bb82e255b2ac7d15110f2132c0b8958eab73012c0268630ab6f082c3f987d4ab6b01e410f556d899655b2ad9c423088556c610488a2ab5f1a3c31a87070c3d56b63428616a46300cc016844683a348c40e855ab8d06184aad4c02f0066138aa8bc8110c0e1c4c42647bb8e26181c21285ad07ba545c3dd55778c0e55daad3c71311d556964338818887f128421f55a39122235207ac0bf01e956863d287d4ab3f219c44f559d8c0e1a64442559b906a0d82accc699112d565e2dc81370385565601483d12a25564e17a802aab2321ec89d958f8ac6196c1b055758de655d2ac6c8551031562e044817aaa9705c4aa5544590f2) (ReplayFast.packedGroup 6 0x59dc6fa84c914c6297414b80591cc64c5c408915124ca54d490186ab180d398ea9a8c7a9beb59dc5318a5d052e0164379870b05de1d84731858b1cce044c98b88111032213443386071c9e4834a9a8df49ccf0a5c02c86f30e160bbc3b092030d461aac64396751769398e52e829700b2538c62c93171022454490192650d562f92531ca5d052e0dd41bc91671915297614b8af900b21c2c177879d064654d457384c90a56459c96d83750722159c5288a8306825a6c1ca968d06410a5e177870b052e1bcc733964100b2538c38582ef27e60e543b0944314ba480cb3b4a5d8d562eb214bca631cce0164731829707222974b3b53e3a65e1ee252ed20d09961bcc38582ef240616fc0f086ab06424f8c52e83952b020d04aec8167103e4fba531c05909961e7419185bf29c61bcc38582ef0ec24bfc9558ac12cea298a733c37500b2398e14b879d2d2616fc19142978f3a59241914059acee0a5cb4f94e30f220bbc02c8d83172a2bec129858b191a4c5c40b881110a61fec8a891c72ae60d8c6da9683182d14de360955a80b3172c14b969f29c61bcc3c8870b0e5a0bbc3b08317099654cc21185712c8224544888b0f14b6078433b87010d02094cb3e95810682059c0ba81730a6e0e54190951515ae128434988eb0c12182c02c8e671cc6595caeb946a8a6f0d0412986f30e160bbc3b095d92d360d7440f85370a5620bc19495ed11655906265876102e2552c9919580aa67132ca7186f30f221c2c177876116d62b1c129953302e2590214bc791052e46e471142978f221c2c3b0829707222c3ca218ca0ad3f1e44b5083752d3e0df48b38ba8ad430dd43c8829715f60de46464297a9c61e4438582ef062e5a7c9f98395052e459c614569fa2ce2c3ab4ec139003e041406481c4ad371bccaec93e7117a20bc39f88430c66136c1e392bead271e143c386db0cbe1dd2b24c4cb0de616fc901953525fe4aac35496932d3615c4b248607184236fc1ca85ad1d115a6ea7186f30e160bbc3b08beb2cea362aabac4cb0ae6074c3b5864b0c9a22cc43e912eaaa7181c47554e38f2e59dcaa994e3241a54d437985bf25561e1436d92e72ae9554eaa99676a7c7095c9f15553a9c64834a9a85bf24064aac3c286a90db64b9caa954e38f2e59dca7187912d32388aa71d6770ec2538c38594430f225a6458754e38f2e538cb4d96770b7e1e1436d92e719155a6ea7187911919538eb3b969b09961c2c17785bf25fe4aac52e93f3072a1e145de86db25cd2976379870b05de1d845438a5d0c0e0824b2883950e76538ab4dc791194259dcb4cc59125b55a5e12988eaacff21f444188b3241219641b156778f3a0c8ab20c889105e59044195575acee13246fc55538de61cb417784cb2d2659fc30395752c9222342ba93fb2aa620aab3fc70b05de2c1cb3f8c20856b082415a564989921bcc38582ef0ec21b64459889b104621f444895bf1b7e2fdc1ca9648ad2b2a342c58c5cad271c2c17787611c0e59d460656919bf215d4577568f961e15d471153af80ee4ebab46c6ab24055a2e168955aad1316840b8934cad0f011402084f880b305c40ba8173122a244402c5685899613246fd568382ce59a2af5c6812bd55a060639152acff0e549f9567d951a317459981712cf7094cac05679905e0d8ab3bc70b05de1d8470d8c152ceb18d4b28526585de4992b39c25706b9597e393965ea6bb44ec43d935c96d319dc5b4544b8286512a253c4a708f552b60b894aca6bb4d742b2546ba8d60d5ab38c5c3280544e69b19138acdf1d84129867911094fce0b893f2acdb12ac62953f38ec21bcc26593f2a58b4b143bf44c1acba16c4260566b818e0b643569350acd30784a8a5667a412237c41987ad099a16bc3bf86530ac90b2633782c8accb18d446a566382e2551e2bc9546acc3576446b557b82e255eab2fc3ef0a4556ee2ba95baacbb1a742d8877eacb7078430056598d3a16cc3bf53178de60bbc98b56558d3e5952b2bc07100de0d5ab2ac69d17ed594e16c9472aca3181c9df882aac9b166c2ff56438a4a180aabec683085a55f4015561785aa50da14bc685052d05460a88138aafb0f442305573870655c612782d32ab5529e12b837d01420b4c1ae87b12a394fce2ba95712afa58ea9bfc6f32c2d1cbe12b872ea3fb1a9c8fe531786820c4608983790621480626488b29cfb04b41ab472f86ba48043b54323a6fe1cbc191879719e61d943c88cf49c9f1bccab943238e5e1bcc3858e4f0eca0c8c1ba879719262c041a082e702260c444088597294e38543af84cb1cf90c8e397941d1c9e1d94385937f0de648348d7931726ee08942cf81670b2e529c3cb8c1b1c2a389c3af84cb269a181c104887d116642ac19181b91fd1393e397964b071a47e43c88c9505ce0d04397964b071a1bcc5ce8b032c4a044c1c18e4f0622393440893f30996385ab17c06f05c5587e43d84cb0ac6195ca8d53efa7de070a73ed3f31cfa50ec72a561786820b9c1c39380ac07044c7e755f58226324a9c1c3e9078939a60248047037d1e969c188ca8e67155c28f472fa6fe39a43b087910e5e33d49068cef0e0e339454c85750e6630da397ce690ec21e9438582ef0e021a04afa872f241a4b6c9b085670b2a580cb0b961f0c0e2bf43998c8eac3f14ac265870b0de61cb4a8d884d1166)) (q (ReplayFast.packedGroup 6 0x4a02176ce131b0a38b40b3838f17321d9c3b28e2b0cfa2bfc2bd8e5506ce324499888cd118e21e417686db0dca3972176c7651c5615ec1c78b990cfa1d7c17691e10ac610946db4e5d8af61d7c37791810e061c8c3928e251bfe33c430384cd262d39563b28e2b071e2e6457f83890116165c8774d858f76361457f4e4d8aea37826c2c08b071e2e641c68c911bc251241c181131f59354634c91b694234834712408b8116324204ec8c91bc1022e0458e2b0df2027417286e705e233c45088e2d23c236dc6a88e130df20e3c5cc83850cfa4fe43b54d519c260e3c5cc8e2b0cfa1d6c46688cb118e0bb499788791c4a4bf46ff93f929c5284604587ba876f1094a7842ed899a37fc369929d0b823064aff8db6813b2bfc0458e2b0df20e3c5cc83850cfa1d6c6f0858d022623244658815013a33c41739381063a0c6c709859709964c5c72a915b1cb90276715838f17320e1457f8de10b1a044c04e8e2b071e2e6457f8de11192232c42181130b1a1be433e8e130b2e132c97784df05da37fc23b83a3074a50ec7cd8f8501b6494a176ce131c560e3c5cc8aff1bc2232446388790b1a538c6db912b287902762cb961a81170e3c5cc8a13141e0e343b2941d1c5a022c60c839b19e246ec2a8817902ce05dc57f8e1300560edc64883831bc258940898575141a37fc17688a9013a4dc2506c2f1026e1caca9b8caf2bcd0bb67268e131bc2132c37d81671c5a1d745088a0d1bfe153438785af11523ebc7d9887d0a5a06bc0dd881511663df479382eb05da1e8c925408b871a50741c78b991426283c89291eb19221b8417c817915fe00ac70983831aa236140458579014216547844d51a8d60e3e6a8838f1c555a0e37d8113062959d62c7867b25bd481e35592069aa32bfc64894b519e2384c6a8943d8f1a38b26a8c57b0eb64834a9a8e251bfe181c38a84cd0cea4c5a390c7230e4237fca1e8e248f771e34715477987221de22acc72526ae30642ac86a11b6e17046a884cd1bfd15669ab8c1904ae1b4c3b088850ab2384a3dcc761241a59d4712859f2a6a171c7098dff1b6e1334b418cf105de544437887b91c561be464847b98d320f7438984cd084a181c3b093611732094cb4d87b90f7647041928620ad374d8433c8b98ad0759d42e38db71c261094a9a8dff0b3e4834712876126ae306412b96770cea19e4715967da3722e62b3bc69907ba181c3dc91332382215ca06d40d11a959d695593c718320e5467856038aea580ab38c1c3011e071aa23c4b1288d48f66d2923cacb31fdc13b51db8b8a476a0fcc22f05ae202c3f687b5000607e2b27c58729394aa62df92a8ac9319bc2305621884a588296ec70925b959066ad80591a0107360e681a4abdb159ca71457d8afa160456245338a660c8a69bc5c31a6d4e36293938ca9d7094c4444bc7978e0e5c5ed426d8cb609b2a43c2570e614fe62b98de0a6b744dc2b992c2a4c31b7c36d85b90a4547662de8494a2bb1d7434e8421110a20c446d935b06b945168ec877e90e321c427d4d558eba0bbc8ae91ac9aa70b4c1594d51a4c2384a6a4c0f3097d350617183b29a6f4d7cb38964f2cbd34ae19e942322590fa61f485229a3b16bca7588a89a1b16fc3c24c4b8b7e4f1a5ecc6930d2a2fe2136c26d08892d5e20783f4955f106ca4348078af24fe22b4c5691a92354c8a28d2b100e34dc6a084cd2bda35542d787911aa21bf4a6087730eea4d846868aaf1896159c1ba8b5727f2028444e8113094221fcac38d1d0ff6059cab9966917b157b62b48d491a5635044038d370b7e480c55786a92682312c2ba8d1d1aa2044ca7191f31c9d56fe0f085fea28b1a046a945699a82201c69b8569228a149c69553f98cfe02848bd45698ad234aa8a2d1450f3a35428a2c8071a6e133469587951aaa45148f993f8a37b171c8de53f9900e34dc9a085c71a8256fc68e514598962abc37d91449aa7354c9fc879b1a9151062bd94e2a7f31e346aa85bf0f2e4d046a8514d869a1c7c3a94caf82560d2c19b4807abda201c6578d48900f54d440348b5abd2044c2659440900f1e546aa40ef85ce1bec4584095826e1cac2e186ad018e45340e380ef100e08541079629273a4fe428e809507c61bb416588b5066d58a60b0807b081e106424a48078b86201c29094f707d20994ac940ef818e1ab407880ef2c5132be2dc95351aaa1d743c88d510e3a1bf42a094c103c22abc695875326c24d546868c4b0c060cfca1d8b5729c232bc37d838305ce044c6a080a10e224e042658e39263957b6a9a8d550f1a354aaecc4d502f5575e010802502f554ae11d81ed056e08729e6c3ef2a551fc63e987f12799566603e80b6ab2b1bf43b95555850e5342a99c0af01625424a9e938b003e01bc08c901eaa073b7c0cf8f7aa2b3028433f9158a7d74fac40c530f84c64c3aa71c4cd0b5a488aa19c1710ade168ca1953758af24dd2a5fc423110952e68e192450c5510163af9598879710141e554b183225552a35c6832b2900361fe800c8253018409453f38e1e59629a7c763269d47e61799502871f0e3c8fc53efa30601ec0238494a66f0e2c99b53178df252fa830c04d296115ae211856b0885399e6068c2107ba2fda731d60101ca071a6fac37906fa2cca531d5a51c9d297683090851f0e067c775429785de52e493240598f2e) (q (ReplayFast.packedGroup 6 0x19a49669297047a05dc0ad9619071a4eeca1e879505d950f63c9964aa7774eeca16c79d24c14eee17693978f3638da930c3231bc919a6134817906e5056e20b929704321cac178927d253e4e5c09b953924c200ac9dd815b067a4b3450685570cd24a220adc4170e560bc493e91ed252e04dc0b1815b02f205dc9dd535d8c0e1a64b1052178832485a0add1ed02b6058c20b9297047a1cac178927d026e47749ae813504d24eea9fcd64f0ada5284a4e53d5a09a416c1378ee8a7771cac10c95392c654dc63fb8802a6bb543c133821ea69f00a410c83f2a5f7197ca6b4417a3da0d3497d94af026e0bc419e801900da47b439583a3105a0fcc20b52fd8f2228ba966c34d23d9105e01c803b00da4b3420b8618a5f7005c94b91ed047a087c97e91ef25f61e44988c79714794bee8f791ed069a005c94b823d043e4bf4517878d146d4ae6486838312ed22d62c088b4882f1b7c034806d0a3e49842ab43bd882e0ef23d2c7a50ed54506ac99140a533077407a52878e463432931c6fd092a17cc3b9865f2905494e2578494a4730194030854ea40f1bf495c4affa3ce2bfcb4043f18d4e086c1f8934e8b7716ec9554737899a2234449887b10e6538c2eb84f48e6b1cd439b95108e6b1a641ee91690e6a5442900c03928f947c611e821ca37f01240268522a3771cac17986eea36f0134a4a518181d603cc9dd50f3acae0eaa726d0ef1e1e06747dd4e2d8b42157a715c33f1c25389617494ac8ab31a6c2ac4e138ebe132c37d92989bff091c1714de18cfa0e243b54db785b20e4a6a8c42529c64a1c23f4d4b83223c1a69bc5af099a599c9ae836511ae195632a877e99e3231c43c9546864f0e5417791bf24ca0c9c168837528593246266955098333c343be8f18973351341b1408b8116384a57fc40d07e9284e38b86fb2401283e3898d508f77454493247b98e1a1dfa390c21929d10a5e38a829689d74f9c04ed13d27e5022e6f0808b1a9634dc6788c9105d21bec507809d17320ddc3908afe813b13ac6ff81370e56378404e8e2d0f7238ac3dd87ad0ef24d842b386df0dc2582c23b8db70b865852507cde109d637fc04e8e2d0f7238ac3dd87ad0116352c5098a0f04ae094c60c8b99012a1de46db85672c1534de04e8e2d0e22022c6a5839705de378426587610f761eb457f81710aea58ec6488563105e1becabc47219bc2132c0458d4b0ec21eec3d681710aea0d8c2af8563105e1c84abc4a1189964bea390c09d1c5a16c46db859f09d637fc5098a0f0e1a1c447128cf107de48e43528d37253e10ce21980c5093913ae57f809d1c5a1eec3d6808b1a9605c472688a8888f0de41c7c171262102761c78b990f7238ac1c8809c871f111c508808b1a96094c648837709d60e3c3dd87ad0116352c26685ad0e421592275c08b1a960ba43b087bb10ce1eb432b84251b6e170457f8de11bfe05c4089857509960d8c26f934d09d620ba508cc910df637823dcd3f90116352c3dc8c9106f61be41748aff02e2284490488d11cbb19d43b54a118f761eb40458d4b06c6193c32d82571cba158c60c8e2d099a4a746ff47b997322bfca1e867d0116352c1bf82530f761eb40b8857b0f7233c48958db7084a1a4c2b186d30dae514a3dcc57b0116352c0b8943d06fe094c444883122da2014448859f0f724bfc9558e2514223062876c6d30ac939763dd87ad0116352c2b183b70da636dca00966b1831111eb028db68883111c32684408cf719ec2bb95b28f77022c6a58e5d1c561eec1bd8c909f5f483410f4a118d2a20ac10486bd055d1eee72e8e2b0f1a38b48768b990f76306412d920704063ebc50888931066022c6a587b922d648341ae86db0e0638948bb86550c3e18cc9ea4faf8f763ebc60c47bb942220cc0458d4b0f7659ca876ca111066022c6a5825306ba43b460c87bb87321eea876c8331422022c6a5825306ba3ebc67894f50f753ebe72e8e2b26ae50f272ecaff142220cc0458d4b19220de4709817106c6094cb3e4a118116352c1748c908f771ee4716462b86fe19f41298833119e15ec0b8876b0d920d8a1f8c6310c560f041f8472182e22bfa2acc39524ca082493182ae813b027404587b91a95027604e91671c55027604e808b1a96324417487610df215645cc93e7106220bc40287bb26ae45ac3908cf08f77228c60c4559813a022c6a58c9106f6428c9068e250d1e156460c825726b220c440282af05a21af436083ad21e643b411e841b0c91156616c9357075a0ec411e91f0813b022c6a58203013a2e642ac8c1904ae32443b0920d1c4a181c1048cf10e4a1e0c3548db722ce38ac9ac867510621cc4709455984b6481a04ecc910116352c9f3920911a220c441782e90ec219e48b38e2b0df24cc42ac8cf1013a1c863908e128ab34834712808b1a961d842ac9577071f54d46ff409d813a45ac60c409d84122842045c7bb19220bb404e91eb183215446788e2504124f5c112808b071e2e6472e90a29e4f092c1ab4e5d87062bfa3ddc2ed013a15448f5838f1426283c9eb836d06de1b8437382f90cca19ac134951325c20eec015409d85da0e34715809d26fa50f204ec09d119a2014176808b071e2e6460c87bb1c5a4de49068cf12b62389204ec38d1c562bfc1c7809d17311eee1c687ba84cf0bdc13391dc9cab21fc2ae4d858b3a) (ReplayFast.packedGroup 6 0x604886830001000e072960e800300fc798900d0002404407395788003097401e80031d860004048803f1e62010c7f5823f0c1a183c8048fe30876248c1378ff101ca0b8a01ec6850121000e0488685007e0dc47984001807e3cc400081f91d850006000826b007e3cc40218feb05763fc413792451fc500060298091007e3cc40008ec301c2021c149805701590006029803f1e62010c7f582bb1fe20a8404880030002014402a82d727ea202c40487ed0f7a029c01e8f5d03223f7c1d28ffb27ba3f8c1479244807b40340e7843500863fac027820f0436085401f8f31007a00dc138901101ce120c03d84bd07e60fdc2a180230e564e72138c1cf086a10ec9d69008839f1034205901108764022029c0431fd600fc79882bb1fe20a8400080552002073c0298fdf04e23b0c9fa818b035a3f52138c03f1e6207e6a3f805780863fac01f8f3105763fc404886650cbe397c19d86c12021014e0218feb007e3cc415d8ff1039e015c02941cf812200fc798826b04e23b0c341938680a700fc79880431fd60aec7f882a100a2014c02a82d7101e1fa40e74057812200fc798819703363b0c80b845f28fd013e01f8f3100863fac15d80910cca0b0c8bb848b009e0a5407080871eed013e312848b04d6010c7f582c322ee3f8c01f8f3105763fc4150804f00a2014c02b880d03f23f7a406c5cb091602441498ec30d1609ac0218feb007e3cc415d8ff10542000402a93f502fe06447ea8f5d22fa505c03b806f202a13142ef90108c4b122c135803f1e62010c7f582bb1fe20a84028805300aa18947ef8789901a075a312c48b04d6010c7f582c322ee3f8c01f8f3105763fc4150804f00a2014c02b81f9874a07e47fd830702b23d72245c0431fd60b0c8bb8fe3007e3cc415d8ff1091609bc1b88ec289170b0c01f8f3100863fac80382bb0122197c8068935123a122c4a28789256a1c8c49c91850c6a406a245c78d072e1e5449f892112620e34a3942c3a01a010c7f58625203600fc79882bb0d7a3fc2048c03f1e62024405f803f1e620244073901100e2010c7f5900d05864a6c11142c3a31e00fc798809101ce4044038807300863fac8068e5f09164d3c161518f807e3cc404880e7202201c40218feb201a07b4161d29b043d024601f8f3100863fac8068e5f058602442419011231e4a6e312825da036097435f8ff0a31f40340218feb0586397c01f8f310122122c0f684832022087c11d823f1fe21afc80d409383c2153a048c0c9004600840488093231e56d41f942c3807e3cc40218feb201a397c16082bb0586122c7f8867125361af480d462782ee0be4a87425d807e3cc40218feb201a397c072823b05760b8cac2946504ba010c7f5803f1e620aec72f900d2b0a189c95284830d764042ac2c0431fd600fc79882bb04760394171900d0d161aec8089579881a120c25f54658576122ca328627254955868cd93510439554611d8332aa6f48b40e754ad84fe4c1a9fcd4ad27f252b455686fd29e31e6c55954d78e2a5942a56c6db295a343455a54ada95a2ac437e878d156552b6380878b156552a624f85faa7f32ac43ce8aac8adb4fe42b694a8a94305843f5549d8e220bbc69b549587720f7aa48d5b7024549360bf924c80ff05fc03f51f5849647d2406c80d05ad520e3cb8de283a30744a31547dad2216342b98ae6a89703eca25544d8f1a33ca91fc791121148ee1bf876a904f132427141fd8ade07f23f9c31b046d1f0691d923e81471f0405147eb8832153a3f1c32317fd1f2e3c9878b1601082e0a0831f04160d143f988268b0b115ca7045398b0a161c6c041fd9be62b9c2c38df8822b14e4299853a80171f8c3f587cb028e08c41838115001607f2105c22b063e082aa1ec79b19e950b611f8220a6bb1f840e752cda52e3284628838115194a5e94b838706f2356a94bcb0f06f62ad2930d6411be128ae5158ae5161e15fc5814a2b932637942c68e2e9327161c2c08df092af264c515820912ad47b6075947722f142f60b8935ca12b21ac46a5091847e087a838c7971ab11f3618387cc9fc31c4c30f4fd78d1e1a4c6e04fbf85d20dec1874f9d8d4a0fbca744f5f860a0c1c8484f53a8ea3c4620c84c29d8b49840454ebfab92244a75ecb0d193e044c6f748399072178c2f09118907342042ee907a8fa7328458781131be10e7e5868797161d056e6508797193d04d639584e705e20c5c1ac8137252e47b493e823d082e4b343349535296a32bc92281350b9616e40f0943b2b2e071c0bb837102b658641c683a309363e747a98ec51e223afc1cf8839106e1f4c3f094611ebe05140c881d701b63af27afc6bd1fad3afe2e592810b3645bc75f906b0d82415a75fc14503223afc77a9491116d3c46584863516193b16762839f20e24254788819114b609bc85e4ec5907220dc3e987e128c23b147f080d5028a06440e74f539ea61af47c48f5f285a3efa7a9cf791f2a3d4ca16c39f027e56140934f9da87616e4395927d026e1e349dd87911f39126e324849b0836180a7cec78d0e562e9464e8b0b02263e7435e82d31fa6309424d95609f3b3e743be8f949fa73f4c3be8fbea7771e446f64a0d941a4e5ea16939701152836a1e82ed8f2a022a09ac669259a105c39582f124fa47b4a1d82ed2a1e099c8ee81350cd62832176d1ed2a6a))))) (q (q (q (ReplayFast.packedGroup 6 0x98c99d4331865e055411e802503de0cc409c850f0ddd0f361dc83fb07990d3e1a793a88cbb5384055828b24f5189612782d311464dc4aad460f8e121a4c1ee86350c3a1836447847a89cb0ccc9a9833689bb031c35692d6897b004c356872707de18c4b408433042e475c94f81330a4501fe06a807e891752ec97b446588421a4c23d443b84560c7c1a29485024d10e615382a5215510de79e8f3905463d1214ec2d926a20b148cc94ca852719e412782d304e909b600986eb241e47a212ec79b1be1083e011802702f5024607393c2810f050c092406d8956128468d406b8cee214c3fd826d2a39019e27286c709b90156009807b242a09243a840538d4e52ecaa09245251500ee009804924ad00e618d9460806f2b0c2bd8d7e802f1bdc2b992c32a61004e0098017007200ec30c94fb0c2d005e009920d002e00ec035806d0c9200dca0a865f2b9d014637c837b0e5d00de01c803b00d601b404886850c92185a01ac66f08c9004e02a8035138e014c466886300a228f433a801312aa1a5401c803b0f2e28dc01b89b70942024437f89430c320b4c31986c2806f01540288a3d0f2e00dc51b405380aa122c4ef8053134a019c4a1825f07161a1414e406780a2015451e843b2661014e02a8051147a19d437c837b08761daa01ac48b00a20154b028a3d00ce250c01a9331086e277a01ac0552c0a277c02a80132c0a255401a89a504ae2334402806712860b4c34a848b010e286c0288a3d118e45449ac85bd06f60ba41b1816703c2071405982b1040649e4acb89f31196577451486a52a82014a033d60500aa014451e8797012228da01ac0552c0a014451e8067006a1e6c50d408780a20154107406780aa004c4aa82d105a6021c4a1403580aa581401a803b00ce26dc257842b0d061192033d6050916019c0288055147a004c4aa838b1286244c12e967480cf0154b028051147a1e5c51b86750eb6004c4aa8695091600d401d8067010e250c1c2824f1ce242d47798439087a225c463933080cf004c033806b0525021e01a8039010d122e028897700aa25ec3cb879b12e6503c4b5445f899a158a21dc05100aa28f421bc58d1225105e0c8817d1d95102e12b855887ef082450743cb8ebe1972161c425236257a214cc5752c150a561cc88ba80ab1e34009805500a2253a02ac7910f1a004c033806b00a228bc02a829381220b8a02ac78d0f2228bc02a82c2851f3e5477a819120ad01563c68791145e0fdc3c6890d12ee19dc3c88a2f0d221d7401a803900760b4c95c957301421ffc71d8ef714d622b421b86c30c660152138c6fd26c10976a7c95728147044c727408787160a5202ac6ff0c3100de37f829880270a3c149801300a225dc043893d04e21bfc14c89b313fe15c401b8035121a166c12e401381460a4c138801300a2262c02a8977121a044c1e583f7812224f21e5c90d006e00d413583931d5a0284161c6ff053226ca00cc1370665005626584c080270f2c1618317052600dc00a8013002e0bec00c891911d205ec495811306f205c47b4401980a200641778397052609c43ae8039007625dc37d93e7105e1bfc30c861b0c761984512932f098e1324377871d13d90f2e161805107250b0e0488270853300e401d86830c35024601c803b01210a4e00c80510f1a276a02ac97706ea52bc4d0837700aa24f2138c271051f1e3400c42718032014497e426f8e22355212ec0a102263ada12dc263043653da107c79b147907e67c18ee7030a40a2043c38b00a9006600c9171010d073ea1a855e815b3e14ae5902a814f16348af408780a2021c48940918dfe4c4a043c0350072021c4a1825b05b21a1414c4087947a277c2c6897b0226006401b8035002e00ec13595cf0d0626dc050859b1d6d006600c8a3700a24c42034cead1efa05fc7b44019810e01a400c806d26ae02444eb899913021d84177968d0aae273c94e92ab139248342cf85c7139a14bc4e983f5137213341ee87352209024604880a72d1a022a053c0912d1a0c8a048c06900da172c2ab80a726ae1e6404840a7a6ae261c0348067002a0064035806d255645ac906872322ea28841fa813913ce149c2e389bd07ba42bc8058325220902460488059014701444d0409180a2262a043c08726fa021c9ab82630d5601a4033806b00da48343c3917523f5021e4ef8a37010e52bc1ba826327fe52d451e894312263afc2c692c11196210c727841713e5021e51b89df00d200dc035806d13220d5c4bd8341010e27cc2a9852b1d7e3e92043c991146e277c4bd834105ce01ac03483570de6098c01b808712263afc7d480a30ace024401b80351d560dbc7d081af0159028e01b80351d7e3aac48980a31f4e068c7d04087932228dc4ef897b06820b9c035806906ae1bcc131859f014e159c043897b006e00d44898ebf1d56073c048c375071a0e2c0488a3c839f0dbc7d081ab015b065c7bd40a793be098c0518a0506de244c75f81672a5d028e01b838d147a244c75f858d1f4d021e4c88a3713be25ec1a082e700d601a41ab86f300da159c0438375071a0e2c51e8ebf0123250c33e87a4810f449437386ed0a3a0a7c1d7407d80fa0334051959880bb15042ff4057a78a086c3a6833280ab0b64ab440538f2e28da028c7012bd5013e2a09354807b0ee402e884b27720f7a007c00f0795) (ReplayFast.packedGroup 6 0x18647898613291e008414844e183c216f49fe89d50c050b2618689eb0d2e1bfc01680310c66191416487530e3e26240f084e1137e23541fd888d129a1fdc93a82d105b20ebc49d837504e513860f0802d006616f42ff86030ace127c25789b1088219dc42a88ab0d860b4493a42c991c60cfc1a683550a1e25d44c482e711c600c401793fd137e23541fd888d129a204c4e682c8861b1bfc47185410e3a49743a989750c8a191c19f834d06aa143c4e4830d13110c4e37d89d8861b0b9c4718031006600bc2dc93fd0bfe180c4df8567142227b44d8843f10a22054164c30d06ea51ca061c8e70fb200cc3c681e1281e239437f861d0c8e030c4f885410e3a16e43a98979007617fc30189d106aa27142b3898f14220b9c4da82c92b1a10fa061c6ff0c3a18cca07867501862774a0781e109c227142de83130bfe180c4328567093e12bc42992311369138646a888d10f6575450140c38c6600cc0178525018627744e286f709922354b1a84e08c3b503c303925b131e1c5492e89f112f20b9c4ee84c90dee1d6c019802f109a204442f82c9255a1382189c6f7006600bc4818826859300c4017833f12f21be418940c391ca191c32286330d1e1d6c3038033005e14942a585410e9a26dc4ff89dd13e21bdc26484e10e26219442f8891109a187c30e82e504060f5c4fd89530d5a273406182c929a527ee41593a9131d27e637c82e728552756259850e80771bfc2a0871d0e9e1d4c322864706aa00ec02689d5134100ee2a094d527fa00ea4eac9c925a1274638f834d0ea61b843ab81e124be32bc4f6860293771d6c26592d5226d26be2928907867e1d5a1fdc39b07f5239e3398a2d120e2794a9a88e6920f26bc4dd89d50ce628b4483885f10f257544fd49078dee00cc01788270b1a241a4d7c673145a239c4d6c6a9240526a61019276932b00cc01785250a82138426489ea92e3503c51d495b8dc249da481c9dd0b1a244247dc031005e0decb1c48e78f1a28d2339c8e70e024b9c9b08971135e275433989fa91cf00c4019802f04e2240c47388fb12524b6c8b3856706ea0e344b189cb22b2266c37d88152c71239e48182710dfa239c016802f11de257c8b38375071a212c0b8895891cf19cc0168033124a23e433f838322ce4dd41c6884f132e21e48a88253226119ce211802d006615c437d8aaf10ca217c4298879088a19cc33f877511ce0e34aa5891e92075304018802f135a4b6c8b3856706ea0e344ad89a9132a0ba450547d993f21f644e8857512051f663ec89029417132c37d95a92b4a0c523ecca0b14461f64499c37522cd1f66016802f1266193c3268bc70ad205c40d387d910f245442b18bd98dae0d8a5e3ca0b23de288a4b7c7db0996210cad449339266274437d896e8d8f1b24363802d005e05c40d394450fb124ce016802f1266069c3ed884313a22abe26595a89267059c0b885691416288c0168031005e0e341b6914906de0b944b78933049a289e18a927104f1287e42188152b521b5c18a4a0b943e1e6c5054a1f8f2e1e3450f940f144d216638983dd0d3216b421284cd10b211ea2c4c5890a723852535c14302923d6a009c013242d28f600991b6946f004c8a0409580260252517c0132c5128a600993ee944b004cabe4a218026564a50dc0132a712846009916e940b004c90a49ff802651ba4f9c01320c127b6009916093cf004c8a549df80264d224edc0132739275e009936e93a7004c99b49cf80264a7a4e6c0132565272600992ce938f004c95049bd802647fa4dcc013251926de00992509367004c8eb442d802610b24d2c013230d268600991828057004c015407b802601ea4ccc69f1279262e373875287f708244c5403d87f600f24c8cbc707360e64658498b941e47249f9498784464c6c11f87569303076c941497ba6ae3eba4bbc0130832482a4b9c14102451c8e39191da92d71d6caba48a38d2a228a119c75f1421003e119800e80a30ba402849558646520a105c22b0415253e3c693ba928b16b46a843f18e520fc24a1c70f1a6d24fe2e5923c927b1c3c68e49398ebe521a49ac6f726b524c6ae6968e8e6b160439a44bd8b8612f2232c4a108c924ae3b3930e92471be47df49218cfa48ea29cc56f0a71247616e92988aff10aca23457d8afe15f214bc395052d0c4637d831092330feca4a40038576000a489c4d3270524363488bd880830334acc400180820002474c6792a1922b63b09562914719e453548978eb64c5a0e9c75f03a5223e3869626909715e4ac344a78d26129a41fc5752d110c461748310901f1bec9c0480d8ebe510a398c75f0e61202e2ba958e90131634977443f8cee10fa3ffc013083a09249124009827a03dc279800928a91fb61c4838515191fa632d86590ebe132c508962c8e6b1bec9c747338f1a2862397c791011515de3cd8a3e80cb1bf4030804d0092019436d86df0e65156e32f8663092d145600995930a41143e009916487bf004c557436589961c4434883972a361b6447588d724121dfc2ad836483a31054a119489077651c428486ff0c8e1a0c8e893bc8207033c0e8400b828e06440058102806f00dc5858e1f0af2363a01bc0370b1e15dc57b40098f8a20fc05c800907bd0cc6009832f047a055402581c506620874110919b0e361f2409c85150a1e1bbc8fe82fb0c82)) (q (ReplayFast.packedGroup 6 0x2c8475f8b2b25ce013c5918b1f05de4a1c59983971652552c0b894349d7f09c43ca9535166539c63ca8a8c9cbf1e546244e5d8992567c4134da58f2a2dda32ac17106f2542c32a4d5595ca16bc56c499b85d2266a6a8c10d0dde4be40bd4bf38d2a1a4c3478bf29a9706740cb8f869a6f16bc5c14d1d835a0ec2685c4b5096601ea677ccef0b4a16a463d4cef990a16bc63e4cab992a32342d08c829597292452d8a4d14a229143488711258925c62d785b1159524be4978ee320ca06747bf492f92e2064c4974ca38bc6178488d4c8789422fc255fcabf09422b3a63ac39b14c11ec63d8888898cf3c2c7d9819120d130ae59d8397169d2f66373836a978f01cc03c82e280db01b468584a51a052f165e286c10d7a411a5e2d0330d7640da5e1c39717852e6635e90cc96970d541a9850f15ff51e4a3b817b282119fe1be867e955f33bc1cb8e28946b1e546944a238e3a57e43a74a1f943e353c67a83951839287e50f8bd7073632b250fc399072e2f12505c71b0dfa1a04455863b069a4baa0e7c5a1099a073a033d68326c6019a4fec1eb0c3527ee35289d8876f05c41db49f18b2a4b6a4f5c3112d06277619f81f30ea6186c29283c700cd276638d863b2971241e31989068f8336943e049d593aa17842f1910893ab41b42ee906a939742a42f09052804f009c01482fa938b2e3c58b8297167d26d6a3b947902f526c6529879514b524fe12993e7235a30d23e0c7c1127e385a33fc2530cfe0f2a4cfcca305ce30fa4cdcc4705ce32aa4cbca47169623945a9420b996a0b9c62841e783ce082a4cac2e71669263e5d582091855262608986fb05ce181c2658e132a36213419f8319111a217c30f92af09bd25fe0b882332cf123ee89d887b02e223ec2af865b17b125e637d88b492eb1c3c2d787e892e7423c86c83071f5925c66a58fac92df51640df49698b7217fa4afc23310f9256625288588e6f1c5c10483dd0e6e283a1b0c25707320d824a9c2eb0f45251e1c18b5c92770be40bb836c925f3dfc0cb8eae9253087411e823f0ea124963ce8ba6923f1e7464f490b87961b54ac049038142044c2c58eb691ff01dc98a47cd82ce53aa10acaff0cde26cc10a94f6859f0e5c6a6421b84360b3a07cc0f90f9904560a183ff09e2045243ac31b03ae48b44b94087828614ec43a808691f715bca7948998c0e0f7444c48f98dfe1bba47acc8711ea325c3ce8c8f18ea01646258c3891eb1aa463384250d1a503c647879b193209c45968a87286605c43f8c87f1106482445642298d0a536a003c2290fe21f0c05b8005000e5242477c15d01490b3e35294e907d6031c167826504c2288401581310679239e1cc938491cb108c2bc855c91c70ca408f91a691571c6c31d86d78dfe1d4232ac17111ba20cc1af86d70ca921860ee83b290ab172c2cb47b98d2e1ee232ac1cf06c21b3c32a481390be204437d811306224fb426f47fdab3655b2327c573084a005cab6864f29d91b2606081dd038d1b1e3ce8dc48ba31e6c3ce8e0f04e23832220ccaf229e03145104433ace22882202d14329010c4e39486a52b723e741f78137043210cc4e785228593028442987fb2272110213cc6810e02320c17482711716565412983770ace2bc46e9811304f237ea148c1dd03b201ea13cc171099656041b18d79105e20cc97388430f5a1f7470181a589be4d342e881a483531d7ca5f40338fb2030c019837503520e2c13c8a15127619e449d80310f2a28ec8b89415129a1aa4149824f137e1fd420289fc84f319d43cd802d006200bc4b4892f11fe1be499888cd1196233c3fd88150fba09e418a81a7049a0b940b391dc835300cc1ba8313035223d44ac86f90cea4b7c46582c9132d06a6019831306ea0a4447786f9035220544658e5c852300cc1898375052205c44b181a9102a232c339c67525bd0a46016802f034e1f6c3ef881511a206a44b4867305221b2472e467384ae251c3c7917112f10c4e1ba802d006200bc485899f12ea0ba433981a70fb6205418983148ce705c44fe46198e6a1bec30c4291805a00bc5cc41a98df223ea019c375071a09c4019896312be23bc1488958806700b4018802f0ce600cc47c8925132e19e4129817104f21ff40d34033805a00c4019802f09961bec27182c910d21f6c3fc881b062a0ba417388f5123e25fc0d4827303960b4492f4673805a00c4494899b139619e412986fb04f20b243fc46198992567a21fc7190ea50c3607684be859300c40178a1e852300b401781710d8e25bc0d341df83b6077c03d40c38ce6239c061897111ce1f6433980c30dfe238c303870d061a27ac14885250a9615244ec84c9087e18cc323874d0e8226dc0f282c9131218744df89ff0c320ecc4e680e5129a0e644cf91d90ece0bc495146198a4a2764264861d0c3226fa30ec69707ba16cc8b4461991c626dc0f289d90a4a1a5c38689ff0c3222bc1eb85bd0f011866019802f111a470443088d900ce1dfc2b3859f0c010b264ec84c90e1a1d7430382c8887f2764264875d0dfe496c4c482c992ea276417386fb109a217c4ca429191ce1f6433980c305921d5c1aa83530dfe496c4c4830d13d6238c0f084e1137e0f741fd894d0522143c4e680bf28520b148bb94da852300cc1e989b1052218142b389fd29c621fc429843e852300b40198413081a) (ReplayFast.packedGroup 6 0x54d46a78691062a014c2b4870d131232b49aa834d24b604dc2a2854706710c56a9a8a1f05e70d3492d813705e611da04ac03b097a019c34395950ace1bf4a60871d22ce0dd43298c85012a0ba408986fb27ce20bc42188150622277418a4095aa6a385c4fb86fd072e0e6467280951821194e25e80670d0e56542b394c10e3a459c1ba86fd098e25b4a9a8c950ca60e5c1cc8c37176e02569aa834d24b604dc2a285470129194ea60806722ce1bf41ba871d097a1a1caca8567098e132c0b8803b04a609c43b1880b0ffa56443fa8c65100610ac2e188b50ca62edc130c6ad23ce09843384653986e0a4cad881f32516323a25ec067298212f4a9a8b02897b00ec03394c122ce0e3455686fd15e6240454286872b2a159c13884bd15324d541a6925b0a8a151c329839914da04dc04ac33300ae0252329c2e927ce20bc4558afd0c0e1c3411944bd84a62a1417484cb0ebe19e437d8711072e0d942608607159e27ec57e406780ce459c1c684bd2a6a1e5455a44bdaa6a019c25e879515f512f626586530df6019c01d86fd097a24749aa834d24b604dc2a285470666012c11f863b1039247612987610cf21e5456b8693094a168caf4842510fe567442d8b0908f60f5c97b44bd85d21a1caca871d22ce0dd413887630856170c45a8795154212f48ea8b09123a082453a91e729ee098622882612b9d12f648b8aa10b8610ac101891d16121a9425e918907de07b4970491d8ec21a3c9978715285620bc1eb92652d0229d245ac5c30dfa4d541a6925b026e15142a383330d922226025823f00f5194e03395351ce10ce61998095847e2072033c6fd22ce1a1caca94c100760e340338095067254d43ca8c5086730e941d1856706ea1e54a9a8c8d02e2132c3ca82530cf20d341a9897d187a2224418883310c61eb4af4934d0ac631b42ea85d30ca60ce436182d3116a2efa471c0c725950ce638e86330d7a1d3c19c9058916b031c35687e72595025603386fd22ce1c7434395950ace00ec1c683750ec649043ca80952a6a323204ac795012a54d4628409589961e5433c863302e222d4418883310c61eb4af4934d0ac6174c32986c305a20b4ca9a897d18da2efc35684bd012a031c32392ca916b05c4129871d0ea60d8c44482e5116a41d43c248b588ee30f2033c79500cd21869b19682903b01ec0ee871d026e497c4e684e486731514258850e80cf459c1c6806706720b94a9a921304150ce603381130df61a1caca85670dfa00ec38e9167071a0dd413887632a6a351c4d381010ebe132c1ea863306722f7c89f80530c8e15a427192bd139a218403d44e38c0e0cfc1a68e130e2a32d21eac1130df61bf4920874f067e14949f5880e867354d4169871d22ce0e3419c924107463e7a19cc2a10e3a18ec323856929ae32d41a683d480cf1a1caca85670dfa1c748b38375098e019c37e953519da0d3492d8477026e138c179c2f3066622ac84840678dfa459c1ba871d0d0e56542b384c70076094c1748763067254d45048c1700ce0d8c0b384e307460e9419880bf227e143a198c2c5066206fa271d53514121c7437e924125a61d4c2a389cd0766191c0ee807a80cf0ba4089806686731c74174811324ca019e4178843102a27aa01dcebf04e2459c1c6803b148e044c96d85670df60dd45a9875f09960ce41e384e310be21a440d881d009e019c5aa481d8df62cd4173968303e64a2c2b486070e2a213219cc4cb0ebe09c48b3838d0076291c3408ebf0df61c741ba86fd0ec6184cae7861b0c7607cc0f481eb0ad223e43038339166a0b9c38a931d2d050ce638e9355069a140419c41a585ce535a033c4cb0ace0f1c271885f10f257a45a685c10f2a2d7201dd2db0ace1a0438e913f1d7e1bec8b382710dfa1d8c3b082e90076019c9aa834d24b614942a388ab0c8e06948dd95cf078e114422e881d14a22954265860709b6217c426870d2a6a296a40ec34d0ace1c741ba84c7125a01ec48e83d5826e13920d2c6ed0a020cda033c6fd0076530496d85670e3a459c3b181010d023afc13880670c764bcc97b874f09fe23e2033c0672a6a26c2033c2e90e3a0dd408981a50a4a0f542638b8d103a204442f8066903b45449328b1722e21e545ca44c785d2132c0b8944510250f5617487610df61c7459f8b411686132c45a860710262ce442685c10e1a2d220d2c11305d21bec38e83750e9e1d4c319833f074a203c408881910f21f7443383d5167e2d04265817103490f56174880f1022454493283d516322e3c8b8880b072e2e8a1eac2e9101e206c3b086fb0e3a181c38a86d91c26131c4e29171172a0e5c40e403b9d7e0ba438e916706ea09c437e8a0b007629245b2860713e2013c2a08b370ea62d8c38a8e2a80774b6c01d85671d7e1c7413886fd0b2a013c59f8a450996552c43c881280771a0438e913f25b6459c1c682710dfa1d8c18b83d511f24c042ca86130a8200ec3a943d5804e547c1ea89fc80770c5c8b392db067e0e949bd803b0b2920763888113101e3ee47bf88110bc220744718b968077282c75f82e90ec21a0438e913f0df6459c1ba8271250e00ec52d8b951746203c26586070e2a4c7201dc2e9072e1c443488ec3105e2364990877f02ce167c301803b097e039c0e24ec3902a203c5288a550c0e08ca75fd167071a0dd413886fd1486))) (q (q (ReplayFast.packedGroup 6 0xd341ba86fd267a24fc2ac833990624b9c3fd83391ad12c5601d802725b6159c8b3837504e22dcc530d33d16e9282e7b5902503223b424ecd16704e200ec1a692db0ee2138e37e89d8804f459c96d8771074600ec1c6837504e21bf43b184e3154e2d3c0138a0b1a61276631d89d925ee184c35292e8941734942b38d270dfa194e4c786531a09263e26685af11ca21fc42987fb1629213ea619676804f0d346538d2522e21c64a0a920d17a24c6c354856904120b4c68a913f07ba009c84c44e3a5b6159c8b3943b074a0e8c1a6833f00760e341ba827109c645c438c9415241a4c6c34686a90ad2213c37d898f1552291c5478a61154a132438982d305ce08241ee8e6f2855263e0898569131e32a45a88bd304120b4c7c8498f82261bec2b484c90e26263c50582d3166a1f9c5a6820907ba391ca154a0b8ad23e547c882ad04123c94652946d07ba3e5a4c7c4c917822f3c173880f07aa205c31995a2909f29e45908c45175631044c78679049e0b4c50790511f2222340c8965889c7459c96d87710ace00ec1c6837504e21bf459b84e318a229e45908c450992282c3fa884f188e2c5605086790b5e45ec9ba86c1078e4fa41394a0b90f22c5462344e396822d9459b8435069a459c1c683750416282c2b484e31a8d2d065b28b37086a0d3419f803b22ce0e341ba8b4119521c441738a0b0ad2181c7098d3296832d9459b92db22ce50ec1a6833f071a0dd41388b410fce2d2c4cdc0a105ce1b54264875d0cee044c2b3838d06ea266c21185af109645ec451816709422f04b348ca496cb1bec59b8435069a00ec8b3838d156a2aa4547875d09920b9c50585692aee2d7e43e8aab167316bc44e4b37a2ce0e3459b9167071a00ec1a68b39067e0dd45af8d3d0416344c40794c11032353c433873496bf00ec8b3838d16be341c5b1d4c10f2a34d25afd16728760d3419f838d06ea2d044cf94c116971e5418a4b418e1e13243ae81130df6203c4088847109a181c72985690efa4bb259ccc51187e530472f4b37956a2a8ca608b178f2a2ab258ac5af11c92b468378fbb02fa410a17dc02105f529960f78220946b0e545504027a546009c1fa423781f608da2f1c5e31f9128a60c1817d1f9d27ae3bd89ab13d527f617482ef187927ee03c84c493d734dc5c649dd95d216bc57949c5981216bc60849ab935616942d48b8093572e542d08b8a934f1c44386870f19b926560df81c3018e17224b6cad114ca0a5c548492d8956201a45ac17129da598a40ecb85052e2c52405cb11165a2c7c14b8b208fcf0ba44ca431585d20c523eecc5d187e0e645d6465585a6102a29ec781145114de0c2817f1efd0ede0ec816486c3101c29e435f81ca01ea179c2ef072e1c443bf88d7227654641af81711651043654687951509015e75c8f03060e3bba01dc03b086a1c748b3838d04e21bf43b1810d007610d44f8404f8f2a31ca01dc03b009e015ca608add2a6a1e545724057809e00ec55c404f807614dc02b9535009e35ac3ca8d70809f54d429b805700761c748b3838d04e21bf4027854103c216e43a985ff1ad234145af89ab197235c42b384e12a32357441987ad076d0986024804b0665015e37e82f304c24d541a6925b026e15142a380570666191c025881c84c30bcc13087dd05d21a1caca8567298200ec8b3838d06ea09c42ac817106c222d42d883b7084a220c32a9209261230aa1b0d4c10856170c3f380c70d5a479cb40857f095a013438e850f24824af44f6963c85e709843ee86872b2a159c37e94c100760d8417985591016389441987ad076e22d63ca8d9890170e645e140e3a82207240e180e300f50bee00f82fa86c3098401d87dd0d0e5654a60916706ea09c445a85c306c215663ca8dd486c305c4a6083610f2a2ffa1b0d4c104ae0e641b088310ff620144488da50d0e530437e82d305260acc0f980b32386186c945863308a212543ca83d7115e377a130c7dd05d21a1caca803b22ce0dd41388763101617045bf8ddd04a605c41b188310ff622d42e18cd704c2301416982930ab207cc9458dea84c310ac130480ba98200ec405891daa6a3792405c7dd05d200ec8b3837504e254d45bf8ddd1b42094c0b894ed2865200e0b886932866109443f8883241222b41b1825716251f7601d9167071a1f74a9a8d308fbb00ec8b3838d0ca7530451a45378a6e54d401d879518f114de01d8537298231ca29bc03b18a912f60d4887e80cf094c40b88190ff61f74aad939305a256f201dc03b0e3a459c1c682710dfa1d8c033810da4ba15043a983a512d21dc42dc8603083612f4107810d02f60084a8f44bd838a039c5a5444384a6025461a8c8d2a321a0441887fb067314dc1644095814219e412984232a9605c443f888310a61fec90484432ab61ad4456406793e200ee8b3838d012a019c01d856880cf1c74a6086872b2a159c03384bd012a459c1c68d3f099618ec8b3838d18920dd437e925b07aa0c561738cac8077459c1c694c100ce025419c8bd72a6a353c18a8d3f09961d7c62486872b2a159c01d86070e1a130468d88b5195a03bc40195b0867353048b3838d012a019ca9a8d4f062a34fc26586872b2a159c138876300a615a438684c11a3610ac2e18260862b459c1c686fd2982019c04a8d3f0ebe12f4624899d0d0e56542b3837504e2) (ReplayFast.packedGroup 6 0x31bc1c68c4306ea4b6c2b3933d18e1025e013803b22ce0e3413886fd012e2a9c5268ad915ca19e412992db11561a442b38adf0c0e1e5456e92e715722b6c6aa84cd0352108c72a40978076459c1c6837504e21bf404b8d25169e34c434092db0ace194c6934097804e00ec8b3837504e20ba404b84f70132374c96d88ab0ace37ac303868f04a6100a04cc27122ce0dd401d8027012e13dc37e92db1156159c04c87950671026612982e9127e3734303809886734b6c2b3868104a633446ea833929e9188e0b889428c1753d441887fb0ab35a2c93a44f796762dcc5bf92db072e159c5304097804e00ec8b3837504e21bf49aa925b012e2dcc5bf92db0c8e159c5ba8927267a0e643ca8b1316ee49d416e89b6812f0ba4013803b22ce0dd412980971ba64b6c45585671bd6181c34784039bba4e7c0b8867f134d025e013803b012e22ac6e686071b920266348867f1ace53043ca8dca812f1bf492d9355083a1c7c013803b04e21d8c20194c10d0e153c03a806102c2055c455946b195e497c51084e50666188c15d82bd085e099404b80988807100c276c56725b5100e12982e922ce0dd449f8d6922ce0dd41748253127e1bf492d9355083a009c3ca826106ca37545fe83d58a96273493a43658732529a0a7c25302261bec174876109921c3c40984df22a2211c426886927ce0d8cb4386090c16392c40d816d02d21df4b4184f7029e00c4ad0812285ab1bf492d863326aa149496d856709be219444889a91171009e013876122ce4b6c3b8856728760d3419f803b06ea09c437e855905aa0d9437d82e907aa45c438c920d0806291459e8b4306221324a8b4403903a132438b840314aa2c643dd881288070ba437d87610c0e0a5c426881314810f561748567080613b41ea8b8b149e0e5c38881131ca6384a1eac4cb05d21bec37e871707aa20441888a5b072e16bc4d892e7159513b61748b49148a2cf44ba893e88072cfc2018b8089c71e545c1440385d21bec264871707aa20441888a5087ab1d848a8884d0cb2181c8d684e317450d9616a802725b6159c8b3834d067e00ec1c6837504e22c7c5938a4306ca2ccc1cb933d16510d968b8920d10150b562ac80270ec24b6c2b3916728760e941d1834d067e00ec1ba872d0cf2094c1b282d522e21c64a0a920d0d5200cc1ea8403187230bc85e8c3488071e142cf86a904a6100c41987ad09da2ebc9158bb489db483414b88f488070bbc1b1926502e22ed21ead20d0e321d842b386fd0df60c441748113098e205c40888191122454443383d524ca301c26487170e6a209c26f884d080614b43038e491c8a252cb0b43d599b21c642b384c907aa18cc67388d519890b561b2802704a615648b392db0ace50ec1d283a3069a0cfc01d837509da23cc18882e91022206440d915110ce0d8c0b88ced05d21d8466c81130df6132439a88270e1e56a436c84df0c0e392472284030a5a0b5435e94371cb618ec4c248f38ace30f461a88e3812a30b43ca94c1186d13b68b392db0ee20d3401d827109c613b401382ef06ca094c2ac876122ce0e8c1a68353067e00ec1ba86fd11c61bec1888811103645441b181711c3a5a146fd86070e261b62471cc831936181c14b868f177e238c64a92e718ba19fc64648e39936149c471880318d9238e25288591919200e35688e289db009c1b2855925b6459c1a6833f00760dd437e8691072e1c44a8c882f2412205446f83110efe33bc221c56725ce110c62b933d18b10d9601382530cf215648b392db0ee20e941d1834d06aa00ec1ba82710dfa25b447984e306ca2a1c546810d0c0e1a5ca7a92e7106229ec0d48a8286cb0cfc40182ef04a61d8437e87630df60d945788917161229d426487170c0e4cbc426882f10220d8c187816703e627621b2c6fb05de159c34883970e2253d441792091086205441088df061e0ca43bf81f30c360f1c1b28aeb099213b426d436585de094c33c87610c0e4cbc1b284c915cd23ce2718a7705d21bec5508a950e1e132447982530ec20cfc37e87631536181cabb86d9105e206c1ae8363061e0e640b381f314be276619891c30c3602fc8fa496d804e19e42ac876122ce0e8c1a6833f00760dd48b88719282a1e1490686a90b3e25b44ec8a9514ee2a6c52f84c90df60ba43038713113624e454b49d98ec20bbc4018a6f064229b453493e50c0e1c4c29384c907ba22c443691a890070bbc3b082d3072a0a5c9328e73150e2bac509882e8ab3009c8b3834d067e0dd4138855913b2200c5728a9322e24834533829715bd276659d8b7f22e24834589829716f1200e2ac802725b6159c1a6803b22ce0dd412988031ba627f46ee939f02e222d44d3c3631ae220cca6087ad1c5a3792401c02725b6459c1d1834d067e0dd413891710e32505490686a9134e53044ec8c3119a6334466182e91005276617789d917fa2fb44018bfe93b3094c33c82d3072a0a5c9328e731bae366c3988830934f34342ca4559804e459c96d8567069a00ec1c6837504e215641cb8c2b1526333c618825305d2334449fc17106c620d4454455980760d344ec89a70d221dec01382710ab229fc52693e72412237c3bf8d5515b515664ec8691004e00ec37e8b150ab231bc6e693e70f2a181c4188dcb2cde4b9c6b384231b9115660138b1504a6459c96d87710ace)) (q (ReplayFast.packedGroup 6 0xba437d814f0ab109be303826e829f1d843fc87f52aee4544a8c8ce680d713243a988130a4a4e548a89519029d019e37e916706ea00ec0278099021a04ec9738169045609e41748113004e0af41b280a100ce5a0c035875325a627841ea8c0680d707cc013803b22ce0dd437e871f19b21a0430d94f524ea0f1c41882d100d50af637e916706ea00ec0278099021a04ec9738169045635cc13cc25305d215d42638095127e1c0c38d8d750c0e25fa115c6fd02764b9c04c82e90ec2013c08686fb0076459c1ba827104562d842c58b810996131caa588b50e064c8a115c16901320ba43b0804f021a044c37d802722ce0dd413886fd09921c3c34092db1156159c1158b8f0c0e213472e881110c108ae38782e90b5e07963f4893e82db342c300416982760264174804f021a1bec013803b04e205a45c584c90dfa4b9c5b5876111562e8c5ca957710fa552a0b4c6fd02764b9c04c82e9021a013c013916706ea094c0b4868125b622ac2b3816d1b063634303871312fd05b6174876102261bec04a80671c3a5a0c303871303e608aa0b4c04f01321bec01d82788277026402786fb0076079413c81e5021a0264027802722ce0dd437e813b115638a438982bc82770bcc129804f0992079404c82e90ec2043408986fb004e00ec8b383750b02149c9c6885f10d221e48a88847103620fc9f3836306225a0c175816d02d200c40fb830f109a5a1c30386090f42209409d871b1c3904ee37e872d0ec61d4c96981010a9e04ec0ab83450636390a187c027007609c437e872d0e061c5c3a992d322ae153c03a813b02c20d141d9882505c620dc15083a085e7013c26481e501320ba43b0810d02261bec0138271173a16049c6885f061e1c4c179430f909a181c179c8ab174507963ca8097004e22ac37e916706ea013c04c810d03ca0bcc55788811c210bce38782bd89920ba43b081130df6181c42688112d061a0496d81f30ace08ae30d83c71cb9079604c82e9009e0434013803b22ce0dd445581e504a61e546fe86070e1a25fc6f941e5807609c4271410d813209c48b3838d0076009c027810d03ca0ba43b086fb06ea1bf434092db1156159c1158a5b15e22c0c58482530992149c303868f0e2655dc45886d9109a20bc446881b10be0d7426d83c70c364afcae781f3248a07ac319830f2752187c18c8aa0845700ec086822b0f2a2ba2115c027115602641389167071a013c08681e505d21bec1ba84c904561d8415e95770f2a2bf215ec82f0f2a2a64a7a8a528457043404b41e5962e2ad2086c099009e00ec8b3838d0dfa1d8c0868ab51552132411585690c0e079417282e7151e4d5438f925b0a4a152431992a30c3a2a948b3838d11ee009c96d86470bce26dc8ce926283cb1c3c264875d0dfa4b9c55186fb11662d7a086c6fd25ce013c04c86fb004e00ec138876105d2043452d8a4f149207944558a5483cb1324abb887d16722942086c09905d21d8437e92e7009e1bec013803b22ce0dd433c825303ca043455d8abd09921c3c2d788ab158255dc447882f11b210941b188e7156e059cb348320821b00ec013804f01321bec37e92e70ec20ba433c825303ca043457384cb0846223c4558aea821b459c01d8027009e026437d86fd25ce1d84174867904a607941ba84c90456043447e8af50c0e55dc137882f152e4f9c9aa83990a92100a086c22b0076009c02780990df61bf4973876105d219e412981e50e1e132434885af08464b144478397073204344828a9b064207849aa925f05b626da115c027115507965638af12d0a2bec21181e511562c220f2c6070d1e569a086c1e5004e0e641d982dd06410266027803b22ce0e341ba8271013208ac348810d14f2290c5408a770e1e53d41cb920911be1dfc2d78a82821b1bf408692e704e2459c1ba838d0076013c04c822b057a30b461f8b23072e110c96d42bd84e2459c1c6803b01320bcc6198b27057a3112179c04f0b1609c48b38375071a00ec04c822b0dfa0bcc590868106710bce138916706ea0e3401d804f013208ac1798b1f072e220459442f3809e162c8b383750132025461a82bd84a6013c086827122ce0dd41c6803b004e0264305822a821b09c48b38375071a00ec02780990456043472f869119de0bcc58f8c37186a1604471422b8dfa2ccc6288a8d1906094c4fe822b192a32340b894ed107d08ae15e8a8c8133013c8b3838d06ea09c437e809904562ccc6288a8d192a0af6973969518ba0254646422b8132009c38f92d326aa013c01d9167071a0dd437e822b0952025c9738c3f14f6257415e44a998fa4b9c62b422ba5b6159c027803b22ce0e341ba827104562a045938c45012a31ea115d16725b61dc42b38691004e1c7c9699355009e0e341ba82710dfa1c3c04b85f30bce17d41158a7911e22a0c2d792c50732100e1ea83208457496c1158b210673263c623422b8456246c594888107320f54588422b8a960c5c39680a1012a258c4b389650c8e0f5492f89b7176a47b406583990c4a3bfc60c8ee3045612a48d542bd98b222041ea87dc8133172c04bd355004e1c7c969803b0a9e055c0b086fd00ea455c8b3838d04e21d8c92f919706660b8c15d82bd037e1a04b1f404f804e459c1c680971886258463c8099072e0e646188bb126aa1c7c96983d5009d02668b38a7f0076) (q (ReplayFast.packedGroup 6 0x3e6a305d41d1276182a134c26900551626156909a8a7314e42c4858f0af635ea549c187205505460c4902681fb03f40a84a7b863e001a537c07914dd01ce039806f0aa529de20e864914df01d42a94a6982ae202a533c28924dd01f678b807d1e9123ce479907a8ab3230c7b8817f1d6d0a960b1835680d3156403482a52bde3d82530c4171ec9295676681911ecd29260be817f1d7529060cc81831d9d28e6124835e9467065c76a418b9dd2062c8154a139d8206447ad49f1950a2c041bd8aac93c33b940cf907a887310e421b49d9885654024d8ceb303323f1a4d3c191032a3c524bad05b12ea3de24c4c99b203e1afc4c441eba19a3e6479d8ef9218a07ac7f6499fa08e43e40c7911e851709fc14586708673266c4938338834726c44cf89a71d46068c7c249b19362065c0c9819b1d6d26c6aab819503323ab24d3c1a129623ba24cfcee129623df20a5d04b02fa3f4206fc14b01bd266e55f84ab094a2ada4c4c989132f3e247768185205d26264618fd1130b06540cc8eba92ff06440ca8e9e92eb067c76e496d833e3bb24b3c25328a525963488fd692c72ee45da8baf10b22eca4b0ccf3094a332a4aecff521b20c9484e42fb85f61bba4acc30721c5252e33a867916d124fe2b48d3b1a4221646a2413d8482035e14192f10ddd00c606b803081bf04f47a881411ef5036662d84a52cd9035e06d80d88063036406f80d71dc900b60178031005a3a92493c92721ba400c18f90a6924f249c7fb83191fcd249e18d8325213d246e18d8325214123f62e3945891ef1994b2448f58e4a139205cc083017123ce82d86bf210d23c606d80dd219d237e46f8f80829705140a548e3a91e00a40f493bc91bf3de435f8f88917f012c11d807a91731754651461f8c3e147a399c7950e6522d640e89cc827b051c0a2813d1fb10d7e023835e909b032c426804700f5228e35d8ff291033cec35d8f3e90d33bf435d8ef881b3036406a80dd1df1036676e80d920b121464d99152904f209c79980cd1db92136426885101b2034c74c48519dca033479a484d81aa03740678e9c90973e0435d8f888297052c09f8f54908f011c070807a906f416435d905c90673e7c35d8f98904f03540678e9a8cc319845198791147d20963cb879b011519863c687971471119e330866d08cd207635395b890270514409481ba832321c5f345df803e04e21b0c5df06c120660aa832f0271205e06880d71d31204e0a4813d1fb502e605c87bf26b9204609f814d1eb1202e08281388fcf03b426247dd8d823c6a3edc08b0f3633f23ddc6c11f951a1634286ff0c2516a62d485a115f51b666778caa814b058405246558f2236c2182c30506124232329c5cb0f2a4e5a312c1571479187e0dc85188c3b0aec11d821c868704f418d8039290a0d0a305d32d0055178e35786708ab301a40cb88be8a670e44b2944f7a25a53f497484ed8052544a152c18703163a8a034d26900d1001e152800689c717542f144d9854e0c94003400987fa11c4004443d89b210f40cf8ab883d711e40f544c783e2273a254d16b278e06cc272444380b22b22201c24913410f562d28ae687431e4455a435d825a0eda1a2c411232a506a19cca9115322a5454b895915350c3e3cc8b0c85e704e40df42eb8f1a2a8216ac42d078a00aa15ec4cd2592538a13cc541239d09c637d937284df10b48c5422b8ae6574c8d092c08027011c00941eb819a00220a7c0fb080e512c2998086821b11749db409981ce011c0b183de812f05842a7406b80ea58ba027c61b2b9e00940f593a680772dcc6678bfb0caa3732013c027009e1c6496986fd0ea645c401d8271282a1e1432f95950bce455c2a7807502c23502033c54907a9013e04b89f1029e025c0338099009e04340899167071a0dd4138806b16a634242c580a125b608ac3ed87f910a2069cab991c702ce2f54b348d1880d7013c0868575013201ac0a780970992019c0139167071a0dd4138826f04564b6a137c1e10b5e1fe443e899729c622a4472855d02ce340c32d95150b7a0ecc5e681c305a20a4c8ad951d03e605fc827422b8eba025c027806b0992019c04c810d02261bec0139167071a09c437e884309be14949aa87530e3615a4abb87e71336267a0a7c097009e01ac264806701320434089802722ce0e341ba827116ba344c6a380a10ebe108c42592db1156059c2ca85690c0e228c5ef96691a4616b409d4097809e01ac26480670132043408986fb22ce0e34a6086872b2a159c0a78d4f1a8e4e343af885f10f2025c4538cb50416195ca05414f8d0e56542b394c100d6019c04c804f021a009c01d9167071a0dd43488795263e34fc04b8cad062a053c0b4c8ab0ad1053e387875d09921becabb8989268901ae033803b22ce0e3469e8b6304e2459c1c6806700762d4469e8099009e043408983751a0e028496d806b049e2f4c69985950996212c0b396691a2e16c409dc4a1100d01ae033803b22ce0e346838d3300ce459c1c68027007604341388b51009e026445585690cf234f408986fb0996108c44782e505ce0b54654406789da1bf48b383750076013c04c810d02764b9c0b4822b04f2094c37d802700ce1324035871f0e36053c65d826f1af9053e37e916706ea009c0278099021a05a4115806700d61c6c38f84c9007604ec973827904a6) (ReplayFast.packedGroup 6 0xb4c0204ab995722b0456b85a515992b062d185ab15f52ae65818acf0b622bca557c31b06323fa2510cf3727623ba219cc33915721b0481a4285895222241228a2105092a4e199888924b51cce5ce82d3183915de3998577143928a68d18b99224100264448009050a4804510c6c103cd27ae23a89e18f36526a23acb030f1a2c0221ec7bb087a1f72004c4a908ea0ce44448009050926ae5608b170b1a15ec6cb40098d823cf47f78009218d11d686986c1223911c623884751e51269e4f589ab17390686834908503423e1a4c8c991134e35641ca8cfe934f2644613419f934e067a4eed23f122d25c64ee8971159a16cc57349dd95e22bec2d68ad68b53549c2d485b10b5e369a2d4cdb10b6637da1eaca212bc1066e0ca817d1cc1063e0c78b030b522bc20c7c9dd0b520f520c0c9e1030240b40cd9048830306040c7908493c341a4820818321f923f64f088fd14523e140c08f7094532abc0c78f6091fb278447e8193152527864f08f7d155e3ec24f0c8fd20ce05f481f49b19362278481681891f0d278651481951ee526c68248fcf02fa4212479d149260e47722adc42b0ab611822c9d4d10345067e75881991f8102b6056859311be3b1c0cf8f6091bf06340c48ea28d7f237c4f08f80845325d43c386bf0452237e4d88191032a3c5a114c9750f0e1afc47988df033e3b920ffc1ff04512cf649d8118966f4524983836e966b07cc1494b23883a471223cc4792109052e0a59086963f4d042a64b199a9a0de46494b179582367c2ba8db2959310642fc93ce95832b2456a8573159922067af834281a71b048d1888121923fcc004c0d3001126164ba896d8d7a1e1e4c2908712da3e22200cb170d7a42fa0f5d0cf03d6100486247858f0e1e12005cac100164aac9e3854d00e626b40f0960102ae5a7258bd0c30d82444a575cd0d0f0f1e1c3739368904f36fc2128e1a8c23184436b435b86b6209a565c5f3097511e683b84791e6d295652a817f02fa3aaa560c00b26812afe1d782470549002e2df800a81b3036441b465f95823fb206cc7dd03221eea005c54d0b7e002c8ab91bd1e21002e32f80d90e9a002c0d788c391860eba53dc79b153d197e06c87470e9a1c6400581af22d61e0c1d783b30cbe09248ab82e307160a0c107956f262524fe0bc82f70055230eaaa83b284471e6c54540d9801624fc38c87830446197c01392390b2e267ca9d9555082a036232fc0271185088e38c87830cbe45aca4c9157044629ec34282e294f71654aca899e94c329ec835493f835e002a493c79715c523f60d08aaf0312408a005c5bf001523d60f6821c8017002c8ab8f11237a153220bc4172039002e2a6871922ae48e4005916b11ea23f40138783127e143c20a8926927f1534013854d0e321e0c2cb893f014a54ea4cfc5970bdd25ae41b8bc5157e05f4575493f8a9a1c643c181bf02ae153c20a92d3124f165ca9d48f58a9a1c6400580270f06230e2cb93ca902f1bdc4b547db884a59da37ec4d711f117be2b684a88b27230c056818303323a821adc0db102d0ce67e386c11f350a168658a6101a23d220f3cfef216610dc84d81e7211508de14295ac844710542a786ff243d03661d883af01d62812036c8250fb633ca005c5bf22ae206c2a6800b0a4a46f42ca80d9092201b44cd920d26ee411487b910b06b627c43cd893e81b31bf43bb406d8b2a455c2a6806d001612440c5947f0156007c1d781bf02c60d3409c406d801614940b085ef0a9a52648ab854f0e5a1c64013881b03664b9420e91bd22d6164c24884a926ee0ea447a8223067201b4807904521c6267c493823680db01b406c86bb06f243fa519d45b137a54f20a8c6c102a22b2a0c5ca330316419a530ca612195228e075805490d31b0445147dd90d21af43ee4ac18d7a404a47ad35711e91f6e3ce87da8a7314e4056400b801616fc2a647bb90661af43dd4959904a2c2c3ce8b008ab31be441e400ba72a002a254c959095105462ac81511f0126264de839292c70a1ca9e49598d82256240dc419098915665608aca88733cec35e8f4a80171c648de916b0b7e12eca4c91570872206c171828705060e441d185930b06002c83d902b1f0a3ba40c2899a801712ec2ac899b1e2e3f1c871800b212d206e21c85bf237a1c648b5881b11fa1e0c32f85952b2a160c9d584bb131212a240dc4390b7e46f438c916b0f0606fc32f81570a9e10742ca81bf097656542c184a9103610dc92f94de88730e9c21c49598d764352254d0cb0d7a447a21cc5bf004e160c2c98097083a1c643c186a30cd606d4a4c91bd097645ac29283a50ea212a4370822323ba10e421b8393051a206c4b1909712b23f1a58ac0e500a92c463cd8a7295d720cc35f87ba815b15640564acba08a3f1c0be907a958306540c18f6c957f2f1441b8abf02fa1af47e545898c8601ea21cc4bb03660e9c19983391572206c21bc439086e162485c4abfa0663e640be905895733f1c78b8185208920de83f8836955f06540cd81831ed129ee78681911f6d298680790e321623d240a08a7a806b199401a4a41885e52ca519ca3314823c240bf903e946706040cd8a32930b26147e881911e4125d64ba8aaf0332065475447c98f924d9409c4a4994922ae47ba441794c2105c0bf8ea89573064476c497f92fe3caa557cefb0322)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d8c1c8850b05720afc001876f272a501c1d381fb089a138c0048b2323a61c9c30d84ff0279138e01c865f09c6212a280c10b0ede00241d381c7048a2c5c28081371681119e0238b148217002423383a703f6042c4b1859d0b82131408889eb0a8a151c51c811d0f0e1aec35f450b978e01ac2ab44c58b862042233c009074e07ec08589632a6a167408884670a8e0472233c9eb0fce142c25086be821700241d1810b2a6a28342a2919d008e283438e85470dfe0152085d535098a141428384fd00120e9c0df80092aaa07ec50689eb0b2e505c23386bf0d761e1c9ef874702162902262c009074e13140e3450b8a161e6c3ca8dc68a1736ec3c68db8898b0024a0383a703f604cc0e280092aaa142c2808a0d13d6456c2cb86bf14821aec3a3878683f7002420c942f27a20e9c26281fb004e155c03a85c30ec610ac43441fb80121064a1785c1109207ea434c0f3038e12240638a6705c507ee2628009083250bc2e18009074e1064a1785c1141a1c740798419038e54b424181fb00a9131620c8157098a009c2ab44c580120e8c20c8157009225dc285942f0b82131450648498a8e283224dc7712c7d00c62d58bf08013002401881610936539a14fcad70f222b4a018c0090062539c0b183b280634eac004c49b0062002420c855702c60a7c1d944398f7a0bee3ce807f8f2a2c32018c0310b2a0022018c031026e002403f850b0a02126ca3a859707220e343b1876f05f645e203fc0310a0e126c0ab95fb08d600d43ee8a2922b610e40d5807e887310e441b4031893600c42e29395108b1eec01c865f8f3a1e5475e40318062126ca3a81eb072204420f5c37129460722069c08b06461e4448e4031893600243ee8a29086a139c018829f081e105401a846b00fe505c0d680d280ff54d40048bc5133e1d8c3b893950ce21eec21581ea80631f7441b803100fe505c21cc0d90baa1ef20f5c1851571034e3ee81250f7610e40f586bb01a5126e09f800888731b045608438827f009c2cb400f801e42fa092c8690cbd01fe41b84e7178a05fc03f865f027e03eca9b812480ff21a409f849b01f60494255807e9023495424a47e7969a1e543cd8d928f7b2b74191808a8f4b060c46f468782ee24fa323c5bf15d5131e3af95e286c305341b0420b93fa082a24dc0d52499118e1a4955088b3051440841ff8c8e07fa225c431122510f638d89d28877092c24d442f8df21e92200c76713e50f2670b878d1c290d1e3ca878d1bc5066e72b819b1cd50d0e1a1879528990d0ea1e8d0081e319d449a4009801250ec07883a500110ce6a49852281e300240b1953501e2539c2ab8419106e00e42ed84a881e30024a9a80f1008e15143a6850f004e038407380d913d508a6b2b94a281e300241d280f104520ce4004816329ce51d412294a30ef2267a114c0f10012058c19c94e70aae515c114841508c612a459f8342867303c4004874d25b6267a078c00902c6106407880ed28721f9c22593cf134a244c2e182451cfe02249e0917f050207c40f3c1c72a5a041401540f18012058c20c8557004e1d34a9a898513d500269ca800908020442004c0f10a8a151c00484c7108d00261d980f12a6a10042b680e90a8e1514004899f11120116162803d886e00ce3088c1b0f1a3072004c3b301e254d420080090ada03a42a385450e5a139ca1c87e71592112c21a845908da170ca0881c9108a04dc28482272d02533c19c9189006627ac01e8f9b2166431c8608147079224640898347109100f601e91790042089421b8611168500f6022826b0716079c217803d143e03447a241e79e56079c7dd403d885e287c86f91072206051c01e442f8f2a10163cd87d2808b011401f8f4688031d8c078802728ea0ecc0b085570722106420a930722f24e2ca9d842f0d0e19c219cc6670cda1272078d39525b6044496d80f1001210042c183390809100696d8009080246cc07893cb0e3a00243c1833913d510060568404868710f44cd840081e3002420c83430b86504421d816101e2155c263807a8c231e545a7443b88760d0a03fd21d00fd131e38e84c58dfe191c3a8443b8b8202b496d89ea86870d0c7a984bb015a481c202d53513d50d0e20c82d781e2130a142d2bf2386105499292f0848b06fc28381c4801300240d683b283f71b6cafb41e7854e07ea088d53514190026a9a92db001100e604587911d890026506941709ce1cb42a28547001211b496d83b3035615b401c93c129560224074847704d60e2c146966b02f60094a3c960d044e089421b81e713d607ec7978f2b1e823ce41a18111087507ee06880bb248e0b5a01cc4e7282e002423683b30356170c96d856d080a1af42bb85470a8a1cb40ee8a2f050a131421a8039111209140fd876702f20da41b384c727bd00e679090191e9e3f4487391110f7a00e20fdc71d0a8a083c1c989d90dfe184432381fa969f1e6c61443439e8a3cbc79583431e81101677d8fef1f363cf420288b6969b361c3c68d889697009c4f54009801206ac1d94009804e2d2c2a385450e5a505c1d981af03ba46cc004899e96973c4407883b296871ccc3c68c1a96832b343b18d50967f170c24a4b178a0a142c0e34a41959a562c52084672b112b363b3934a8b572b342d585a517dd2b3660b85a317f12b0645b87bd8fa21f543de87c52bfa) (ReplayFast.packedGroup 6 0x528410042cf8f1a0b3c1a14201840204fc2a644879c2e05c46a742ff868e1e34afa42cd883a025a087c751012e48e43709289021d08061d38201012e46cc20e84a88403009c2a641a1a3e20eba0cbc45910263e0a0c5c243040105960b2818a809f13b40274165917205920c5c8b92106174c83c41818e921d0c37741658bba173c83e40ff98ee149c640400582ca02e40b280ff000a15b491b9625031e062caa486d8800b03fc0028165032e47ac2a8818116062a64a04839b0ada443a0cbc00502ca15b4a248e971d2a43f40b38fcf03422c045818ae9150a1c3c37c82ff15e6133496a88a881ff00140b280ff090e1f044349237031e0e040e280c7059a065c81f81711c2e0e64877448fa2b6070a243c16501fe00140c0847486ff2cfc04540ff81fe1b640b280ff10d2063c91b838102ce0ba41bf89a704a619f41b1920911a24b7c3c688de86ff059407f886905d2063c91b83810f82059cb358197059a095c1b1920911a219ca166c9c51839065e0c792370af60f2207fc00501fe15b487e40ff800a05942b68475210a06840cb80ff2b163c7a0c5cdcb1bca16bc6ea414f89d20ffc29d4123822631f2081d64b011500160b280050173009c01c400582ca15b40028103024647ac2a885c908da02e41b881bd09e2062c5818a6d07362a6205cc1bf01fa23f45808a210171048e091837103162c0c55685c9037a031c5a184f082470dfc83390fb029a40fc7a180cf03ae1f843df93a108da1722081c0050ada05948a481030b9206f4247848713e240fc87d8fff21ea053c87b4103800a15b40b2812322b627c447e8fb1207e43ec8338f4321de2c0c55681490732040a145cb411c5d048e00281be817723f423a400583760a2c2b6816503720014a0e85c908da048c25690fb20ce3ffc7a190ef059a053406783250636075c85290db0fc208f43df821d054202ea256c4ad14422c02091c3170fe60b3404584ad0a0100160dc837f21f6419c7ff8f4321de053406781d70fc21f943df8877022a43d40028a1f054202ec48c846d2a12534473f92e911ee54ec165400586fe419c87d814d1e86033c0eb87e10f9e1efc87781b91ffe0c5c0918005016e0a9c85b94d1164112b64a1838707122caa246c48d07120e045aa448d97360df46a6428b837606e40b2856d095a059c14e8b190ece507449d81790b9200ac4d9846d169e0a2c1d882df043a12348528fff064a0b32246cb51091a0e6c32e8b02891b29b41c38bb6851711b4886906f200a3d14067814d03ae1f843f287bf10ee520405d81151e1e441c24683eb0516089421b4b5195320e1c61b4b4f9c2a38047178cf318360e6c4cc4b1982ca15b4256829d143e27c487744ad8372059c25685c893e327c45a78b18895b52d418b846d2cd60b345a784ad18350b3687d9067029a419c7ff8f43019e0b340eb4b4f93e20e041c38c48817343ec833814d20ce3d0c06780b889e3121c247910b208644348029107029f13c40a740b9a07e3d0c05c9066969b190438d83e525e92d0e1cc8a6c968338547008d4d19e605c4a4e48df91be38ba59fd6230f22237a591c6a52a812c861d7834d022e068c3de44ad9a9a324c71782e9073212b2510ca85070a294a4a1cb9b16020e0c64947f38e3e529232ec387192912b670a89431c010dfe1bf84ad070a49221bfcc9318920dfc59544ad97360ddc6a64165a96e0592242cddd09031e446ec41658b9a15b42e483b102ca17642568481090a03cc4f5818b0cba0a2c983833a81f703ec3f944ad9cd61784747416582ca06e42e6416582ca045c1d741658b9a17240dd846d0ada2c8421a8165034628820b2c5c91642176473f84b1095a05942878a0c96432c840d189ea964329e42ec4165875605944de4b1782aa0d344054a21944217847a64b1581aa033c74f4aeb95662a2c1bb8a58834306840c98fce959319d433c8a5895832c3c3f68a5a869f03cca6382e32b8208ec1a74ab9a52e31441c08ca094f303b49db4a418e3e1392166c2cd0fc1284e6f885271c1d27f61a6875693f723fcb2b89fb06ad27ce94b8a8c93b3104c20683c493a7498471b497f86960d2403d493f87122c8248ec37f070a29e248ccf0900823d0a489c7911b1d20e6387871119b517662ec88388b9b173448c85cf0baa42022edc5db0bae41b22ecc5d90bb6175c83c45cd8b9a244a48cd1230bc24212489c5d70bb6420a46fce170af62c0a434d31f1a9d0c1e7de90e1060e424a425cc250732355a27ec4fd161921262b7858709c5204661492271ab502361b880af29c2023424c47cb94ba528c4d8478b94263f7235fc97f1e6d18c63c88af6889b1e4c22645c19de23e4c0c890548aaf1e2cb11444d8f321132285cd890af2385a282cd8901422e72281c5031f0e3bac0c2902c8a07140c7b9817f1d71140e0c8817d1dad13f627e8ae48a031f2c58142698d06544a087c10f04ce09a48ee44fd956a016455044e39c3e116e3c88e22889b356c6508c291a0238d41a082968867011c0268494857f086401542b7899658aa142c433066d07ee1738816827b0b9c119410ba27a239a06bc2e7101d002608592db0012042c01383910a161d8c09e876f20ea1dc42ca82850a06141427e8b2301ae1a9c318844d056e116a06bc24916461c9c06b861a827b042c96d85950216009c28080090ee2)) (q (ReplayFast.packedGroup 6 0xf2417f80050b5e06bc7e74033831e1a44506883900660f243c685af17361dfc06f8679049e236c2e48db91d121cc229bc2e90df614da167cc8f11aa319205cc0b9059d060e2ae81830ac914e6013872e8a6f133427888a88a030ba437a84f18ec259fa24bc1711921123626696628913241caa6446199b630244158dfc859f28341678e031a9e12347148461091233d2246c0410e364c0a167c4610f1a0b3c5a0448985de38bc6f28a2b2bba232c06644618082100e38f834d25750e7626493be859b0d4c1a680c710060ea40d842878dfe1d3a142d2e90d090106020854c833f2954142410b821638520aec19f20ed042e2d68db8817734fc2d68d1a814b43a470b4051a29212b2020c00b004e11d401380511c0601042928e2f1bca28ac37b84c901762e741c480a5258102ee2928de5145638bc8a48d4f09921bdc06680a59196210c26f81131929025e168882d0e650146020809700a2009c3b391570b2e45249ca80ad06e223cc0df86e10dce1bb40ab87c880a3009c05285c92932455c020859f012e014424680bb0856100c4ca86ad24da189406384968177165ca4c9157012e206c058853922b605744ca854f05c6107405d40518b2e02942e48041012e59ac166842b0d16042c05688fd050e0142166c0a50b9259ac0208097272a0b34028d25f143e0142085d49922ae23bca4b846081ef0e6408588ba81bf13a4387878d19e6306c5cd839b049e0b4c8c8820304122c8c7134041969602940b3859f0082379470b8575269a1eb446780df0cea4b7c64a40df804e38ba066c3810cea1bdc3b5404189120d6409f80a50b92505c8ab81b90376025c01387f30ada13c4a5181a325021afc3c5818f054220b41d180df01ee010406687c70f7e20ec3f0839d03ae0c6c82f40f79d6e3ba478080f7162a21d2278c489014a48e40bc813f0b92505c8ab8097071607ac27881a2891304fc05285c9282e455c2cf8097004e1404013966b13e2100e274870f0912100a280d4a30726068a278c50f118513a63c68e0089130f248a3803288071e346a643d38e8a0eca052d34101490b362ca80ad12c623f2145ca0b0a6e3b8c0be8eae850b3dec76f8185204106b678c8fc9032241f20c9cc671a963bac0c98eb880a311d41458675079200cc3c6857b1a9e014464a41238afe01ea05dcbc5106e05fc3ee40a5814a1d340d68741004e02ec04b81570386230c0ae806f075e0924a9681232c3a0b8c1c58475050a287c2cb9280850b083c2204123812e070c46184750f82100a07ec6830ce102ee052841d0a9d029605280bb035a025ca96802701fa106407993d10a1e10ac142815702ba071cb0e8483091201ac166918b02450b3653386dd0dc61d42142c7eb01fb029405d81ad012e54b401380fd02c61d143a581b10746119c06380c5081e2f1ca1d81eb13e2287c0918e8327b507ae49d941d263226cc29d802a8247287c09140fd817606b404b80fd03d6055cb0e806b07160eba0f5c0fd017606b404b81eb038a45240638bc70a9d07ae04b952d01fa029405d81ad14d205dcb0e86c92932153c51e82e3082a0e2c98c941d0dda1a1c4d983c4831f00cc1cd834281fb02ec0d6809701fa055cb0e806b075e0a2414194da81fb02ec05281ad012e063c0e181c501fa03140f5418f814a02ec0d68097004e29a40e3961d0d92287ca4c854f22fa0b8c51e8415031e048e4f8847521e23ff47d690eb09e6048a0c7d555051211d4af98284814b025c05d834d0e3e02943f580bb012e063c0e280c5035a070c098834d0e3e029408c81eb875e009c05484f0831f02ec04b834d0e3e02940c781eb0fe50296a9680750149063e38f834d0176025c107818f03d7455ca4c81b7147a125205dc097035a0b34a1d83a3004e07ac2cb80ba83d7025c0d682cd02c606c43a2874b08ce50ec07283a3004e2c5c73182d903d6025c23a81a307a61672166c1ad012e009c16684e9038607140ab813901fa039400f80c905b20dc4278c47509db165c05644e9859a06b404b802714d2071c73180e505b21f04a0b85970f9611d2201c59714b90b3638f86d6835b025c9d58097035a058c1a981b10026009c4cf4285a8fe36120d8c1c5162e071a0d6c097076502960ab961d0149063ea968284814b055c22084e507d6577a04bc54d014a0ea4013874d012e46cc20c84e8814b5284052410f8426508205ed19b0179029605282cd021d02960528b1e82c30e34506410f8a9a043c1d3802709e1043e0c780a50a0210cc0ee893b283a26cc0d68403127605842a8836d167a04e4373810e831f153405281b1074e28a4052850103620e9c013843303ba06b4434818f178a05c41e441b1814a140421981dd036206b60d69499145d06c628080270e5a029421981dd293246cc2cb8a2f036213b22adc6670cda126229dc6ed2511048e0918dca8a03153405280272366165c3e091270d764472278d1b309d3165c25444038dbe1b943a840a5a9420292100d03d1f5a061478340a58a9a13a42e38201075a07740d781b503660584052836f06da2cf4335866f0dce1bb40878403092d029601383ad02c202943a3841d0ffe2a4c4fb8a1913c6260c4808a1d133a15ec99f40a589e2009c04b80a50b2e103c2ad44f1804e1cb42cc858309db27c407dd0ff21de40fc86d80fb1ffd13a600585c88403) (ReplayFast.packedGroup 6 0x1e4471840f792ca03dc69085691a8a19746598c4f0c0e1c3c1738d2f12be0a6232ec4cd07ba16cc1a6864b1a5e4ac45ee82990aea1ee443f894511220ab4507465b89920b9c37d951081ef259407b837506f219346458c3b2466193a326c1e122c503de908865b0cba0f7432680f719d614de212849710fe216c448940c81ef484432d83dd0e1e0d3432593a52562239c07b8bbd180605c49fd85368cbb1c3c70d8497228e1eb461088dd0c964fcc1cb8cf88cb71c3c6d9914717ee192c66582ef0c9f0e5c311464d87ba16cc387839727e6236c46b94c3227646b2325c1e10c4b458c6db925e817707848b1925f2a5a27442a585491311010601980bb0082182669e8dfb02e236ac2128e0f070219d400b8dd280831e346fc92110a0a36a434e8d3b008233841cb87110efe174e46b887b2b763742142c63b050a4bda2e3c7971c1914163c88e0a817702ec01944978b5a125a19ac2ef0e2e0e0446381e322a2499460b40f7a422322c07b8c1483c7231c43c88cb0eb613342bd957a8177078c18b80bb066a14144e9454f899a05c42d68501092d1416230879105de0e5c3118e1e88231c5c266857b02e213a20f1c3350176078c6ad8ca11be238dc384880d1c45078e19a80bb08c21c3c19a80bb03c2133c2d9841103c613be3c88cfc88231e4464e8c2501ef0de407b41e38e524f14896961308220e4c1d881e31169133e3c88dc288c31e446ab433581761e3483880bb0f1a08b43cb8def0b1a033446388792882042a051c58d01450b3e0899630855319cc0ad4287a2b625ba116c7971b89042e3cb8e20814f37740538c1681bf0ebc4c483b28177010404bc71b0dfe4bdc31d928b11564b8c974824311c5010638d81e1069a458c92f826107260b8416f89b70ea61d5c3708641066a32bc45f4033806658140208ae90066025c3b28acf241a2bf44ac83dd0e262c043498af3099a2bcc3af9171079229b45428a99041227e204bc041049a01040198b010cea2b3c4ac93410b3e27c4579893515b9010601980410eca00ccb0280410216010404b802701160c8c69440978066010416780bb012e009c0458323045a377c1918171099a4aac2cf80df1b3108b61918171099a377c11685ad01bf109406f422d998e48a45f840bb808202ec085c02701160c8c6e540bb8066010416793570175037e2b2924f2cc902ee013936b01161a3419180971a5202ec01387e3011502ee266802701161c2412b875f064631cca778d991bbe1bd417484252aa5025e01385050115021626687090b5a0f7491182bd10fe224439c88d48083010405d82cf010a389c04586350c0e00cc70a875f1c0213343848c930dea025c67982e7034a22c460d888d25565994b224097806638048958db92cca223443d80df02ce4de2042c825008300cc05d856d0e32478416780411c02285470a8de3274a025c6dc8e270d2648ac212871307ba21fc43e82bd128a216c448886f0a5211ec2538a0f11aa13ec35c822d29ba131c3e18085055202da020c0bb08c20b3c2b6867500661c648f0804122e24d042cf810b0c660a1a230c03307934d043f981b926f10b3e90680328217042c1678c7d08c221ac96f42cf879221fc3d68891119e4b7c16743c9899a1574a71865718ca14e4663410b9be632146d68e11212a4b7a078c609099e22ca05dc03313e215b405d8e011a9a324c70a8de3099a0ba40b883230df6022c0788cf30e2e13c48de80de81e31bec08983231c2a05c41748e01099a285c50a83172256025c6dc80df084a21fc43e84f1056e216c40a84ef0a5214b4253831126165a0a05dc03313e215b44aa808b237a042c69a8d3f1a5202ec0788d1a82172554045871922d646f49a0810b0b3e0f22085d3410b3e042a1e4cc73190a03c4632410b85d2042c1e480cc88d305c432743c9918e0f2443c8468821737540858bfe87930ba446391510792227c04581710a0b0c8c6ea4469981230445ff95d517e10f2617488c722a2232c44f81711be63754a0a95dd0d463842053c395014d037e04b80de821705c48b6889e812f042c7004033812e00cc126c0270f7902e6352953e812f11d4019c0b923de00cc7178505173a19f41e48e030172325470b88df099a4b7c463887929c636ec2348097049a19641b98cf50a731c5c44b446991be385c7178b9d0cfa4b7c463887929c636ec266816708be196c04bc42b1c5e2e7433e88df25be23343fd8389012e547404d86830b2e3794234850b878e2022282c033192a02e401988df2292380c70b8e2f02ce133437c875b296a4c6467a82e50e2e13a4325864d28d113a637c83870ed6225c46386572afd0f2605c91ef017200cc7018e170a1616646c483c91c5e2e741c48505099a325437c9675107a233446387c110a61fec43c80970cf655ccaa395330d7630740b393971e424e4426e82670c7650b21e4ce2f099a19dca5a838b19ea325438b8897070e3a121a3c4252362538a17fc607112d037e7008e15192236e2067c11f273100ce29c84e901be12b405c8041068e1e3417f8a15142e324c2b68597079248dc019862702363ec47e696030a5214b42e4882d018e13741d183a71e5649147d38f8524963e3411880cf0f6900ce5068033031f0d34a5e818e8a7721bc976418f8ece0bc438f88f881bf02e40209149071651242b685970aee))) (q (q (ReplayFast.packedGroup 6 0x5c412c93bb0d3e15d449e8504814f00cc0f080330082028c01285bd0c0629bc300859b03c609ec95b822508d6105405394d8844b00cc02080a30b7a18042cd802503c6180c53b822508ba0dc4146823707610a3614695ac84f729bc2078b5704f6548a219c1c322b60a2a112c1c7038a04c4ac540a7aa46029caeb821e83c716f421986a50b7a00dcaa792b70afe0b3a0b4ca610d7649aa08cce370c6a38d2066c77d0a0500960198041014616f40f1858d096a12bc248859b017618e406682ef02d2182412b9235041256fc2fc854b0c96193c08c8025003e0894818905502fe02ac778464f91fa02b41ba947f2a0a4862325d5d714f245f411285c08c8717cca0b92808c73488440846238356499a304ce071c6a188c70d45d38a1e037a2c6c03303c20104019858d06a616f43018549130210cc06f458d806601042de8603130202ec21989b701820aba2b1c37906fa2cc227ac6a507ca1904ae244a78d4a1c6cadc810f03be0f9432095de855f071c40581c4841b1c6c321820d2841043e38d8643021d078e352871b2b7216f40f080bb08fe12d425784b30a1e12442cd80cd0bfe05a44ff854b0c865084ae287510406120c378811d075e0dd4932882f108620541578e0f273e078a157d2651062201412b83950b361a7c38882af2432047c0e093b712d911fe2de81e10d4a1c6cadc86010c06166c2a4857f0a1e22aa108c2110c8654fa22dc7911c3d0b3e1f2897f059d076e12c8c28806f00dc22d879102e2383c6c98ca10e12133424692970a0105a61778c29181a193c60a40d79c6a364c3038677035103366708d01179233ac1cc80cc806f382c71b8c25006e387c42580cd82e22662051c033008226b405140a78256076c0e140a38f1a028c0198041014e34f4066838718a1033669886f70cea16343b588cb0f2e356440a8cb518a2082c06b95dd067e05a2053c381014e338c6e9858d019a231c8a89265181e59acb3487cd1715029e0f085bd014e59acb34961d101610460aa8393075d0cd612987b12ab5029e1c0847f014e15ec2088c050dee0cd406644118cea10442bd8381072a457c63c44a382aa4f6a23fccd70b1a0334465879719fe20541058c3d2bba0c4467d8469867e22aa220c6030eae531c1d943d58e0a337a143c9b70e9d086e352871b2b7207842de83af076213841aa874b0362152423340a3808200cc051821b0f1a41c20c6c7290319028e14380a30f2e1e347068def1c661324303871308d20ba40ad40a3850e01043c68729031a1e5c0ad8e0d1bde163406683d51196210c05143d587021e5c0ad82a9184e0ba44639151113d0cf62de81e12a5a59a4b0e820f020a0852051c1711c42028c6ee42cf8182031439483eb07ca11041ea821300f50a1e0208033043716f405d418d903a086a067d12d019e0cf20c1c425099a1c3c9f984c111ae21ec2b2818302ce06240c68f7f050e3b8a15ac6d30d961b542788562852f1d8417486fb274509663c88c2483a71e446ce41c985d20b3a061c79117e9010601980410b7e030c0e98d3b1a423514349800b099a16b4212825917ba4aa497f87030e3215a46ab83dd2cca2234449887b10ba21cc2b2847f09f6059c059811f0391096621285ad0d2616fc97f8c4b0ad232cc1ee8209141e2234449887b10ba538c23d85672951074eb4685bf281e4bfc62581d31c1637e46068e0704b233820e9cbf303a60a5c15a84a30e125994446889510f644ec3d78823092e33ac10483268947386c67c8171092e20d444542b5945a387c05b8e30852f370c6d98dbf199609660b8922883a730545fb894d016e3082061c0330082030c0e9940f0f2e34e20e9d40f189616fc97f968d070207843cb8c0b1c0a03dc66f40c380660104061940f2d1a16fc97f8bf303c24bfc2b487130c0e1d6c00586750bfe159c0e983dd0f2e350c2d6866729c5074e3cb8d1e818700cc020940f0b7e07849018d0d0d1a1a8c35593c70e06030a07bc40b2c6e0a5a061c00b0bfe1e5c2b3867507021d6c06181d3118e03343b586c504b2367415a80b701ee304a15ace19183e095c1a3425999d2332405b8cf683a70e0443c915103a64994609944117e9074e6749441199103de12b8395056a4992020c0f70c1203dc02080330f1a36a494892110a0a37e469d81d32cba239c1cb8c0d0c9633820e9c5d31bf103de02080f703a638d46e38a3b1ab6388c05bc3dd0d321c4c30384cd0b5a109424b887f10fa216c448886f08fe11ec25388d509ea13ec35c84a30c72537449c84c70f86096405b41e39be232843e980d7135e137a0e9c033008203dc4b281d31a4615a46a383dd0e26181c33a875b0cd9074e0e981e30c0e1c4c3cb8def099211a41748c9e83c71e5c71941d392ca078c0e9865c8cdb15ec33641d387ba1c4c3038675273e19bc0e944698eb61bdc2c6932b0199074e1c0820b03a61b5c63c846919191b5e9cf8411112e16346ee466f8c9619341c9834d04c2078492f871f0e260b7c1708a41136e047c4e887530b3e1b844d488708cdb16b4a208667868e530c43f41d399da30f4266857b0b5a1be40e992de8cbb0e0433a95251c3a24d46f541e39b8236d4389857b1b421bdc06681e305d231b229bc17f030a391207bc78d008200cc07b8461006601043c680f712ca4844267865d07ba1e4429b8e1e8cbb) (ReplayFast.packedGroup 6 0x78c0f287911a5a31346a1858b07061a04380898e83cb1e4468741e38f222d62061c69103c5010601d9605007600940208032816f094caad87f510f2454489840a3884619fc1be80a28083030c2de81e1258e009c02080b72372079411b825917161c244068b3284b315d415a42379af21c244068c5c83cb15d45d382b51b2102de01385750b7a078496381710d2202dc0f288a9127a1e4443f8883072e0e649048237084622b458d80a7168908de5f480a719790796348802704f607944068575164e0ad462b41e58aea2e1c15a8d76816f1a4401381712cd64d843788791016e35dcaac8c0a816f15d426581710e1e22a449e80b707322eea061c0410b7a0784963802702e21d8406191b91ae24ed45bf848d08460df412980a110fe1fc432888e88187009c0b886910f22030c0f285af1b9d07962de81e1258e009c0e995071ada2dec0588e410cfd030e013966b0ef2159c9da8c01073224f2020c041004e030a0e4ce2100b233b2020d2db0082009c0e985bd03c24b1c3b08567237202c40f28e211b0632345ca852b0392044c0508e3f272a38e20f2c5bd03c24b1c0138791191235fc5c8837905d2044c37d867704a602841b28a270d021c0460981f32cd2186c8e1820f2acd074e03993fc8187074c6fd4041804e121201dc033007601042df92ff0ad2312cb46800b281e030c3af81e5099615d411b82591a722f4c65486350de6069462242598e260f742d694e3057a21fc295889117b60fdc65842378b7e4bfc2b48c4b2d1a347c5e78ca50c6a1bcc0d28c4083cb349468a8d2d0b5a5994212860f111a127c43d95ed0bf5030e2df92ff0ad25a3468c8d331a860f74b3287130c6a224c44888731182349c26486f30a5613e439f811f067e078473183b2808300ec01280270082348c6ac8d3d1a621bcc2958d47084a16b42ba82b702263142020c033004a00ec01380c32d32010407bc7911a7101062d787911a3e46e402040c38076009401387911a85025633c82d3049e09da020cd391a1e07945ac403b804a00cc02085bf25fe5a340058bf3281e02540058c4b0b7e4bfcb4681e11a1a17fcb4987030ace0dd41c8803b018605c426595bb084a21fc05b87f111222cb45939665165d030e0618059182603dc70c40c38ec230d46748ce70186336201dc03b046e05c421284970fe22c4c59d80f716f108de5fe8cd101ee375a04ad40f189616fc97f968d03c234342ff96930e06159c2c88375072208dc12c817109960a3404a8b2516da1404aa5428d97c232dc07b8d6084b32fbc6d780f7198908de5f68cc301ee366a020c025008200ca0f2c4cd027502de1bc82e90df613c2020c041016e009c0f28dab1ba638346fd8c830d26016440681712b76109467187070fe238241f88b8a83cb02ec12c86930a6607946468b3302e256ec108c4250fe1079612c828d0e1201646fa87610a9e33b4340870125b613dc2b38e1d0187181c0e440bb98f237bc6ee8da106f2084205bc041004e030c3488533016e02ec0e981712b7610943f88791170d074e3c88df681771a446e48c6f16e605c42d8842506f20ba433c89670fe243b205bc1d325b616cc34885670b2202ec0b895bb084a24f443f87f1072e1e4442d893716ce2d142329607016d02ee3c885b30ec202ec6bf8b91072e094c67488991c321a0438084f683a71a442408171084a125c3f8879116f5030e020802703a614cc06141d39b2a31846d382371b45030eb4c81e50186074a0f2c1e518be314c5928c63056b0df404a41e58e1e0de417481d30f2216a40f28db0851b1a4c7108e0d174e05c421287f1092d09ee36587051bee35dc33f8b86816f2e4405b8b9e84b336ac6da8dc518da1c2440642378e0a2032061c5750b16357a020d699008102ee6fb8db1172213ac6444041804e010405d8c0f184e305c6028709101a2efa05dc2370176096413d954b10fe214c06187910e020a348e38b1b06ea4d9a146c27b0f221c0404a9361163509ee3c88c1284b31e4460040bb8f222fa2020c90d04f624cc12b80410cee02ec12c858b1b6a1c049b08c8d172a55cc8e691c6817736846ee842102e202ea020cd91008235e213dc9330732095c13d8677051a120432a87910b5237dc8ae870f27e6132436286d52cc10a360b884230af2028ca00427b84f60a340b887910aea0e6412b89990ffa369a146c7911afd09ee3c88d6c84b305c44854237846e15e42c58bfc846f2f942ba8be284231c242a740bb8af20f2c051c6c5056901063848d651b06153c62e4025806601044d680a3004a01040198d5b0176550c6888d3b0b7a0784b35966916b6587408289a31a8a575c26685af1366582440340bb8146009401980411ab62f741088d3b04b234bc23085690c0e34ec264869f0e1e1d742de80bb19660e6c6a285af0efe08dc46b4259895e34bc34f870f134616f4352857f2a9e4adc1eb82cf19660e6c6a2847f0b5e355c8a292dc8423356c2308d3b1ab62f746978d110d3e16f405d8210846f03bc627421199660e6c6a281e38e1e16bc9624025806600944d68040804b0104019802503c6078406385bd2cd6587420882ae83bf1ab438d95b90d5a2d3410881de844b078494182ae83c701040128033014f063419e40378fa63ec2012c0410066029c2578025014600da053c0250146029c271863913a6)) (q (ReplayFast.packedGroup 6 0xe6c6708183053237420c1c87f098e381c3c88e0b069a22aa0b7c24f084a1d7c0b786cd0da644d4b2e416f884a1d7c91184c110fe1b2c8da409f93de03bc282409780de013c0128033012e26ac04f8575129e48440f081830aea300c1cd816f06ea0bf43268b4682df48440f08183084a15e42ba8567099a59543af839b05aa07dc2b2887f10fa21bc0b78b47035a0a320b7d21107360b54b2a816f035a2df20fbc56702ce33540b7c1e105e249dc92f837304760cf204fc9ab242207841fd8182812f1c3c03784cd009e1d7c0128033045a05bc21294e3098221fc43e8843102a025c0ed839b0ff61e4464e8ba5145a28c41c18679012a0a4c8da809f03ee1b1436a894f0226137c407852d0a521eda04bc86f108622449088219012e0bf61ba83830c9a2ef41cd8c3a812f214c9088891108621bc10c91c70cf21c3c04b828d177a2fac17e8c0302261bec13884df078e149497681e10cd20d34326925f06e60d3c1b2428d8cf21c3c127839b2cee0a349768cf8851b078413383ca812f214c90888910432471c33c870f2caa06b417e8bbd051a025a17ecc211cce213a146c9510fe6300c0dc81130df60a320d6c679100a1fec3879211049e0e6c16980952cee026c16a81ad012e33e20d6c1e105e21c7c1a892770fe6497c93e811d040608ec08f81b90562284427d847303590b560568cbe84331c3c5988b1d12820e6c5a382f10cd249dc1a687f3015a080c5be811f0262283c08986fb04e2137c27d8ba1078e14941eb8219297a0b520b7c22d009e01bc0128033099e07845b78bf7049e08dc4df89c1138631ac38784cd2caa48443af846104ce11bc0b7816b08fe1fe43fa881510f2234c400855d11ca1dfc2138d630736332c178866905fa367c3e181130df6254a23fcbf72ae60a4c6b181f30dfe1a0c30a8d9f0c761bec6df952107aa2284665446f97ee595449e839b19960f2e1789277069a497c11d83ca88c348443b3816702ee24f41cd8ccb05e21c7c05686ff28d61bf2116c70f00de13340278025006608b426083fba96a0fec07781db073613ba1fdc95107362632116c9c301de133a027c025009e01bc019878d0af61d7c167822d07f6320c5c586f92662232c2e382cf1906012c67182e71ba65a1499780531c110fee2bd94410f5a0fea208d3312cea2daa1fdc8cf059e0fc459983f9919231e2116c2cf0af61d7c6368dab16e21be42669331119608b463682cf00963334173932f00a63702179c38707122c9a025c2f1056a012c93b42cf83c24ce2027c06f004a00cc3c6857b009e320c1c386f90cea1dac46685c7181e27d46d580ef1716093c2638e090dfe18ec92d809681df07841c580ef087a507449d86af04dd013e0f0857b0ebe13340278425288221fc3d68891119e0fc45df867505e62ccc154897d296a10f41678c3c87e3233c339404f98da19d496f88cd11961fec1168c6d0df20fc40278ccd05ce4cbc04b8dc0809f19d46368767296a1c7c6d08809078e1a0c37f804e87e32fe463680ef1aca55cc5b843d58d3e0e6c173932f26890d96054803485fb07841a892770c9a497c101823b05a22f1c0548a11056221349d042f39bc21b148da40ef83c20e2c8a483af076205e408b82e10156166c0d140ad83c20bc433483510fe602bc08e859b14ba06e4056406f804a00cc1798c8b1c4637e49088db3252a0784077862726720bf4675806f09c6376c08d8113012e1bfca358e1b07f20f7432d8fb480df078499c8b930c4e322c6c08ddb0b36046c481950900dd0bf60778a01056a138a077cc8b1c4637e43878db3252a305417e8ceb07360fec9f98e1b11ae376c9d2811301de394c04b943b1c3e0d0473c42fd9bf2388c90893a506ca388c3878db30d3a4a5422d94b5172619e46458ddb0df6044c60a824f05e20784500835124ee0d343f9925f023a4914001823b14220bf40dc8267079722ac10f42fd9f5239647c78f2d1f920bf423788ea86cb30540f08c8b1c461c3c6d992951bb64e94248859b0df60d94675839b05ce4fcc74392d886cb166c6ed8d8119160bc433494b5015e2e4c481915b289250ec0df91dd28ce0eca19ed18105c50bce01280330f1a37ec64682f31bba4e7c4988113067a33b41b28e2114c64dfa1b2cdfb19da1c5c9cf8c8d06ca19d444b43658c0e025c70e433d8226078437c8a0905e219a4a5a8b950cfa232440488cb078e210c26f8e4f0a4a38844e8834d056a1fcc92f81b9069e507c01a91dc85e737ec6da8c8d1b06163cb3a88cd1196224440a836519da0cf41fb8e1d1bba4dfc179433d9b0659d446688530b1e078460b933906790d964298db5296a0cf68e38b9485e7025c71042cf87ee326a15ad3910fe606e41a6806713a10a3626f852513a109ee38883d484b332841c18ba8846f31ac1c18b6e83cb328437a87d31be224c429582b683c70e241c38b2880df02bc0588371003e19a403782f2820b1a9c16540f785c243ca053d4b525c20f043d44025807658140124041849e1b44a6b4025808200ec0128033020a03dc0538d3c81ef009402081e3004e03da082c5bd03c24b1a053cd131a8e34c42ba91b916ba029c5ef80271ab23144ab981130ff2210c72740a78d5a031c2de876303c259a4053961d055e29a408281550bfe126c1d741e38066009401d80410b7a078496391b9004e) (q (ReplayFast.packedGroup 6 0x1a3c319945f0d85029e6508d0105ce383c38b8ba91c46133494a8c2905a6029c71a8607018a14946f887d3126203c637d921a818b16f40f0952d023d029e0f085bd0e36086c3e986ff11564bdc31d810103620e8c1f5945d106501be0088025006601bc04f878d0b8e027c3c6810b0af61334a5a85bd03c254b433a82a902b61e5c4668387174e1fec05380e3184e55cc04a8d91013612bc34195f30a1637ba053d4b5174e0bc4352818d0e52309c6579573009e364431f863d0245027ea5a85bd03c254b415a89d124be027c45085490476000c10f89ff092a00a41fa406f80660094008806f0f1a171c3c6810b099a15ec0f0875b0b7a19d4154815b0f2e232c37c8cff10de1c5c17384e9265e059c71996692292070c0e280c5184e2e9c8ad83710db61b9c16991dd082e19940358bc72a520d7a037c78d00dd0206104839b0d2e181c173870f07aa22c4a15881f09e60caa037c033004a004409e806f190637ec67182f3171615ec1739331119620540408e090c0e1c541198dd2810303f46e9406f827a16f404084cd014e30f4599871700de326c07880c72a8659a41128c5d02ce127c0509547234a19ea078c68f166619d42de8bbf05a6093c10480f1119a0fe208fc4e1088103c63038805112206a4158862118ba02cc1eb925280df04f45998389187a1c5c2de81e12a5a1a9427a871b00de2efc63c88c9119a232c3fd886f2ae2031462e817702f212bc2bf92b7130201ec1f5820d0055029e266857b0cea0fc43d6886710e603c409d811f2a8659a40b384e9014e330209dc7130e2e33ea08fc4cd0af619d408f8bcb05fe308a08fc57b0cea4b7c46687fb11961be41c384cd027a07843ad85bd023e2d2467d82932ae255dc1808cc1095e180cae18cd6823f15ec33a92df119a1fec46586f9070e13343ad82e709d2225cabb81671746070c04a915b0a6d03c610d806f0e3615ec33a92df119620541c380f10d9e1c5c66b80fd88d2203a078c6a50af619d42668767018a059c1b484e908be029c20f80fd1981031635281e10b7a070c13381c5023e4b8406283d70122590c27c40818cea04f43ad85bd08da281c6468a0319da2e540f186f90e2e0b9c09d8e1d0d1e03c446680811122305c26e82cd0262080c3ab86331fc103c64648ddc8103093c3478607119a232c3fd888501e255dc14980952ae2020421484d103ea1e8a09ec5bd03c254b41c583af076213841708549140904ee1c38ddd1262044c234842e81c716f40f0952d01c504c60f085bd2cd229a4b0e40f7a2920e2c0bc80f7075e0ec40f58a0481c7189c063882d0d5a085416d914f0862342c24c40cf9366299a056c70f04f501be352871b2b7216f403740a799e259d204fc6a50e3656e427a85bd05e20d4408781230d4a1c6cadc85bd05e2129c1a8810f0b3605b2037c627018e13740ef821700de071204bc5bd03c254b431380c709ba545410b806f82f2079c1f58850809f1ca433495df2842013c1f2821302ee04c4071404f8e52577ca1083eb057d012ea9686a522924c6437382f7014e1a1a008c01100665a340198025002216fca078785009e16fc8d7878506ce05e4625940f03c24c64037804b0c0501be0f085bf189612e4a649601055e01ac0aa83b2809f16fc62581e12c9a012e5348e632c02595c1d94011804a00cc037804f012e00447078dc70b5a109426682cf175219e409d8d93013e0b3c5d48ca10b5a13340258d010e2e0b9c6f8893124561fa443f887d098e21bc97681828023013c0378097002236a405685751ba102b601280330a0a0b3c640875f009633846e882e70996582c37d887d265e014c7034011809e01bc0128097006600441678575129e48444d584250aea13343af804b019e1594056887c819f012c0f086270ece059ca8786e10dce046c3d28371037e4a149ed40ada38221bc3878cd516fa19e49768de907ba283c07784fb11b60c949f9401180de013c9088025012e00cc167801129c621f443f8425099a1c3c260875f015a04f443788150e1e189c13187670cc21e4464e8ba5070619e40778e310d4e033c67e82e70d0609b4338842d2ad607ccb418dec827b012ca71887d10fe1094266875f027a05ac0b7867901de060e64c881510860b9c1c186830dfe37a4430827082df2cc45d0865b16f905ae5a38cf90cf203ba09ec04b29c621f443784cd25d902b6a71887f10a61c3c056813d1225033e17880ce827b1e448e38ba4815b538c43e887f10b6214c21284cd0ebe02b423291c707ae0f742458ba0815b02b4437894b25da362c077c3dd109d004600880ef0c0e36fc02984ce81df31ac387875f01de059c45484cf10fa012c665813d1b3d03be387950f04ce1b841728d9f18d6044c37d8e5d078e09a2008cb6f0cf208dc4df89c118d61c3c266875f1ac6108c050880711ca133c36086bb10fe21f444180ad10a61fec448886f0fbe332c222827704e60b9c32c825104aa1fa445992ed061636fc0d388af02d60ee400883cc812f013c03780250066025c07789311be103be6e38c290d42383c2d6842519421d7ca71887f10fa20540778259175219e41278347098e1b5471a8df103ca203c2348e3681df383c6e385ad084a28fc077809f83ca38da04bc04f00de00940198097013e51f46e8409f9b523034b2a9211013e2e2433c824f02de) (ReplayFast.packedGroup 6 0xdc0088095013e035c06a879d1c1503568b88c0d1bf2035469d82e906f205c4a198835113d03569068e070c0e4d046fc80d50b3e0f2467082e70e2a37444af922a813f00443cd8da8812b023401b8011013e035c9068095084a02b443f885b0216169c3ce8693094a03f2085d4150d1a004404a80ad10fa210c39a887f10b6109490685a7094a11ec1ee8de8812b004490685a71c361c4c1ee80951bb503f623d83dd1c61027e04680370022035c9068dbf0c0e1c4c04f8d210ec20ba407e409f9b661d7c008920d1b7e1c4c303879d1b860f2466582e701f9023601b808d01ae027c65041018ade23ea07ec6191b3d03de6988d4701e3149c4bc40e38c0e1c4c30c40d7806e1e6c008408d806e027c04640ad8ade538a053c40d0985027e3ca8010811b00dc008808d006e027c6e380111326388ca71887d1086029a04fc0370022161c12e873510ce0fc204bc42529c60af443f85dd27e1025639a934322a900deb028037012a013c3ca891f009d025601b804f012a1e543ce8e0c812b013c3ca8037012a027c1c180d7009e47bc3ce8e210ade025a04fc0d7009e1e548f780ad172a2e9c5ae856f013d02a6054878f0f26327206bc653009d03562e581fc819f161c2b78c8a819b0e0449f40979c42356404b8ba6815b37d44a340a999421e6464f4095809e1e5401b804f0ba2247c04a879d014102562e58a0d23de0252050ce211bde20fc8f98734813f13342d081710e1214042af40958f3a356202ac04b0ac6313a025c38306f20e1c5ad4037806e1e54027403780aa009c027804b012a02340138993006e02b404f8c5119420284599409f804e02b406289930f36027a050c62b02e21eb4a1f409f9ab62ea404bc2e904a605c41b18835287d00de013809f004e02b406289930b96025c2cb9625006d025e0508679099a0fc43d68867114e50fc39a865702ce14e42a88cd6812b009c027808d004e0e4c21580950d0624aa04ac04f004e027c02780271326025c05085a1018a172c2cb879b185237c4509873510ca217c42187fb10f2221c04a943f013605fc2f28683093e5592050c02717522ccc1f888670e6a2dfa04bc027015a013a025c055004e031402789930b96166405080a9012e360c02584ab1e12538487b404b80962e52054c04f00aa009c05480a19326383c6418dfb171635e433a8411014212ac46688530ad5031612c87ed070e2cca054c04f0b96009c02a8375015a025e3f385a1099a027c4968ba90ab22daa046c79b1c1d0156013804f0ba2013c02a966b011a1c7c1a680a9012e02341a6871f03fe098427282910256037a054c34d04c21c7c35284f5021e0a4492f83af01be0a0c13e8caf23f21bac17a80ce812f1bfc3228685082a1d52046cab904161e6c4c98d5b1c4605c46ad8811039e388a02ad333009e015404b8993011a45240b3943f10fa210c054809f8f36328202ad66b22924c64a5a838b283a027c37086e7125205e402789930b9602b42e885a110aa429487e8957035e00141d783b103d60d541708054815b1e6c71140a9870e029e39a8df0813f1b9c35295b925c20fac34340979c1e0e1c641408d9c460e1c646406f80de3e9c82f81911e0101bea81819503323aaa027c04f23de009202bc0cd0515013e0008033135a0042025c0a11b0500060088025006601bc0008097006600442de81e1004a01bc00094b50096027c027808d0cd2116c0ed87911c162e9426685af05a6327402b86bb100e244c25786031452074c53782e280af1e445d2838300ad023621d83b3178e471202bd10121ae02a40358bc71e464a9c05084af1225013e04f804e800307842de80012a8604c4b26400180964a542de81e12a5a000402b9149071603dc0bc83af0c0617fc08b882903261df4497405783b6116c3c8869f015a382c67e8ba50b5e0e6c12782d30efe42ec46d806b100a0abc05982b2800316f40f0952d0e5a04f406285490a96047415780c106e2143c4db83b3044e08ec1208249017200046408c3b177a322c64c85af215900069488525000230345e48c151842300c26682e70c0e15d408980f0800300043be92810be605a2000c02d0a06015c827830714d2064406a839b00023f4c7d491ab0c6e33e2025c04b011a025e12d80e2811b012ca5a8ba90cf219a40538e23194216f40f0952d18521a54169804f0232023419f83b300d62f1c953849f095e1b0c6c988a50fee55ca046cc2904b232845d481191c6e1bd404683b3075e01ac5e380a9238a3c14831817f032240ec8be8faa811b046412786951c1e38dc38483490696342c301852529b21cfc46087fb01ae0254341809b2be5013e17885bd03c254b43948caf009e18fc31e81d300f5012e0538e37194207842de8d010682012c313882d09ba550c356966b012e04c4b0e8d93011a2ea408c8603103202849c48f048097340465080a71c6e1bd47078e23099a4a54614804b0232069471a404b9942029c71b8d010682383c3848e2303c216f4352804b04b203f408083b300d62f1c1578a3900063a0431686bb07d6517473d410198522ea416996571bfe2ea408084af29c2364c0508e3a8203180c73a937b0d7639da07ec34105ce384c6f840a79c1e388c26685bd0ece04f45d4809f0cf2029c063882d2a8659a404b82cd026208941688d9302ce38d43ab849f2a8e))))) (q (q (q (ReplayFast.packedGroup 6 0x14fc06f8135139a26f41ba8167039254d492a84c502b606b471b8def174e37140918e20835b253c3c684cf19fa076c70f839b0e2200520adc7910f2e056c3e98d011be2371c71182e71f860d0438584711cf6384a091c67d084a005a080c21b0bfd0236008809f039e01940e49535011a150429f85432a5a565c0e289bd1472000c1b882130246067c219805706321cec67f408daa6a0d7430185ff042a04a40cf873d2a5a565c0e2843300ae27b43ab8cff0632048c30e82bb04ce2642032c011045a07e40138011013e073c0e482d12a6a0d740328167075e0dd41c683912a5a04040fa80390ede1dc43ca879d02ca33fc6ac8ba713da0cd430984511b210196013953500ca0e440e2837100720424281406586ba009c3b19535044a01a447e86db0dbe01943b6808d007214640d6821883f300440fc822d80120eba0fcc0112a6a283438e92ba839f0044a9a85b90b860ebc0fc8027039d07e62dc81f8839f0e341c882108233083ca969671038e146c08c8483081a073a10dc1e12a5a5124a9a860306ba03cc10d876706ce0da40bb81790b3612bc25b844908aa284445f89cd0ce209040f886af0e4e286c317421ba8920d740f0952d0c0627b41c980df05120a0c2098616839706ac1b641ad85b206b44de40a7814e05920e4d15b2892070a04fc0112a6a0ecc0e581e103b2077410d8027075a0dd41c68391045a027c01c87950f3a197c4928d59193e37bc12985811c420724a27838e845b0ecc00885c304360eb41c8838d004e0784a9a821180721e543ce89251ab238846e281710d260844a194225a4e616543bb422195721e544f8421b87660eb400881e12a6a07e6506871d00124aea094c12903f107260b881c8843305942c285cc824b1eec45b8124842f1e5c3c889d2842b115c2cd42139492265a106c111002106c6008819d8b7204420ccc19903620672101c73b0f0d08062a0928e809f078400895350096080450f844d132204fc8d9804e83fb165c47e41f783fa07dc61241fd8f261e6461441f78f1e309a031ca1f00c507d62ff81e38b9a00e2084c5d50b9e07e2052c1650071018e04580632c460c542ab80a52c8d03ae08481e2811b03ac04641ef92ba0c6c18c8fe4811b0234aa241ed83da57920f5d1f721dd079e48d8aaf1ff106767e7819d1e3d00c601885ab182216c460e41e5847a55820f1c51d03221bb44ef40a18e3a02820efc84906fd051e3b386e3023905060a3814083a704dc0df41cf8e4e0fca0a1c4590285073634389d6836312b406287590b4a078a0a0c1411ead06b61f183e70d5d048e0918eda820b543c13182c5020a29920d3d41d1276069a017cfb1216e43bc7a190fb21fe40fc0178149007e0344153946308124ca20d3c02b139e0fa20cccfb121b622047ff409f826e027a0cbc6db0dbe14620cac1ab015a14720c8c6db0dbe1472027cf09009e40fa0c3d0db1f4e061c81c41858a36013439393d913b5060e0a681451f9903b6076841b02160c34357833a800f0254535878b0d7e001c2e0417f8d0e4c62053c0e7036e029a056c6ed09aa02b2043d081010e3f720bec40707fa445a0b7c71d0afe1254a9d85110801029e053851a82db04dc0e3416ba64e0a92066d52d026e1cac06641439026065c0a18f5082d3071c0e281332b1504f6a9681c72ce20dc41c59319283a1b9c4ed4131838a04cca9681f103ce273c1e28517026104ee98682e2826354b416281f103ce279c50d83c10bc504a60948eb502fe3dba094c19102fa3b4a091c1231d4e05fc7b14123832205f476440cdace2046202ace3d1cca0644728404b80aa012c06641018e560402053c483014d027e395847702021bb404f411f947a148a08ec0890231046e11c91990f550076044817b003a0466aeb89db026605ea087c5470a8a01ea085c6410b11040609b939b08ed018e045879119290186031806106ad03fe07381be81fb0c147c583031f4503de4d0851e81e3044caaf880e81c708f48cd40d5858a03a4a4593070042041411040cfa7c2145205dd0a521de0ab47a140ad81120dac0bd40a1823a046c9ca8128813f148c9938a3c811b03aca56844e809f06147d8403b8b2e560c7848185207d00de3928333066e07bc4bd4011802200dc02791ef0075013e0088027009e00dc04f879d1bee31fc6d389e913ca373c3af85a312f21bec08984cb0a6248ac29a887d110620543ef808d0eca483469c8e0506f20ba40b883112d060734997930a813f15bc2c08dc8811b013c00880270f2a3832027c0e3013e0044013804f011a169c34984a519121094056887f10b611ec3ca83dd193e483464b409f8022013c04680a101c648343b280270b4e1a4c25280cf0ec20de4174809f084a02b4080887d10ae210c23d873507ba379a04fce190e26027a050c011004e0234027803701761e548f780a101ed02ee2e585c9004e15342d3852f0e123a4c3c991ef01ee0ba406a80ba81c71e7402740d7a2323f140ca907881ab149c7488618819f34b40788d42813f376470c86070c310236008808d241a1d94013804f006e027c3ce8c68813f1e746ce8d1f1b7a1d8417480e2812b3f3484081911e39023601b8011009e009c3ca86c6802300dc0088095011a1e6c640408d812a023401b801101ae31ac2d3920d19321c4c1ee80cf191603fc15e4095811a) (ReplayFast.packedGroup 6 0x4a0435f800906ce0e8c01f8143012a0d6c003897502360a9c016805b08120ffc3c3815d0a1a060202dc05b0bc248ba02dd3d5209a08bc3d9402f802200f42dc85c523de2832006c01b007a004409a8767037606e40d78019022e00bc2dc84e72946534473f80cb2cae0ec4396802700124f048ef856d0286176402d87490a26018c00681d70fca21dc032817d2232403c08a911480cb48bc36080d6801b41cc83d8f3720ee00340434063a1a2416c86383ff245d016e00885b90bdd00f6008805b003606bc00c8117005e16e40138393076204fc2c9400786b64a040038974803700442dc85c50032006c01e871d00c604d4a1d806500121d2c2a293d723d601a41128929036a0ea40ee85970ada143c21b80c880cb004400c803d2876006c2dc8065004e0e9427640658022006401e806328761c7400d806902be06cc1b6835303ba1b8437680f70e9d018e01e801b005e00442dc8019067e009c1c98062807b00442dc85c5003200f41d2806506da0dbc37086650eea2832032c03d00320e948b380110b72006401e83a5003600bc19f8063809615b401d403d803600442dc85c500de01a40b0805a803700bc0088019007a03a4a45801b00c602ec2a2850e80c700f40748019002216e41d28b37075200bca458021036601bc1b8833f01760d3401383530096035410e85970ada560c852806521f63d0c7ff90b70292018a01ec0bb004e00440688135017601bc01783710b72006407583a306a60414133821d0b2e15b4017837100320e8c00885b90b8a00f2075c5b903f9034605d802700de00bc00885b9072607f205dc011003206c402d81352cae0e3459b409f86e2091202dc02f0022170c2dc85c5042101162f0922f00b61e22017c09f005e06ec0dc81af0032045c00885b9069a009c1a980450b2e15b40d19281074600241ad8975000e0e2caeb9560800f1e2c00383250b81011604f801906aa009c008871d005e06bc2dc85c5008a0e2ca0e817704be4c641d880ad0dc20b849db85970aee0734137842d137a27641e7953a808b027c00c8027069a004401781bb035e045c2dc85c52bae165c2b680bb0746079402240bb804e0a740f581a1143e088405d8610813f46e40d8406381a21362017c019005e0d34031408d8dda273c0f6852080c7018c00c80110b7217141d291671419018e008802f026e170c00c834d037e01bc0ce839101d60ec2017c0110b72171400c806302be06d41d2914903ba0a74037809f004e46cc2cb802f26f615dc11083df00ca43ec04690f6819325244a8402f802200642dc8063013e009c0ee914900de165c8d983a506a60ea40da85c50aee088408790b721fe08d4017409f80c6006400885b900de0ea40af85c30b8a0d5c03c824b05ae2112031d1b90022032428381bd22b604b402485c30b72171400c914900c607f42cb84ed0ada0e8c0cd8ad10502027c3a4833101da176450f409f802203248ad85b9003207f42b685970746027c80f4063a292004406481bd025a16e42e2859f0032077c9e9835705be0b140318597058a10dc0fb40c98022170c00c81bf00de06c406483a301d70b64a2c806881930d542dc81bf1cd2165c276856d203e038404f83df02a1027e35e814a811b177450f406fa8760062032cfad207a0624877405180ae01445ec819480af097c98340518a3601340754019813e015c1d391670031013e3c882ec8033027c02b83a703ba07640f080112a6a283438e815923660144037857700ca089c16f823b0482006402781ab011a05e40d3859703323932046c2210686020e0f7895d1ffa0c7c851404f8022015c0f09535141a1c7404f81d903ba01442bb806504921d44370823b00321d5c16d82df00de46cc0ac872d074e165c1b68221009e03ec317813328490196087806480df014402b801103c254d450691b302b2027c1d381dd03b201bca688597166e088487e8fb121de40fc3be8405090d01be38e82df04fe01940879411015a46fa032c8c513421d5a028c05700220784a9a8a0d23660564396809f074e07740ec84e70b8606bc0da81b30b2e061c0328221229201443ca80c480cb03ec7ff8f4321de40fc0a0824928620c6c0938083134243dc3ea90f50f8a490a02bc09f002254d40e780650392032404680570a7e150c03783af071a0e44a968101139a056c09185430a7e03cc32188bf003226420adc4332b2e2642037c0650022015c2a1809f039e0724064808d22ce0e44a96810102b617cc4f6820300dd056e04f81cf002201940e480570a7e150c064808d22ce0e44080815b071a048e30085910ede1dc4091415b833e071439d8a3904250406461955c80af004404f81cf00ca0724064808d05a254d41ae86030bfe164408083af06ea0e341c8876f0ee254b44f680570247575c107951e80af084c0cf80570e7635645d38e21016e3642080c58514664d8420681968193150413c82010eae0d7402489ec811b02340b38011013e073c03281c92a6a0ebcaaa952d020214fc2a180df026a03243008a5d00de4a044f6877d0f0e1cec71b8cff193e37bc71086b7063a24c426584e8819302340e7809f075e54b403280110202150c29f80df02f205dc1b48367139a26f42cd812301ca0d7c00180c9048207c401583d10895048e008809f039e019404683af020217cc2b3952d0a86)) (q (ReplayFast.packedGroup 6 0xac4d0801d0a3500b62a28aff021d00ae00c800d074a00440038013004e078400791b32a6a1c7419f949f0a3a00760d582210075003e0088007001a004c0ee801906a60e9438e815f003a015c59b800f035602b408f401d8022001c0068013004e07840ee80190b2e46cc1a683a9074a54d438e815f00564dec00e941107be088487b86c1216d00ae008800d0026009c0f080190b2e46cc1d483a52a6a088485b86bd21fd004e009800d00320e948b3401b8c1605e40154013802200340f08110801f03a402881ab166d003600c800d02c6001c0088031005e18040078349002605b2007c00f006200b401c8011001a001c00c8027003625d49bd896c8073001c00c915b022e070a016c00f001a001c00c802d002100c60088019000e0034007802700361d8c0b1802f0a7e17cc2c88031007204dc09a83492b2e59c44da952d0762083caeb817b139e03d43b780ce8073004400c8007001a003c013801b005e17cc0b18591007a00c6013876328fe05b4b2b8357016202ac12183910d12532c93d402f80220064003800f004e00bc1c68031026e1cac0e196712bb25852018c00f001a0064013816a805f459c007402d804e006c1d8839106e2027c0b68228801f0044006800f0a8a00643a585410012001c050871d02c600bc0d1802d2a5a228a017c00f002200342a08596805b0044006800f0a8200241d8400f80320034003801100360834a1d802d001e180404c89850032001c006820d005a0dc4007860128fe058c0098099048600ba007c02d008e00440068019000e006c106853f001e00e409b813512fe070cb3883b101820e4c018859b026a1cac09b868b041e023419c85148063004400c8007001a006c0078031041900e6007800d002200640038038807b50ec9bd80d8801f00340088019000e006c10685f3005a50ec29f85cb02c6139c423837128fe092c121826b086a11744b588370f7606dc0a281250fae1f443e787ef10821f840eb80db01ba23c40079088805b00640068011000e006ca1d816d26f600b44c2802d00320034008800702da00e600d820d26f600c6a1d85f301b100b600c800d02c60044003816d06ae090c106937b005a18040e28e7f14f200be22995ac805b003400c820d0be600b40b1965726f60d5c08694a3048656b2016c019001a0044003801b2876074c9bd896a8037058c12382a5026e1cac09a81c3038e59c40728a3d2bb2148a006c011000e00c4301800d003217fc1aa802706a600b4024801a805b146c026801b9422166a006c007006217fc3018019005a045c0089535001a006c0db808f0322146c048840d090600bc1d182d9125e064c6a4877d24e6115422480c500aa0ae2017c01b005a34740188007036e0044301851b0906103404780910322039c2ff84bf08aa04641b48185068a006c0038011005a06dc28d80310c0617fc0738483081a12fc22a84510322184a00dc0070032004400d802f048e39f40e3402f8062001c2ff802f0022006400d965700c2180c01681c7076204b41c683910ede1dc41ef95d703161852017c0190022001c00d80310bfe180c0169535005e04b49e98357048e090c1d880390ece05e41b483670b36114422a8449026100e600c802f27a600b40088007003604b41ab8247058a595c03080310c060f7c08b9535001a085c4c8805a806300640168117002254d40068007007a011c0db81910a3600e438e8355004e0d4c511851d0e9e165c03d835f09a6297494080c1017e25d42b6949300620a8c2e040398022001c016803d2a6a029c01c403d803200b408b80112a6a0034003833f09ce006c01e872d004e00fc1ba83a306b6017c2e68a5d250225d43be8a2b1bca33d464a8e2f0d7e025408982e7054e3e14217814d0cfa011202fc13f0079016e93586bd051d00fe0168019001a045c01e80270b2e068a01ec011000e006401681172a6a003401e85cd14ba4a043be8ec4807b00640088007003600b408b800d005e04b41ab824b048e03644fd8019000e0034008802d022e006c017812d06ae092c12380d90486114422a8616805f001c0e3402d802200340038019005a011c017860301ce123c03483a3082e070c09683df0d7a084a017c00d0022001c01780a1004e13b2017c00d000e0064008802f0a0604a4084808b03861ce409b812d1e4e084a017c007091d0036003800d0c0617fca66845728fe0712006c00700320044006804701c200bc0db8191007a288c287403daa6a078ca9a94cd014900be0068371002254d4037809b000e006419f9149005e009c1a6859703fa15b42e689b106ea2b443be820b1bca121c0788c94805f0034a3f8371002254d4003802f08ae1de42e68102805f0044a9a800701490036008806f000e006400d800d043200b4a5194d10112542473f805f0196595c396871d004e04fc0a3811d0ada05dc09e83b102de4f040178511030212a2017c0112a6a001c273802f0306018c0eb80650fca05f443b80d7223a053c88a402fa10a41bc23c877d1b7500b600381c4801b001c00c8011001a1c741aa802d2292097c1c580ad2a5a05fc1d8861f07c226f2016c011000e05a200dc135019a074a006c0190022001c06985cd02ca533422b81d313f5001e008803d026a1d9c00d81bb037206bc00c81170b72139c006802f0e5a009c2cb856d0346) (ReplayFast.packedGroup 6 0x1b6c94e8715062e181c3b08765004e016402280771586226456989ad0f7a165457b877300ea481203bc059004e4b9c57b8a8900ea1ef2012c765004e2ac401280418f3a1ef2012c7650ad201dc547802715622a9c37993f926c2291c33c86350d1e4b9c5558aa30ebe132c21185710082011c2dd85b7004a0112020c209008101de3b2802715621e7462587bc80eb0bbc013823310fa57a4b028ad280d358145484053960a2a6c02c8ade80a346e4023879d004e095c52b953515da168433c80270ebe58149068ad30fb62c12023d40514da011ca028b1114d9011e3ce802714e100e601c8af10e122c3201fc5bd2cb500c60288aea802f179c0064003806200342a585490a8217cc2f385250ed2159c9e3834d24be00fc8b189bd06ea000c0e281670f1a166c06f8a8d00d22bc45728a5b15f6228437d88cb0cea13241158017117e210c26d8971083e0f1c97d941280071c7c233800312b500d64e683b280631da40068541007e19d400580750a9615242f985e70ace01dc157859b28121e3457d8ae5008e574440582f92292477401883710cd600d44b8857f256e074403d40478ed200fc5508a8d05ce1bdc578871715f6132c15781c302ce587c446804712e2014c21e8030808f1d6c364850f075e0ecc1ba838b000628e43b580b9008e232a03bc54b0a8201dc1574085810a29d451a8ab4810b016c547839914bd01de2a48067017e143a03ac00d0a9615242a085e70ed201d415780e50ba501d6006854b0a9215042f985e70ed2503c01f82af07661d342878a29018225c200ecafb15ae2c2457883dd0039007e388869f003d01c630393e2809b16fca9a968d0c0626b4026406f85ce12240d240658d4a4c14a0183ef0e4213544d9401f87364b12006c00d0032018c6258591000e2a5c56d85bf0c06009c00f8af700b22aaa031c019001a001c57d80270c61006600680190b22017ea9a85bf0c065a346259605009b4ebc15780892992177c0e14025956201c42b4401f98965a342df87230c8e51ec0bb8089275e04e40e3401980de001c006859100320194012801300be018c03a87910d22108c01c804d113a4b1443f803b003e295cb378607160a1a04380818d09ed018e2dc8062804b16442b3801300be009402285b90c0601d43c8801300be009402285b90cee108c2658057153a00f454482ef09821bec14d829f02ce4ff425996690642095c44786810e022c149e691d526be146c096888880eb1e44558402581861e4401e401980de001c006806509fa2c342c88ab50ace2b1c572916706ea1bcc18b84cb084619dc48a89110ebe172c1c88a8d14b60094174825302ce05cc0ba959715e214ac38481d52c62226c45888eb0ff622f435986b104ea006439f406fa3de0032032c027001900965638ae5151a296c17483772cf5007e16c9334801b0004006808718965a342f492ff0b96159c9a09535135a009403780e72992580400f8065027101be2e580250bd2159c15781c700cb01dc03a81550c920ebc0228375010a01bc87285ad00c9021654e8ab114e20e540424089811e5322043cc4b2d1a17a497f940f0e46191c686947b02f21b6ca6482af00ee01d49d7864908a256aa042cb0b153a2ac48af8ae080e30214552406f9522110c55240658f2e2be2022caed152a2b6402c8aa8801b0034022800715f1014e5788aa115ae0fdc5844045801a001c029400d800e00042f4849f0ace0034587859b15c612bc25c84b70d222b5421285b12c1621fc42d847b0f220f5c585850f118a1d5c57783dd0c762c1a006c007000217a424f859b095e12e425b800d00220284287835d0eae27b41d9400d802225c428787570c661e345728ad7226e1a4c33a887f126a218c1ba91e30d850006000800d15f20114029c78d15f5003602280010ace00340298b0f15c6004426582790c062bbc559870f0b7a2b542608399072e29cc3128a9e80a7003400086030f1a019433a859f0b7a2b5c4f98934801b00040068011161e180c2b38ae30996167c3af85bd0b722b54577870f0982014c2018a9e80a72b8c54586fb05ce016ca88933900a62c1a006c001001a0042034ca5b26622a32006c59b0002019430184030b72167c00693390f1a00c60348aa0801b50243c684cb0dee167c3af8aa10b7a19d456b8935151a2b04018914902fe4c641e8800c80d32bc45468ac10e2e07ea032c78d15c90006022800080c70334acb40618f2e2b4a02fc7911585016e1cb8c7480af1c143888a9c80ab05c4051404d809a2bda028c91d148e0dec521401ba83a006a026c5af15d900062e591cf0001011e17395c6808b16fc301403f8b96503c000403d95620e5c54e4021816254f4038802080772ac41cc8a70802300441cf40398e0a1c3c5764021a8fe02bc05882c5004202f2018c63305ce535c31d8b08805f1b844c5402d8b4e1cda015c6f7137500762d682bc803308c407c40138f222b82008c78d0f222c2a004c5410011003e1be80b6801b1b84a1340058a9a0012003c011000e004c00c800d02be54d401381e103ba0ea41a991b30b2e00ac007835303ba0e9438e815f003a1d244d0851b232601240d589c723b900ae2a2810f134a011c21b82c50191007638e949f0e9e147437081ca801f006400683a50022001c009802703c207741a9800f236654d40af833f005a))) (q (q (ReplayFast.packedGroup 6 0x2b8a015c6ff0c0e1c742a0925d229a1d4c546864515420b9c052871500d2167c0158afa80eb18ec03a408b8b7201260f08068806716fc01940418026010421a80490b390106048879b0082035404580cdaa6a033206ac09101271e6ca07805126810246020801315c62c2ca07801301a610d425d80cf0afa54d4005809115dd0106009872d12b210d4a9a8040807347bc55840138026459a00ec01905f5004e380802700c21a4c0698677086a4b6c2b387710026007404780d515ee2b8400c8b0d0b62582c746887f03520e341c88ab104a6295a00ec013004e1da4067801900fd004e3b480130f3a033a009d2db0126034c01392db0ace1dc404780190a4a10d406a8391002600e44b8807314de1e441c684fd14b6007427b804705c60b4c86640d595965144006406180c2034656a80d501a2018400c8ad480c3018406b878d26822b5a06bc78d0f362b5c2df8ace81a710d44cd84a101ae2b5c2df84a101ae2b5c069934100c1035e3c680d389422b5406980d5804e2b4a069c4a115aa1e4400c8ad681a31e4456b40cf849a2c02065c0d115de033c0658af1019b002c06640d18196006457840cf8f362ba2066c5bf03c201242ff401b9276006a065c0cb004e1e3457740cb8f222bb2031c0630bf902e63af82c28157001c008409383c20032047c5eb002d01e62dc806880bf1e745864057800e2b0a022d34d0ac2108c01ec0571ae200f4a9a8024807b015c6b884e70016017c022803d1add011602b8d7109ce002c0138d6d008a017e0f0805e80eb1bfc38d925b25c622ac92e928b25ee0d4ca4488e280af1e343c88d6f004e35b2025c0030c0217fc20c809900cd01260f0953500160032022c79d008900f63cd804480530fbc2da80290092146a00ac54100264a1c00840138026472c00985410bea012a009c5430a7e150403a802900f2004c04992db0bea179c3b19597026e05b473183b1011e575c107876f015602e2009c07900ea00a447680130a8213f414f80570f2200f496d8567002a2bda03cc07511da01e2049c0a7225a34ac16384ff07da1b843758265017100a62da802880eb01d4b4c953500f3150400840758a8201e45588ac30126004c2a08a890df60ba45828019161a1c34347860715ee1d842658423113659bc03a40938a822c2c3c69535161901e63cb8079160e00643c88b0880f31e5c03c87912d32024a03cc0130f2e01e43c880870126006457d80190cee1a3c38386070ec21bcc26584230e022a349b082e92d2e296a049d287161d021e5628019158d01e655980190741004e2a08ae100262b9400c892680271504009404b826a0e3455f83b080530fbc0254009805207743f98029001206ac9c84009a96a22841a687f30052054cb0883ad010e01e411f89fd0012024a043c7f30052054c450834d0e3e0bc431191dd04ce19ac10f80cb010e27f2014c0290dfe496a032c00713d500a603288a1069a0ecc11d83af0fe60bc43b3818f001210749ef8107014e18ec10f802909ad019638f82f1195d00060328000802f019400b406980ca01a201ac0650069018e032806280070194001400d80ca003200dc0650035001603280048197019408540c980ca0a1a033c06500cd03160328976817b01943ff40bb80ca0f7a05cc065146d02de0328a248163019450840af80ca27fa056c06513d902ae03289ce814f01944e640a580ca2722051c0651379028603289b8813f01944db409b80ca10b204cc50f00cb001c032407b8c0e03bc44d406580ca243c00c802713b90196032878d122d0196032879712110196a07879b1201012e032804b2cbe055c9af94e706260262025d35f083a475411f87270d4a56e402594e700f600243a6878101e612c4a6283b48097135436f935f23aa1c9c35295b90626012c2499347077a198c4d981e90c35012e37486df23aa1a9447f842b0d06127433882c1009501969af841d23aa08fc39386a52b72150c685853c80934d7c8ea823f009204bc685806481330fbc97b40958df6576a048c527223102360038a8880ab15e402a4089804e0162043ca3d0c51012e35291d50ce2474447a4001a98226e44db80008063012c0184077800e0062029c6f700a501a600685fe80b3022c1918044809301249494053884a15cc15b40518b8a00ca026d535006501160038adc808316fc0f093c700160132012c00715750066906804115ea006494e8041004a01449438afc8033009c0208b0500162bd43ce8afd00822414012802725b6006402985eb278d0106a9a807700820114034872526d61aa4686879d159d011602286790d1e01dc01282530082181c3b08059152a59944469133084a2a5a02cc72500ee009c02c4077804a011402086070ec2009c54e936b26ae2a24354804705d20ddc569953515da1c4c57086fb099201dc45986330ff22cd48e14045804e011403a40778c0e1c4c1ce88d4808b01040128027008a4d8436d80598f3a34343de40458ec229149b5935714861aa437a82e914960114527928714a6014452840458e0e181cb32888d116213245264041804a009c0208045008e45ac36d936114ae0164526404580820094013804500eb46e452b404584121a6c38a95af111a225489d87af10460c9a020c0250082011c1698933081501060128253008a5a34013804115c10116955859f22d6) (ReplayFast.packedGroup 6 0xc406e80330f1a0ba4273876101c203441cb93f311b2025414280da812b02540434089823a00443878031023a03743b0834d022e018401982e90f1a021c26486fb00f622cc41781e100be497c1ba82d9052a011a03dc6071156036a018c11d012200c408e81e1002202248b14031823a00c427e8031023a296c08e80dd00262b94ae6807a813b04740484031823a024405980d90f1a037407380d104a6047c07080310139047e1a6808900bd02761cb809d2359036608e801081671e3406e80e704a61a4408885bd0166036407485af010e040402e8b391d2a12f2059c4af023a00443c680e901ba4fdc25784cd0b5e039c38784e70a4a021c0f086010ace02cc08f83d7235221b4437887b11b2157c47381672cd2011a08fc4af256e494c1b8846a8167152c2a484af04a64634059811f256e1ab4023839911ce467c6a9411fa7660eeca3886ff08ce28a208ec11d019a1e6c030411dac0a03440668061241a036c25280e910b2149c04340dd81ba018408e80cd156901e600a807881bb1e6c06e411d8f1a037208dc34d00bd0216b35808480d72f1c0358555285e176208cc719001d01ee00986f700f62a841778ae50026205408c95dd161218ec94586ff03e61d4419f892300650466009871b0e3e2c2455082ef2bb900ee0588019803200ea036c01900d9045e00c89e080630064018411580324b32008c0190021044e00c896082230064564410f8032209a086c0191ccd042e00c893082130064b2a41078032160a082c0192529040e00c92328203006424840fd803233e207dc01919d503e600c8ce081ef006460a40f580323082078c019181903be00c8d2081db006470a40eb803234ea074c01915f1039e00c8a5881c3006454f40df80322bba06ec0191565036e00c8b0681b3006456240d78032351206ac0191c35034e00c8cf2819f006464940c58032389a061c019199502f600c8e00815700646dc40a9803236fa052c01917ed023600c8e06811300641c9408780322b8a03dc8cb124101ce2ff80c50c01017600c859a805700ac55b403d805600f202cc0730091004e0098b0e801f016400780cd1049015e445883526d9003e02b800f00b901de25280638e2601042eb885880bb001c585405980ae003c05540578f22015c00980aa80af03343ce805880ab1094266807a809f0dd414b403b805601b43c68ac68053001c03040278076165a00ec06312e10066007879100271c043408029000e01dc00e805d15ca47bc01384fd156a00cc174801900264d843ba877314b60dd4047825315f656040b381e12cd2029401c81c3076604aca4694d9257d00a60038077003a017457291ef004e13f455a800f00660ba437a87610032004c0148afb16121c0421184cb0c0e1c1c3479361113659bc52d403b803a022201cc02f178e01ac2a9800c803301dc01c8769003100e6b4c804e8033001c043400f801e001c00c801d2d32017200ec0070039003e013800f000e00e2007c027000e2bdc01392db0b2a02a402b8253004e023417492db0ace459c1ba8359001e00645708b0d2b02059c0f0800d00260054b3480cb0076030a007c2530e021a042238055001e20c435a82c88153459c0138391000e295a031c1e1002a018a00ec0270039025e0158abc81070784a9a800700c2020c0f080072a6a10e2027c027009d024603084390107009c4f0407f8a12508c3a580ce80930034302403380662a343c8808d004e2a2c019878d151900ce019960514f900ce03f800b010601840198048810701fc54084a5241a2a0c54388590a4e29fa040c3dd0c1a0fda03fd28700c20064111406d80562b12028c5bf00a101962f9809080bf0eb401783ae8083168c04b40378eba0202017c04103c2017c0178065278e06cc0f0804100be00bc03283a9006d019603b806c805f017c02081e10752009c9a0802f00ca499c0038a7b00a1019602f81b32681017e0f0805f004e019202fc1e1009f001c21c403788c600da020c15903c201040d7800701b60784003805f23de27aa020c00700820c5c0f083a900c2013c02f920d003201fc9a080d7036645cc8d9859701a501fe00c895880bf0784030831700be009c03f879309f901fe0f0807f00c1017e0f089ea809f0e9c1d4941d01b20dbc1b6914929ca1994370802f01aa1dd4054404183c20e9c1d4800700c2010402780d923d60db402d802f23de0c3c587404f87520e9c0f0806100be013c0d98019010600c416c8047072a53c2020c1e1000e018418b83a72a560dbc027920d003201048b9404f809e02f202fc1e100be02f406dc0192682256206cd1af035e4dda05ec04700b60362017c02f0dc21b9c05e875081b30e5455a405f83c20184955804f81ae013c02f40d7804e45c44f540d383ce034a06ac0fd12e5034e85581e7200a0c7c86f40cf881e1d343a284a3065e0cb41e193bc814b003403040918bee003203ac08918350186126804d08e901761268474808345c44ac402b80260104008809100822bec21a80130b36034c0308ae5161e108434989eb03c200ac43f95d5225e2bc42cf805c80572b94210843510b601d4584802b12e244a457840918082004c03084210d26034c21a80910b361e340528af910fe16c442d847b13d6078403a8b0707ba2bbc4b485410f2a033a052c4912c162be2048c0130f1a)) (q (ReplayFast.packedGroup 5 0x5e1d9835506a600ea008c38b000e01840188079006d002e005800e801b078402540058002033401380051276006ca0e80012c0a0334006809b002203cc9e4806b0dda449409d4011800a507449d800d0036008c05b400d800a0004066804d2c0a01b401584bb1336041c04b90f70b46447400682a105b247aca578021037600cc1c2807c801b00ac2d180cd0976266c745910b00da19d402386a1007a02e41559258800b01c4000c02f000201e4048400180be091c01780310002001498c82e10dc21b9c04880110132028420d80c8800b0244018801b00be091c000800512765074017801106aa01cc09c80330316167c2de800d008e0b8c07280f3037e01240b385250e9651ac01282e7020a025c036802b007a0404022801f099a014c33a86f9126a21f438b88b3061239b2006c355048e00bc16e9125014e028404f86e10dce106c3a74005805e52bca7f800905c6001407980588003009c00094af29fe002401c4001805e009c006816300ca005c02e8247055e039400082a4804b0bac070401f95b200945788ae7003e2a52016c1090efd002e049800a80531c4c02a400b805a0d64a9a87190f061aa4346916b241a03340148041001603ec06980f90186044c07e83dd00c50106078810d00ea03dc07a80770149002e0168359019a54d438c802922d648343c186a90016261c03f87610d1a4d042cf877b0e5a0e5402080bd01da02ac062879f019e1334212820911c201bc04090a920a621dc37d8360808300b41ca83592a6a1c64014920d22d61e0c35481030016261c03f868d2682167c4e585db13aa010c1048207040a127c95d87d901aa02a4087808d067e015ca71871702e605d443f887d0082216c41083d907b611f419487a1016a04843d3407f800e0182014c0cd023600a4003806124bd00b69a080512a6a1c6404987830d521a348b5920d00fe002400380db01a2011c06f80e9005a038203fc0eb0ad203bc06b83dd00ed01ae4ec942e80c3020c0184029aa6a0e8c01486ff001610fa014d53500c258140178119005245ac013806a80e354d401840618716001c018404f899a108c03840318062032a01bc0612a6a045a018c11d002202740f08037023a00c4009867509ce2b9408a8ad700262bec4b889348063047401b8013000600c402786ff03fe4534057803e809f00dc08e8ae500620214550801301ba0454085915e806f00c408e80dd0e1e0224008811700c20254042878d01c20784b3585bd008e01a42a4854b010e028c2648033009e1d2c37d835301321d1401b80af0f02030406d92fb0ab601fc0e086a52be1013e03d804f0769025608e80110112) (q (ReplayFast.packedGroup 4 0x34068800f0066002407082e701be004c2d7870f099a00140088111020a1bec01480db002e000402d802d0a76236200bc003001a01b400a80df0062002c04880e9002616bc387800f00120384002803303c201a42a5801706a60e8c9bd80b11451005e173807b00ce08cc02d88d90059003600a800301be00c4005809101d2004c2d7800f0012038401981e10b7a01a42a58549272a0abc06080c70132027c02d83b304820c1a001c00500220054018800b012204140078033001219d43c686f915f62bc455082e714b6000c00b85bd096a12bc259800d01322b1c02388ab0d2a093c0278b08802f003c00a80310066002c004878d15420b9c578871715f600141ba89710031000e0078015006200cc00580090f1a2a841738af10e2e024457d81e1000600141ba803f002e006640b8ae4800b002c048800528e500560058091002a022a00bc59f003900060f0800f00620004047826323ba1b9c37093910ece005c30287530e9e128c1aa80ff0175005e9c886272ba2152403381bf017e0262000c5bd011e00c40058263000206bc00781bb003249fc2a58549002e029c01a82cb07a61d2ca9d83bf1599005e131800523ca507416582c501c60eaa000c00f0b7a172c02880070be2005c0dc85cb00a2001c2f6800107461d5c0569449076d) (ReplayFast.packedGroup 0 0xe000c04380150062002c048800301d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32543 : (runProg 6 (evenMask 217) (s32543,get4 s32543 0) p32543).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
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
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 18] [60] 0 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 29] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6161 := (m.poolC false [9, 51] [48] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 45] [48] 0 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 51] [48] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [27, 51] [48] 0 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 46] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h56 h64 h78 h79 h90 h95 h96 h106 h109 h114 h120
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s32543 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3536,Z7254,(R u1 Z8 1)⟩,⟨(R Z911 u90 90),(R Z4644 u109 109),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u4 Z1828 4),(R Z5274 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2504 u128 128),Z5800,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u1 Z182 1),Z3739,Z7479,(R u1 Z182 1)⟩,⟨Z1110,(R (R Z4790 u78 78) u90 90),Z1110,Z1110⟩,⟨Z2005,(R Z5388 u90 90),Z2005,Z2005⟩,⟨(R u117 (R u114 Z2784 114) 117),Z6525,(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4024 u78 78),Z7766,(R u65 Z421 65)⟩,⟨Z1296,(R Z4887 u78 78),Z1296,Z1296⟩,⟨Z2219,Z5508,Z2219,Z2219⟩,⟨(R u121 (R u114 Z2977 114) 121),Z6835,(R u121 (R u114 Z2977 114) 121),(R u121 (R u114 Z2977 114) 121)⟩⟩,⟨⟨Z655,(R Z4330 u106 106),Z655,Z655⟩,⟨Z1510,(R Z5157 u109 109),Z1510,Z1510⟩,⟨Z2361,(R Z5685 u109 109),Z2361,Z2361⟩,⟨(R Z3258 u128 128),Z7076,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3575,Z7296,(R u65 Z29 65)⟩,⟨Z967,Z4698,Z967,Z967⟩,⟨(R u53 Z1874 53),Z5305,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2639,(R Z5836 u109 109),Z2639,Z2639⟩⟩,⟨⟨Z248,Z3809,Z7584,Z248⟩,⟨Z1129,(R Z4812 u78 78),Z1129,Z1129⟩,⟨(R u56 Z2033 56),(R Z5417 u90 90),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u53 Z2822 53),Z6732,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z503,Z4135,Z7840,Z503⟩,⟨Z1352,(R Z5074 u90 90),Z1352,Z1352⟩,⟨Z2240,Z5540,Z2240,Z2240⟩,⟨(R u121 Z3036 121),Z6879,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z671,Z4414,Z671,Z671⟩,⟨(R (R Z1578 u15 15) u32 32),Z5185,(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2402,(R Z5716 u106 106),Z2402,Z2402⟩,⟨Z3317,Z7118,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3633,Z7359,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1008 68),(R Z4751 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1946,(R Z5329 u90 90),Z1946,Z1946⟩,⟨Z2700,Z6017,Z2700,Z2700⟩⟩,⟨⟨(R u79 Z316 79),Z3862,Z7663,(R u79 Z316 79)⟩,⟨Z1167,(R Z4844 u78 78),Z1167,Z1167⟩,⟨(R Z2080 u120 120),Z5453,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u64 (R u56 Z2879 56) 64),Z6760,(R u64 (R u56 Z2879 56) 64),(R u64 (R u56 Z2879 56) 64)⟩⟩,⟨⟨(R u4 Z554 4),Z4184,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1398,Z5095,Z1398,Z1398⟩,⟨Z2274,(R Z5561 u109 109),Z2274,Z2274⟩,⟨Z3086,Z6988,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z753 79),Z4547,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u65 Z1698 65),Z5208,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2444,Z5746,Z2444,Z2444⟩,⟨Z3384,Z7154,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3708,Z7441,(R u68 Z161 68)⟩,⟨(R u117 Z1062 117),(R Z4770 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1971,(R Z5364 u90 90),Z1971,Z1971⟩,⟨(R u117 Z2739 117),Z6280,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3889,(R Z7702 u95 95),(R u68 Z361 68)⟩,⟨(R u96 Z1222 96),(R (R Z4865 u78 78) u106 106),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2160,Z5479,Z2160,Z2160⟩,⟨(R u121 Z2934 121),Z6783,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4276 u90 90) u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1471,Z5129,Z1471,Z1471⟩,⟨Z2319,Z5658,Z2319,Z2319⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7053,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z4592 u109 109),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1793,Z5247,Z1793,Z1793⟩,⟨(R u64 Z2473 64),(R Z5771 u106 106),(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3469,Z7200,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3546,Z7269,(R u1 Z14 1)⟩,⟨Z935,(R Z4648 u109 109),Z935,Z935⟩,⟨(R u4 Z1838 4),Z5278,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5810,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u65 Z206 65),Z3763,Z7506,(R u65 Z206 65)⟩,⟨Z1117,(R (R Z4796 u78 78) u90 90),Z1117,Z1117⟩,⟨Z2013,(R (R Z5394 u90 90) u109 109),Z2013,Z2013⟩,⟨(R u117 Z2788 117),(R Z6589 u95 95),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4040 u78 78),(R Z7782 u95 95),(R u65 Z428 65)⟩,⟨Z1305,(R Z4897 u78 78),Z1305,Z1305⟩,⟨Z2224,(R Z5524 u109 109),Z2224,Z2224⟩,⟨(R u57 Z3002 57),Z6844,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z659,Z4361,Z659,Z659⟩,⟨Z1520,Z5163,Z1520,Z1520⟩,⟨Z2365,Z5692,Z2365,Z2365⟩,⟨(R Z3263 u95 95),Z7080,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3586,Z7302,(R u65 Z33 65)⟩,⟨(R u4 Z976 4),Z4706,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1893,Z5312,Z1893,Z1893⟩,⟨(R Z2660 u113 113),Z5846,(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨(R Z275 u78 78),Z3830,(R Z7600 u95 95),(R Z275 u78 78)⟩,⟨Z1141,(R Z4817 u78 78),Z1141,Z1141⟩,⟨(R u56 Z2042 56),Z5422,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u117 Z2846 117),Z6736,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z523,(R Z4157 u109 109),Z523,Z523⟩,⟨Z1364,(R (R Z5080 u90 90) u109 109),Z1364,Z1364⟩,⟨Z2244,(R Z5544 u106 106),Z2244,Z2244⟩,⟨(R u121 Z3040 121),Z6894,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z678,(R Z4473 u106 106),Z678,Z678⟩,⟨(R u96 Z1649 96),Z5192,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2407,Z5723,Z2407,Z2407⟩,⟨Z3331,Z7125,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3649,Z7392,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1015 68),(R Z4756 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1952,(R Z5333 u90 90),Z1952,Z1952⟩,⟨(R Z2717 u120 120),Z6121,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨Z330,Z3875,Z7671,Z330⟩,⟨Z1178,(R (R Z4849 u78 78) u106 106),Z1178,Z1178⟩,⟨(R u57 Z2086 57),Z5461,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2918 57),Z6766,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4228,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1425 96),Z5101,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2285,Z5567,Z2285,Z2285⟩,⟨Z3093,Z7023,Z3093,Z3093⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z4554 u106 106),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1734,Z5220,Z1734,Z1734⟩,⟨(R Z2448 u109 109),(R (R Z5753 u106 106) u109 109),(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3390,Z7160,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3715,Z7450,(R u68 Z165 68)⟩,⟨(R u117 Z1069 117),(R Z4775 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1975,(R Z5370 u90 90),Z1975,Z1975⟩,⟨(R u117 Z2744 117),Z6329,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z3978 u78 78),Z7730,(R u68 Z371 68)⟩,⟨(R u57 Z1242 57),(R Z4869 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2194,(R Z5485 u109 109),Z2194,Z2194⟩,⟨(R u121 Z2940 121),Z6789,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z605,(R Z4285 u90 90),Z605,Z605⟩,⟨Z1481,Z5136,Z1481,Z1481⟩,⟨Z2349,(R (R Z5664 u106 106) u109 109),Z2349,Z2349⟩,⟨Z3158,Z7058,Z3158,Z3158⟩⟩,⟨⟨(R u65 Z840 65),Z4611,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1802,Z5255,Z1802,Z1802⟩,⟨Z2482,(R Z5781 u106 106),Z2482,Z2482⟩,⟨Z3473,Z7223,Z3473,Z3473⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3563,Z7280,(R u1 Z18 1)⟩,⟨Z950,Z4663,Z950,Z950⟩,⟨(R u68 Z1854 68),(R Z5285 u109 109),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u114 Z2602 114),(R Z5818 u109 109),(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨(R u65 Z213 65),Z3789,Z7527,(R u65 Z213 65)⟩,⟨Z1121,(R Z4802 u78 78),Z1121,Z1121⟩,⟨Z2022,(R Z5400 u90 90),Z2022,Z2022⟩,⟨(R u56 (R u53 Z2808 53) 56),Z6677,(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩⟩,⟨⟨Z452,(R Z4045 u78 78),(R Z7792 u95 95),Z452⟩,⟨Z1311,(R Z5057 u90 90),Z1311,Z1311⟩,⟨Z2230,Z5530,Z2230,Z2230⟩,⟨(R u57 Z3012 57),(R Z6854 u95 95),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z663,Z4366,Z663,Z663⟩,⟨(R u96 Z1541 96),(R Z5169 u109 109),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2388,Z5706,Z2388,Z2388⟩,⟨(R u64 (R u56 Z3269 56) 64),Z7095,(R u64 (R u56 Z3269 56) 64),(R u64 (R u56 Z3269 56) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3594,Z7328,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z984 4),Z4723,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1909 117),(R (R Z5317 u90 90) u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2665 u113 113),Z5866,(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨(R Z280 u78 78),Z3835,Z7619,(R Z280 u78 78)⟩,⟨Z1152,(R Z4823 u78 78),Z1152,Z1152⟩,⟨Z2060,Z5428,Z2060,Z2060⟩,⟨(R u64 (R u56 Z2864 56) 64),Z6741,(R u64 (R u56 Z2864 56) 64),(R u64 (R u56 Z2864 56) 64)⟩⟩,⟨⟨(R u79 Z531 79),Z4163,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1377,(R Z5086 u90 90),Z1377,Z1377⟩,⟨Z2253,(R Z5550 u106 106),Z2253,Z2253⟩,⟨(R u64 Z3059 64),Z6914,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u79 Z736 79),Z4505,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R Z5198 u90 90) u106 106),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2415,(R Z5729 u109 109),Z2415,Z2415⟩,⟨Z3341,Z7133,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3674,Z7411,(R u4 Z144 4)⟩,⟨(R u53 Z1030 53),(R (R Z4760 u78 78) u109 109),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1961,(R Z5339 u90 90),Z1961,Z1961⟩,⟨(R u53 Z2726 53),Z6132,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3879,Z7678,(R u4 Z340 4)⟩,⟨Z1182,(R Z4854 u78 78),Z1182,Z1182⟩,⟨(R u57 Z2099 57),(R (R Z5465 u106 106) u109 109),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2925 57),(R Z6770 u95 95),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4248,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1430,Z5106,Z1430,Z1430⟩,⟨(R Z2291 u106 106),Z5578,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z3100 u128 128),Z7038,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R Z780 u15 15),(R Z4569 u106 106),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u114 Z1744 114),(R Z5225 u106 106),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2461,(R Z5759 u106 106),Z2461,Z2461⟩,⟨Z3424,Z7168,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3721,(R Z7459 u95 95),(R u68 Z169 68)⟩,⟨Z1090,(R Z4781 u78 78),Z1090,Z1090⟩,⟨Z1982,(R (R (R Z5374 u90 90) u106 106) u109 109),Z1982,Z1982⟩,⟨(R u117 (R Z2752 u113 113) 117),Z6453,(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z3988 u78 78) u90 90),(R Z7738 u95 95),(R u68 Z378 68)⟩,⟨(R u121 Z1274 121),(R Z4875 u78 78),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2198,Z5491,Z2198,Z2198⟩,⟨Z2946,Z6814,Z2946,Z2946⟩⟩,⟨⟨Z609,(R Z4301 u90 90),Z609,Z609⟩,⟨Z1498,Z5147,Z1498,Z1498⟩,⟨Z2353,(R Z5671 u106 106),Z2353,Z2353⟩,⟨Z3204,Z7064,Z3204,Z3204⟩⟩,⟨⟨(R Z859 u113 113),Z4617,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1813,Z5261,Z1813,Z1813⟩,⟨Z2489,(R Z5788 u106 106),Z2489,Z2489⟩,⟨Z3501,Z7235,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3569,Z7288,(R u65 Z23 65)⟩,⟨Z958,Z4668,Z958,Z958⟩,⟨(R u68 Z1862 68),Z5295,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u114 (R Z2610 u113 113) 114),(R Z5829 u109 109),(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩⟩,⟨⟨Z225,Z3803,Z7571,Z225⟩,⟨Z1125,(R Z4806 u78 78),Z1125,Z1125⟩,⟨Z2027,(R Z5410 u90 90),Z2027,Z2027⟩,⟨(R u53 Z2818 53),Z6716,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4126 u90 90),Z7833,(R (R Z490 u90 90) u106 106)⟩,⟨Z1346,Z5068,Z1346,Z1346⟩,⟨Z2236,(R Z5534 u109 109),Z2236,Z2236⟩,⟨(R u121 Z3026 121),Z6871,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z667,(R Z4382 u106 106),Z667,Z667⟩,⟨Z1568,Z5175,Z1568,Z1568⟩,⟨(R (R Z2398 u78 78) u109 109),(R Z5710 u106 106),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨(R u64 Z3276 64),Z7112,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3609,Z7349,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z999 68),Z4728,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1931,(R Z5322 u90 90),Z1931,Z1931⟩,⟨(R u56 Z2673 56),Z5957,(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨(R Z303 u15 15),Z3841,(R Z7656 u95 95),(R Z303 u15 15)⟩,⟨Z1158,(R (R Z4839 u78 78) u106 106),Z1158,Z1158⟩,⟨Z2071,(R Z5444 u106 106),Z2071,Z2071⟩,⟨(R u56 Z2871 56),Z6745,(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨Z543,Z4179,Z543,Z543⟩,⟨Z1391,Z5091,Z1391,Z1391⟩,⟨Z2264,Z5556,Z2264,Z2264⟩,⟨(R u64 Z3069 64),Z6967,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4514 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u1 Z1663 1),(R Z5203 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u79 Z2434 79),Z5736,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3357,(R Z7140 u95 95),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3683,Z7428,(R u4 Z152 4)⟩,⟨(R u53 Z1043 53),(R Z4766 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1966,(R (R Z5355 u90 90) u109 109),Z1966,Z1966⟩,⟨(R u53 Z2732 53),Z6157,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3883,(R Z7688 u95 95),(R u4 Z347 4)⟩,⟨(R u96 Z1210 96),(R (R Z4859 u78 78) u106 106),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2154,(R Z5473 u109 109),Z2154,Z2154⟩,⟨(R u57 Z2929 57),Z6777,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4257 u90 90),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1447,Z5112,Z1447,Z1447⟩,⟨Z2300,Z5585,Z2300,Z2300⟩,⟨(R Z3104 u128 128),Z7048,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z4581 u106 106),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1770,Z5230,Z1770,Z1770⟩,⟨(R u64 Z2468 64),(R (R Z5765 u106 106) u109 109),(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3451,Z7191,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3733,Z7474,(R u68 Z173 68)⟩,⟨Z1101,(R (R Z4785 u78 78) u90 90),Z1101,Z1101⟩,⟨Z1995,(R (R Z5381 u90 90) u106 106),Z1995,Z1995⟩,⟨(R u56 (R u53 Z2757 53) 56),(R Z6497 u95 95),(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4009 u78 78) u106 106),Z7757,(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),(R (R Z4881 u78 78) u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2213,Z5501,Z2213,Z2213⟩,⟨(R u57 Z2953 57),Z6823,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u79 Z639 79),(R Z4309 u90 90),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1506,(R Z5152 u106 106),Z1506,Z1506⟩,⟨Z2357,Z5679,Z2357,Z2357⟩,⟨(R Z3208 u128 128),Z7070,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z885,(R Z4629 u109 109),Z885,Z885⟩,⟨Z1817,Z5267,Z1817,Z1817⟩,⟨Z2498,(R Z5794 u109 109),Z2498,Z2498⟩,⟨Z3530,Z7244,Z3530,Z3530⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3538,(R Z7259 u95 95),(R u1 Z10 1)⟩,⟨Z917,(R Z4645 u109 109),Z917,Z917⟩,⟨(R u4 Z1833 4),(R Z5275 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2505 u128 128),Z5801,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u1 Z186 1),Z3741,Z7480,(R u1 Z186 1)⟩,⟨Z1113,(R (R (R Z4791 u78 78) u90 90) u109 109),Z1113,Z1113⟩,⟨Z2010,(R Z5389 u90 90),Z2010,Z2010⟩,⟨(R u117 (R u114 Z2785 114) 117),(R Z6536 u95 95),(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4029 u78 78),(R Z7772 u95 95),(R u65 Z422 65)⟩,⟨Z1299,(R Z4888 u78 78),Z1299,Z1299⟩,⟨Z2220,Z5521,Z2220,Z2220⟩,⟨Z2999,Z6836,Z2999,Z2999⟩⟩,⟨⟨Z656,Z4344,Z656,Z656⟩,⟨Z1517,Z5158,Z1517,Z1517⟩,⟨Z2362,(R Z5686 u109 109),Z2362,Z2362⟩,⟨(R (R Z3259 u95 95) u128 128),Z7077,(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3579,Z7297,(R u65 Z30 65)⟩,⟨Z968,Z4701,Z968,Z968⟩,⟨(R u53 Z1879 53),Z5306,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2646,(R Z5837 u109 109),Z2646,Z2646⟩⟩,⟨⟨Z249,Z3823,(R Z7588 u95 95),Z249⟩,⟨Z1134,(R Z4814 u78 78),Z1134,Z1134⟩,⟨(R u56 Z2036 56),Z5419,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u117 Z2843 117),Z6733,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z514 u15 15),Z4143,Z7843,(R Z514 u15 15)⟩,⟨Z1353,(R Z5076 u90 90),Z1353,Z1353⟩,⟨Z2241,Z5541,Z2241,Z2241⟩,⟨(R u121 Z3037 121),Z6881,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z672,Z4416,Z672,Z672⟩,⟨(R u96 Z1643 96),Z5186,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2403,(R Z5717 u109 109),Z2403,Z2403⟩,⟨Z3321,(R Z7119 u95 95),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3641,(R Z7366 u95 95),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1010 68),(R (R Z4752 u78 78) u90 90),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1948,(R (R Z5330 u90 90) u106 106),Z1948,Z1948⟩,⟨Z2701,Z6101,Z2701,Z2701⟩⟩,⟨⟨Z317,Z3866,Z7665,Z317⟩,⟨Z1174,(R Z4846 u78 78),Z1174,Z1174⟩,⟨(R Z2081 u120 120),(R Z5454 u106 106),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u56 Z2882 56),Z6761,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u4 Z555 4),Z4186,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1415 u32 32),Z5097,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2275,(R Z5563 u109 109),Z2275,Z2275⟩,⟨Z3087,Z6997,Z3087,Z3087⟩⟩,⟨⟨(R (R u79 Z754 79) u95 95),Z4548,(R (R u79 Z754 79) u95 95),(R (R u79 Z754 79) u95 95)⟩,⟨(R u65 Z1700 65),(R Z5212 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u79 Z2445 79),Z5750,(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3385,Z7155,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3710,Z7442,(R u68 Z162 68)⟩,⟨(R u117 Z1064 117),(R Z4772 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1972,(R (R Z5365 u90 90) u109 109),Z1972,Z1972⟩,⟨(R u117 Z2740 117),Z6305,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3966,Z7719,(R u68 Z365 68)⟩,⟨(R Z1231 u120 120),(R (R Z4866 u78 78) u106 106),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2161,Z5480,Z2161,Z2161⟩,⟨(R u121 Z2935 121),(R Z6784 u95 95),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4281 u90 90) u109 109),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1472,(R Z5130 u109 109),Z1472,Z1472⟩,⟨Z2320,Z5661,Z2320,Z2320⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7055,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u96 Z803 96),Z4596,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1796,(R Z5248 u106 106),Z1796,Z1796⟩,⟨(R u64 Z2474 64),(R Z5772 u106 106),(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3470,Z7212,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3547,Z7273,(R u1 Z15 1)⟩,⟨Z938,Z4653,Z938,Z938⟩,⟨(R u68 Z1848 68),Z5282,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5814,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u65 Z207 65),Z3784,Z7508,(R u65 Z207 65)⟩,⟨Z1118,(R (R Z4797 u78 78) u90 90),Z1118,Z1118⟩,⟨Z2016,(R (R Z5395 u90 90) u109 109),Z2016,Z2016⟩,⟨(R u117 Z2789 117),Z6657,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4041 u78 78),(R Z7783 u95 95),(R u65 Z430 65)⟩,⟨Z1308,(R Z4901 u78 78),Z1308,Z1308⟩,⟨Z2225,Z5525,Z2225,Z2225⟩,⟨(R u57 Z3003 57),Z6845,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z660,Z4362,Z660,Z660⟩,⟨(R u96 Z1528 96),Z5164,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2366,Z5700,Z2366,Z2366⟩,⟨(R u64 Z3265 64),(R Z7086 u95 95),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3589,Z7303,(R u65 Z34 65)⟩,⟨(R u4 Z978 4),Z4708,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1900 117),(R Z5313 u90 90),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2661 u113 113),Z5850,(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨(R Z276 u78 78),Z3831,(R Z7601 u95 95),(R Z276 u78 78)⟩,⟨Z1143,(R (R Z4818 u78 78) u109 109),Z1143,Z1143⟩,⟨(R u56 Z2044 56),(R Z5423 u109 109),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u117 Z2847 117),Z6737,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u79 Z525 79),(R Z4158 u109 109),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1367,(R Z5081 u90 90),Z1367,Z1367⟩,⟨Z2245,(R Z5546 u106 106),Z2245,Z2245⟩,⟨(R u121 Z3041 121),Z6897,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u79 Z732 79),(R Z4476 u106 106),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u96 (R Z1653 u95 95) 96),(R Z5194 u90 90),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2409,Z5724,Z2409,Z2409⟩,⟨Z3335,Z7126,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3651,Z7393,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1016 68),(R Z4757 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1954,(R Z5335 u90 90),Z1954,Z1954⟩,⟨(R u53 Z2722 53),Z6125,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z334,Z3876,Z7674,Z334⟩,⟨(R Z1179 u95 95),(R Z4850 u78 78),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u57 Z2089 57),Z5462,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2920 57),Z6767,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4235,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1426 96),Z5103,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2287,Z5569,Z2287,Z2287⟩,⟨Z3094,Z7025,Z3094,Z3094⟩⟩,⟨⟨Z758,(R (R Z4557 u106 106) u109 109),Z758,Z758⟩,⟨(R Z1735 u50 50),Z5221,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2454,(R Z5754 u106 106),Z2454,Z2454⟩,⟨Z3413,Z7161,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3716,(R Z7455 u95 95),(R u68 Z166 68)⟩,⟨Z1076,(R (R Z4776 u78 78) u109 109),Z1076,Z1076⟩,⟨Z1976,(R Z5371 u90 90),Z1976,Z1976⟩,⟨(R u117 Z2745 117),Z6336,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z3982 u78 78),(R Z7734 u95 95),(R u68 Z372 68)⟩,⟨(R u57 Z1244 57),(R Z4871 u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2195,(R Z5486 u109 109),Z2195,Z2195⟩,⟨(R u121 Z2941 121),Z6790,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z606,(R Z4286 u90 90),Z606,Z606⟩,⟨(R Z1495 u95 95),Z5137,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2350,(R Z5665 u106 106),Z2350,Z2350⟩,⟨Z3183,(R Z7059 u95 95),Z3183,Z3183⟩⟩,⟨⟨(R u65 Z845 65),Z4613,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1803,Z5256,Z1803,Z1803⟩,⟨Z2484,(R Z5782 u106 106),Z2484,Z2484⟩,⟨Z3489,Z7224,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3564,Z7281,(R u65 Z20 65)⟩,⟨Z952,Z4664,Z952,Z952⟩,⟨(R u68 Z1857 68),(R Z5289 u109 109),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u114 (R Z2607 u113 113) 114),(R Z5820 u109 109),(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩⟩,⟨⟨(R u65 Z214 65),Z3791,(R Z7536 u95 95),(R u65 Z214 65)⟩,⟨Z1122,(R (R Z4803 u78 78) u106 106),Z1122,Z1122⟩,⟨Z2024,(R Z5401 u90 90),Z2024,Z2024⟩,⟨(R u56 (R u53 Z2809 53) 56),Z6679,(R u56 (R u53 Z2809 53) 56),(R u56 (R u53 Z2809 53) 56)⟩⟩,⟨⟨Z459,(R Z4046 u78 78),Z7806,Z459⟩,⟨Z1312,(R Z5063 u106 106),Z1312,Z1312⟩,⟨Z2232,Z5531,Z2232,Z2232⟩,⟨(R u57 Z3013 57),Z6856,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z664,Z4368,Z664,Z664⟩,⟨(R (R Z1551 u78 78) u90 90),(R Z5170 u109 109),(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨(R (R Z2395 u106 106) u109 109),Z5707,(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨(R u64 Z3270 64),Z7103,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3595,Z7337,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z986 4),Z4724,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1913 117),(R Z5318 u90 90),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2666,Z5867,Z2666,Z2666⟩⟩,⟨⟨Z281,Z3837,Z7639,Z281⟩,⟨Z1153,(R Z4824 u78 78),Z1153,Z1153⟩,⟨Z2061,Z5429,Z2061,Z2061⟩,⟨(R u64 (R u56 Z2868 56) 64),Z6742,(R u64 (R u56 Z2868 56) 64),(R u64 (R u56 Z2868 56) 64)⟩⟩,⟨⟨(R u79 Z532 79),Z4169,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R Z1388 u95 95),(R Z5087 u90 90),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2254,(R Z5551 u109 109),Z2254,Z2254⟩,⟨Z3062,Z6934,Z3062,Z3062⟩⟩,⟨⟨(R u79 Z738 79),Z4506,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),(R Z5199 u90 90),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2418,(R Z5730 u109 109),Z2418,Z2418⟩,⟨Z3351,Z7134,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3675,(R Z7414 u95 95),(R u4 Z145 4)⟩,⟨(R u53 Z1032 53),(R Z4761 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1963,(R Z5352 u90 90),Z1963,Z1963⟩,⟨(R u53 Z2728 53),(R Z6133 u95 95),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3880,Z7682,(R u4 Z341 4)⟩,⟨(R u56 Z1186 56),(R Z4856 u78 78),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨(R u121 Z2123 121),(R Z5466 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2926 57),Z6774,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4249,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1438 96),(R Z5107 u109 109),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2292 u106 106),Z5579,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3101 u128 128),Z7041,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R Z4570 u106 106),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R u114 Z1750 114),Z5226,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u64 Z2462 64),(R Z5760 u106 106),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3425,Z7170,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3722,Z7468,(R u68 Z170 68)⟩,⟨Z1097,(R Z4782 u78 78),Z1097,Z1097⟩,⟨Z1984,(R (R Z5375 u90 90) u106 106),Z1984,Z1984⟩,⟨Z2753,(R Z6457 u95 95),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z379 68),(R Z3992 u78 78),(R Z7739 u95 95),(R u68 Z379 68)⟩,⟨(R u121 Z1276 121),(R (R Z4876 u78 78) u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2207,Z5492,Z2207,Z2207⟩,⟨(R u57 Z2949 57),Z6819,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z618,(R Z4302 u90 90),Z618,Z618⟩,⟨(R Z1499 u95 95),(R Z5148 u106 106),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2354,(R Z5672 u109 109),Z2354,Z2354⟩,⟨(R Z3205 u128 128),Z7065,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z864,Z4618,Z864,Z864⟩,⟨Z1814,Z5263,Z1814,Z1814⟩,⟨Z2491,(R Z5789 u109 109),Z2491,Z2491⟩,⟨Z3503,Z7236,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3570,Z7290,(R u65 Z24 65)⟩,⟨Z961,Z4670,Z961,Z961⟩,⟨(R u68 Z1863 68),Z5296,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u114 (R Z2611 u113 113) 114),(R Z5830 u109 109),(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩⟩,⟨⟨Z228,Z3805,Z7574,Z228⟩,⟨Z1126,(R Z4808 u78 78),Z1126,Z1126⟩,⟨Z2028,(R Z5411 u90 90),Z2028,Z2028⟩,⟨(R u53 Z2819 53),Z6719,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R Z4128 u90 90),Z7834,(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1347,Z5070,Z1347,Z1347⟩,⟨Z2237,Z5535,Z2237,Z2237⟩,⟨(R u121 Z3027 121),Z6872,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z668,(R Z4389 u109 109),Z668,Z668⟩,⟨Z1571,Z5176,Z1571,Z1571⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),(R Z5712 u106 106),(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨(R u64 (R u56 Z3278 56) 64),Z7114,(R u64 (R u56 Z3278 56) 64),(R u64 (R u56 Z3278 56) 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3611,Z7351,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1002 68),Z4729,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1937,(R Z5325 u90 90),Z1937,Z1937⟩,⟨(R u114 Z2694 114),Z5981,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R Z306 u15 15),Z3854,(R Z7657 u95 95),(R Z306 u15 15)⟩,⟨Z1161,(R Z4840 u78 78),Z1161,Z1161⟩,⟨(R Z2077 u120 120),(R Z5446 u109 109),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u64 (R u56 Z2876 56) 64),Z6746,(R u64 (R u56 Z2876 56) 64),(R u64 (R u56 Z2876 56) 64)⟩⟩,⟨⟨Z546,Z4181,Z546,Z546⟩,⟨(R Z1392 u95 95),(R Z5092 u106 106),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2267,Z5557,Z2267,Z2267⟩,⟨(R u64 Z3070 64),Z6976,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u79 Z746 79),Z4541,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u65 Z1689 65),(R Z5205 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2435,Z5737,Z2435,Z2435⟩,⟨Z3359,(R Z7141 u95 95),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3684,Z7430,(R u4 Z157 4)⟩,⟨(R u117 Z1053 117),(R Z4767 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1967,(R Z5356 u90 90),Z1967,Z1967⟩,⟨(R u53 Z2735 53),Z6161,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3884,Z7693,(R u4 Z351 4)⟩,⟨(R u96 Z1213 96),(R (R (R Z4860 u78 78) u106 106) u109 109),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2157,Z5474,Z2157,Z2157⟩,⟨(R u121 Z2930 121),Z6780,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4265 u90 90),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1450,Z5113,Z1450,Z1450⟩,⟨Z2310,Z5586,Z2310,Z2310⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7049,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u79 Z791 79),(R Z4582 u106 106),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1776,Z5232,Z1776,Z1776⟩,⟨(R u64 Z2470 64),(R (R Z5766 u106 106) u109 109),(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3454,Z7197,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3735,Z7475,(R u68 Z174 68)⟩,⟨Z1102,(R (R Z4787 u78 78) u90 90),Z1102,Z1102⟩,⟨Z1998,(R (R Z5382 u90 90) u109 109),Z1998,Z1998⟩,⟨(R u53 Z2761 53),Z6509,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4017 u78 78) u109 109),Z7759,(R u1 Z398 1)⟩,⟨(R Z1282 u90 90),(R (R Z4882 u78 78) u109 109),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2215,Z5502,Z2215,Z2215⟩,⟨(R u57 Z2956 57),Z6825,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4310 u90 90),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1507,(R Z5154 u106 106),Z1507,Z1507⟩,⟨Z2358,(R Z5680 u109 109),Z2358,Z2358⟩,⟨Z3211,Z7071,Z3211,Z3211⟩⟩,⟨⟨(R Z887 u50 50),(R Z4637 u109 109),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u4 Z1822 4),(R Z5268 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2501 u128 128),(R Z5795 u109 109),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3531,Z7245,Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3540,(R Z7261 u95 95),(R u1 Z12 1)⟩,⟨Z922,(R Z4646 u109 109),Z922,Z922⟩,⟨(R u4 Z1834 4),(R Z5276 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2506 u128 128),Z5808,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u1 Z187 1),Z3756,Z7483,(R u1 Z187 1)⟩,⟨Z1114,(R (R Z4792 u78 78) u90 90),Z1114,Z1114⟩,⟨Z2011,(R (R Z5390 u90 90) u109 109),Z2011,Z2011⟩,⟨(R u117 (R u114 Z2786 114) 117),Z6553,(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4032 u78 78),(R Z7777 u95 95),(R u65 Z424 65)⟩,⟨Z1300,(R Z4895 u78 78),Z1300,Z1300⟩,⟨Z2221,(R Z5522 u106 106),Z2221,Z2221⟩,⟨(R u57 Z3000 57),Z6837,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z657,Z4351,Z657,Z657⟩,⟨Z1518,Z5160,Z1518,Z1518⟩,⟨Z2363,Z5690,Z2363,Z2363⟩,⟨(R (R Z3260 u95 95) u128 128),Z7078,(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3581,(R Z7298 u95 95),(R u65 Z31 65)⟩,⟨Z969,Z4702,Z969,Z969⟩,⟨(R u53 Z1885 53),Z5310,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2649,Z5844,Z2649,Z2649⟩⟩,⟨⟨Z250,Z3827,Z7593,Z250⟩,⟨Z1135,(R Z4815 u78 78),Z1135,Z1135⟩,⟨(R u56 Z2038 56),Z5420,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u117 Z2844 117),Z6734,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4149 u106 106),Z7846,(R Z515 u15 15)⟩,⟨Z1358,(R Z5077 u90 90),Z1358,Z1358⟩,⟨Z2242,(R Z5542 u106 106),Z2242,Z2242⟩,⟨(R u121 Z3038 121),Z6889,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z675,Z4418,Z675,Z675⟩,⟨(R u96 Z1644 96),Z5190,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2404,Z5718,Z2404,Z2404⟩,⟨Z3323,Z7123,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3644,Z7384,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1012 68),(R Z4753 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1949,(R Z5331 u90 90),Z1949,Z1949⟩,⟨(R u114 Z2706 114),Z6109,(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨(R u79 Z322 79),Z3868,Z7667,(R u79 Z322 79)⟩,⟨(R Z1176 u95 95),(R Z4847 u78 78),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R Z2082 u120 120),(R Z5456 u109 109),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z2916 57),Z6762,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4187,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1419 u32 32),Z5099,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2276,(R Z5564 u109 109),Z2276,Z2276⟩,⟨Z3088,(R Z7005 u95 95),Z3088,Z3088⟩⟩,⟨⟨(R (R u79 Z755 79) u95 95),Z4549,(R (R u79 Z755 79) u95 95),(R (R u79 Z755 79) u95 95)⟩,⟨(R Z1706 u113 113),Z5215,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R u79 Z2446 79),Z5751,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3386,Z7158,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3712,(R Z7444 u95 95),(R u68 Z163 68)⟩,⟨(R u117 Z1065 117),(R Z4773 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1973,(R Z5366 u90 90),Z1973,Z1973⟩,⟨(R u117 Z2741 117),Z6312,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3970,Z7724,(R u68 Z366 68)⟩,⟨Z1235,(R (R Z4867 u78 78) u106 106),Z1235,Z1235⟩,⟨Z2162,(R Z5481 u109 109),Z2162,Z2162⟩,⟨(R u121 Z2937 121),Z6787,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z595,(R (R Z4283 u90 90) u109 109),Z595,Z595⟩,⟨Z1473,Z5133,Z1473,Z1473⟩,⟨Z2321,Z5662,Z2321,Z2321⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7056,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u96 Z804 96),Z4609,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1797,(R Z5250 u109 109),Z1797,Z1797⟩,⟨Z2476,(R Z5773 u106 106),Z2476,Z2476⟩,⟨Z3471,Z7217,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3548,Z7275,(R u1 Z16 1)⟩,⟨Z947,Z4661,Z947,Z947⟩,⟨(R u68 Z1851 68),Z5283,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u114 Z2598 114),Z5815,(R u114 Z2598 114),(R u114 Z2598 114)⟩⟩,⟨⟨(R u65 Z208 65),Z3786,(R Z7513 u95 95),(R u65 Z208 65)⟩,⟨Z1119,(R (R Z4798 u78 78) u90 90),Z1119,Z1119⟩,⟨Z2020,(R (R Z5396 u90 90) u109 109),Z2020,Z2020⟩,⟨Z2806,Z6661,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z431 65),(R Z4042 u78 78),(R Z7787 u95 95),(R u65 Z431 65)⟩,⟨Z1309,(R Z4902 u78 78),Z1309,Z1309⟩,⟨Z2226,Z5527,Z2226,Z2226⟩,⟨(R u57 Z3010 57),(R Z6850 u95 95),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z661,Z4364,Z661,Z661⟩,⟨(R u96 Z1530 96),(R Z5165 u109 109),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2367,Z5701,Z2367,Z2367⟩,⟨(R u64 (R u56 Z3266 56) 64),Z7091,(R u64 (R u56 Z3266 56) 64),(R u64 (R u56 Z3266 56) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3591,Z7304,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z980 4),Z4721,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1903 117),(R Z5315 u90 90),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2662 u113 113),Z5851,(R Z2662 u113 113),(R Z2662 u113 113)⟩⟩,⟨⟨Z277,Z3832,(R Z7602 u95 95),Z277⟩,⟨Z1146,(R Z4819 u78 78),Z1146,Z1146⟩,⟨Z2057,Z5424,Z2057,Z2057⟩,⟨(R u117 Z2848 117),Z6738,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4160 u109 109),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1370,(R Z5083 u90 90),Z1370,Z1370⟩,⟨Z2246,(R Z5548 u106 106),Z2246,Z2246⟩,⟨Z3052,Z6898,Z3052,Z3052⟩⟩,⟨⟨(R u79 Z733 79),(R Z4481 u109 109),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R Z5196 u90 90),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2412,(R Z5725 u109 109),Z2412,Z2412⟩,⟨Z3337,(R Z7128 u95 95),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3665,Z7407,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1023,(R (R Z4758 u78 78) u106 106),Z1023,Z1023⟩,⟨Z1955,(R Z5337 u90 90),Z1955,Z1955⟩,⟨(R u53 Z2724 53),Z6129,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3877,Z7675,(R u4 Z335 4)⟩,⟨(R Z1180 u95 95),(R (R Z4851 u78 78) u109 109),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u57 Z2095 57),Z5463,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2921 57),Z6768,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4245,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1427 96),Z5104,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2289 u106 106),Z5570,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3098,Z7027,Z3098,Z3098⟩⟩,⟨⟨Z773,(R (R Z4558 u106 106) u109 109),Z773,Z773⟩,⟨(R Z1736 u50 50),Z5223,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u64 Z2457 64),(R Z5756 u106 106),(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3418,Z7163,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3718,(R Z7456 u95 95),(R u68 Z167 68)⟩,⟨Z1082,(R Z4777 u78 78),Z1082,Z1082⟩,⟨Z1977,(R Z5372 u90 90),Z1977,Z1977⟩,⟨(R u117 Z2749 117),Z6385,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z3984 u78 78),(R Z7735 u95 95),(R u68 Z373 68)⟩,⟨(R u57 Z1245 57),(R Z4873 u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2196,(R Z5487 u109 109),Z2196,Z2196⟩,⟨(R u121 Z2944 121),Z6791,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z607,(R Z4288 u90 90),Z607,Z607⟩,⟨(R Z1496 u95 95),Z5145,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2351,(R Z5669 u106 106),Z2351,Z2351⟩,⟨Z3201,Z7062,Z3201,Z3201⟩⟩,⟨⟨(R u65 Z849 65),Z4614,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1805,(R Z5258 u106 106),Z1805,Z1805⟩,⟨Z2485,(R Z5786 u106 106),Z2485,Z2485⟩,⟨Z3491,Z7232,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,Z7284,(R u65 Z21 65)⟩,⟨Z954,Z4665,Z954,Z954⟩,⟨(R u68 Z1859 68),(R Z5290 u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u114 (R Z2608 u113 113) 114),(R Z5821 u109 109),(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩⟩,⟨⟨(R u65 Z218 65),Z3792,(R Z7537 u95 95),(R u65 Z218 65)⟩,⟨Z1123,(R Z4804 u78 78),Z1123,Z1123⟩,⟨Z2025,(R Z5402 u90 90),Z2025,Z2025⟩,⟨(R u56 (R u53 Z2810 53) 56),Z6689,(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩⟩,⟨⟨Z461,(R Z4047 u78 78),Z7819,Z461⟩,⟨Z1313,Z5064,Z1313,Z1313⟩,⟨Z2233,(R Z5532 u106 106),Z2233,Z2233⟩,⟨(R u57 Z3014 57),Z6865,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z665,Z4373,Z665,Z665⟩,⟨Z1564,(R Z5171 u109 109),Z1564,Z1564⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R Z5708 u106 106),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨(R u64 (R u56 Z3272 56) 64),(R Z7109 u95 95),(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3596,Z7339,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z989 4),Z4725,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1924,(R (R Z5319 u90 90) u109 109),Z1924,Z1924⟩,⟨(R u56 Z2671 56),Z5868,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨Z291,Z3839,Z7644,Z291⟩,⟨Z1155,(R Z4825 u78 78),Z1155,Z1155⟩,⟨Z2065,Z5430,Z2065,Z2065⟩,⟨(R u56 Z2869 56),Z6743,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z535,Z4171,Z535,Z535⟩,⟨(R Z1389 u95 95),Z5088,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2255,Z5552,Z2255,Z2255⟩,⟨(R u64 Z3063 64),Z6940,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u79 Z740 79),Z4509,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z5200 u90 90) u109 109),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2432,(R Z5731 u109 109),Z2432,Z2432⟩,⟨Z3353,(R Z7138 u95 95),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3677,Z7419,(R u4 Z146 4)⟩,⟨(R u53 Z1033 53),(R Z4763 u78 78),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1964,(R (R Z5353 u90 90) u106 106),Z1964,Z1964⟩,⟨(R u53 Z2729 53),Z6153,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3881,Z7683,(R u4 Z345 4)⟩,⟨(R u56 Z1195 56),(R Z4857 u78 78),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u121 Z2125 121),(R Z5471 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2927 57),Z6775,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4250,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1439 96),Z5108,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2293,Z5580,Z2293,Z2293⟩,⟨Z3102,Z7042,Z3102,Z3102⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R Z4577 u106 106),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R Z1760 u106 106),(R Z5227 u109 109),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u64 Z2464 64),(R (R Z5761 u106 106) u109 109),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3427,Z7185,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3725,Z7469,(R u68 Z171 68)⟩,⟨Z1098,(R Z4783 u78 78),Z1098,Z1098⟩,⟨Z1986,(R (R Z5377 u90 90) u106 106),Z1986,Z1986⟩,⟨(R u56 (R u53 Z2755 53) 56),Z6469,(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩⟩,⟨⟨Z384,(R Z3993 u78 78),Z7750,Z384⟩,⟨(R u121 Z1277 121),(R (R Z4878 u78 78) u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2210,Z5493,Z2210,Z2210⟩,⟨(R u57 Z2950 57),(R Z6820 u95 95),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z619,(R Z4305 u90 90),Z619,Z619⟩,⟨Z1500,(R (R Z5149 u106 106) u109 109),Z1500,Z1500⟩,⟨Z2355,Z5675,Z2355,Z2355⟩,⟨(R Z3206 u128 128),Z7066,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z869,Z4620,Z869,Z869⟩,⟨Z1815,Z5265,Z1815,Z1815⟩,⟨Z2493,(R Z5791 u109 109),Z2493,Z2493⟩,⟨Z3527,Z7238,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3572,Z7294,(R u65 Z25 65)⟩,⟨Z964,Z4672,Z964,Z964⟩,⟨(R u68 Z1864 68),Z5297,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2634,(R Z5831 u109 109),Z2634,Z2634⟩⟩,⟨⟨Z236,Z3806,Z7578,Z236⟩,⟨Z1127,(R Z4810 u78 78),Z1127,Z1127⟩,⟨Z2029,(R Z5415 u90 90),Z2029,Z2029⟩,⟨(R u53 Z2820 53),Z6725,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z4131,Z7837,(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1348,Z5071,Z1348,Z1348⟩,⟨Z2238,Z5537,Z2238,Z2238⟩,⟨(R u121 Z3028 121),Z6874,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z669,Z4396,Z669,Z669⟩,⟨(R (R Z1574 u15 15) u32 32),Z5177,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z5714 u106 106),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R u64 (R u56 Z3281 56) 64),Z7115,(R u64 (R u56 Z3281 56) 64),(R u64 (R u56 Z3281 56) 64)⟩⟩⟩,⟨⟨⟨Z88,Z3613,(R Z7353 u95 95),Z88⟩,⟨(R u68 Z1004 68),Z4730,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1942,(R Z5326 u90 90),Z1942,Z1942⟩,⟨(R u114 Z2695 114),Z5992,(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨Z310,Z3859,(R Z7658 u95 95),Z310⟩,⟨Z1162,(R (R Z4841 u78 78) u109 109),Z1162,Z1162⟩,⟨Z2078,Z5451,Z2078,Z2078⟩,⟨(R u64 (R u56 Z2877 56) 64),Z6752,(R u64 (R u56 Z2877 56) 64),(R u64 (R u56 Z2877 56) 64)⟩⟩,⟨⟨(R u4 Z548 4),Z4182,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1393 u95 95),Z5093,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2268,Z5558,Z2268,Z2268⟩,⟨(R u64 Z3071 64),Z6978,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u79 Z749 79),Z4542,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u65 Z1692 65),(R Z5206 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u79 Z2436 79),Z5744,(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨Z3373,(R Z7142 u95 95),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3686,Z7432,(R u4 Z158 4)⟩,⟨(R u117 Z1056 117),(R (R Z4768 u78 78) u90 90),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1968,(R Z5362 u90 90),Z1968,Z1968⟩,⟨(R u53 Z2736 53),Z6217,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3885,(R Z7699 u95 95),(R u4 Z352 4)⟩,⟨(R u96 Z1216 96),(R (R Z4861 u78 78) u106 106),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2158,Z5476,Z2158,Z2158⟩,⟨(R u121 Z2931 121),Z6781,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4268 u90 90),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1469,Z5114,Z1469,Z1469⟩,⟨Z2316,(R Z5653 u106 106),Z2316,Z2316⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7050,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4585 u106 106),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1782,Z5233,Z1782,Z1782⟩,⟨(R u64 Z2471 64),(R (R Z5767 u106 106) u109 109),(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3456,Z7198,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3737,Z7476,(R u1 Z176 1)⟩,⟨Z1104,(R (R Z4788 u78 78) u90 90),Z1104,Z1104⟩,⟨Z2001,(R Z5383 u90 90),Z2001,Z2001⟩,⟨(R u53 Z2762 53),Z6517,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4020 u78 78) u109 109),Z7763,(R u65 Z415 65)⟩,⟨Z1290,(R Z4884 u78 78),Z1290,Z1290⟩,⟨Z2216,Z5506,Z2216,Z2216⟩,⟨(R u121 Z2973 121),Z6827,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z653,(R Z4312 u90 90),Z653,Z653⟩,⟨Z1508,(R Z5155 u106 106),Z1508,Z1508⟩,⟨Z2359,(R Z5682 u109 109),Z2359,Z2359⟩,⟨(R u64 Z3221 64),Z7072,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R Z888 u50 50),(R Z4641 u109 109),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u4 Z1825 4),(R (R Z5269 u106 106) u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2502,Z5797,Z2502,Z2502⟩,⟨Z3533,(R Z7248 u95 95),Z3533,Z3533⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3543,(R Z7262 u95 95),(R u1 Z13 1)⟩,⟨Z928,(R Z4647 u109 109),Z928,Z928⟩,⟨(R u4 Z1836 4),(R Z5277 u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5809,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z202 65),Z3760,Z7484,(R u65 Z202 65)⟩,⟨Z1116,(R (R Z4794 u78 78) u90 90),Z1116,Z1116⟩,⟨Z2012,(R (R Z5392 u90 90) u109 109),Z2012,Z2012⟩,⟨(R u117 Z2787 117),(R Z6585 u95 95),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4037 u78 78),(R Z7778 u95 95),(R u65 Z427 65)⟩,⟨Z1302,(R Z4896 u78 78),Z1302,Z1302⟩,⟨Z2222,Z5523,Z2222,Z2222⟩,⟨(R u57 Z3001 57),(R Z6839 u95 95),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z658,Z4358,Z658,Z658⟩,⟨Z1519,Z5162,Z1519,Z1519⟩,⟨Z2364,Z5691,Z2364,Z2364⟩,⟨(R (R Z3261 u95 95) u128 128),Z7079,(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3585,Z7301,(R u65 Z32 65)⟩,⟨Z970,Z4705,Z970,Z970⟩,⟨(R u53 Z1888 53),Z5311,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2658,Z5845,Z2658,Z2658⟩⟩,⟨⟨Z251,Z3829,(R Z7599 u95 95),Z251⟩,⟨Z1137,(R (R Z4816 u78 78) u106 106),Z1137,Z1137⟩,⟨(R u56 Z2040 56),(R Z5421 u106 106),(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u117 Z2845 117),Z6735,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4152 u106 106),Z7849,(R Z518 u15 15)⟩,⟨Z1363,(R Z5079 u90 90),Z1363,Z1363⟩,⟨Z2243,(R (R Z5543 u106 106) u109 109),Z2243,Z2243⟩,⟨(R u121 Z3039 121),Z6891,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z677,Z4420,Z677,Z677⟩,⟨(R u96 Z1646 96),Z5191,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2406,Z5722,Z2406,Z2406⟩,⟨Z3327,Z7124,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3647,Z7386,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1013 68),(R Z4754 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1950,(R (R Z5332 u90 90) u109 109),Z1950,Z1950⟩,⟨(R u114 Z2707 114),Z6119,(R u114 Z2707 114),(R u114 Z2707 114)⟩⟩,⟨⟨(R u79 Z327 79),Z3873,Z7669,(R u79 Z327 79)⟩,⟨(R Z1177 u95 95),(R Z4848 u78 78),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2083,Z5457,Z2083,Z2083⟩,⟨(R u57 Z2917 57),Z6764,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4189 u90 90),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1420 u32 32),Z5100,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2278,(R Z5565 u109 109),Z2278,Z2278⟩,⟨Z3092,Z7018,Z3092,Z3092⟩⟩,⟨⟨(R (R u79 Z756 79) u95 95),Z4550,(R (R u79 Z756 79) u95 95),(R (R u79 Z756 79) u95 95)⟩,⟨Z1712,Z5219,Z1712,Z1712⟩,⟨(R u79 Z2447 79),Z5752,(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3388,Z7159,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3713,Z7449,(R u68 Z164 68)⟩,⟨(R u117 Z1067 117),(R (R Z4774 u78 78) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1974,(R Z5368 u90 90),Z1974,Z1974⟩,⟨(R u117 Z2743 117),Z6325,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z3977 u78 78),Z7728,(R u68 Z367 68)⟩,⟨(R u57 Z1239 57),(R (R Z4868 u78 78) u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2189,(R Z5483 u109 109),Z2189,Z2189⟩,⟨(R u121 Z2938 121),Z6788,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z599,(R (R Z4284 u90 90) u109 109),Z599,Z599⟩,⟨Z1479,Z5135,Z1479,Z1479⟩,⟨Z2348,(R Z5663 u106 106),Z2348,Z2348⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7057,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4610,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1799,Z5251,Z1799,Z1799⟩,⟨Z2481,(R Z5780 u106 106),Z2481,Z2481⟩,⟨Z3472,Z7221,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3550,Z7279,(R u1 Z17 1)⟩,⟨Z948,Z4662,Z948,Z948⟩,⟨(R u68 Z1853 68),Z5284,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u114 Z2599 114),Z5816,(R u114 Z2599 114),(R u114 Z2599 114)⟩⟩,⟨⟨(R u65 Z212 65),Z3787,(R Z7522 u95 95),(R u65 Z212 65)⟩,⟨Z1120,(R Z4799 u78 78),Z1120,Z1120⟩,⟨Z2021,(R Z5398 u90 90),Z2021,Z2021⟩,⟨(R u56 (R u53 Z2807 53) 56),Z6676,(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩⟩,⟨⟨Z436,(R Z4044 u78 78),(R Z7791 u95 95),Z436⟩,⟨Z1310,(R Z4903 u78 78),Z1310,Z1310⟩,⟨Z2228,Z5529,Z2228,Z2228⟩,⟨(R u57 Z3011 57),(R Z6852 u95 95),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z662,Z4365,Z662,Z662⟩,⟨Z1535,(R Z5167 u109 109),Z1535,Z1535⟩,⟨Z2368,Z5705,Z2368,Z2368⟩,⟨(R u64 Z3267 64),Z7092,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3593,Z7305,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z982 4),Z4722,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1907 117),(R Z5316 u90 90),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2663 u113 113),Z5852,(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨(R Z279 u78 78),Z3833,Z7613,(R Z279 u78 78)⟩,⟨Z1151,(R Z4821 u78 78),Z1151,Z1151⟩,⟨Z2058,Z5426,Z2058,Z2058⟩,⟨(R Z2857 u120 120),(R Z6739 u95 95),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z529,Z4161,Z529,Z529⟩,⟨Z1375,(R Z5085 u90 90),Z1375,Z1375⟩,⟨Z2248,(R Z5549 u106 106),Z2248,Z2248⟩,⟨(R u64 Z3058 64),Z6913,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨(R u79 Z735 79),Z4501,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R Z5197 u90 90),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2413,(R Z5727 u109 109),Z2413,Z2413⟩,⟨Z3339,Z7132,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3671,Z7408,(R u4 Z143 4)⟩,⟨(R u53 Z1027 53),(R Z4759 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1959,(R Z5338 u90 90),Z1959,Z1959⟩,⟨(R u53 Z2725 53),Z6131,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3878,Z7676,(R u4 Z339 4)⟩,⟨(R Z1181 u95 95),(R Z4852 u78 78),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u57 Z2097 57),(R Z5464 u106 106),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2922 57),Z6769,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4246,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1429,(R Z5105 u106 106),Z1429,Z1429⟩,⟨(R Z2290 u106 106),Z5571,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3099 u128 128),Z7032,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4562 u106 106),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1739,Z5224,Z1739,Z1739⟩,⟨(R u64 Z2460 64),(R Z5758 u106 106),(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3422,Z7167,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3719,(R Z7457 u95 95),(R u68 Z168 68)⟩,⟨Z1088,(R Z4779 u78 78),Z1088,Z1088⟩,⟨Z1981,(R (R Z5373 u90 90) u106 106),Z1981,Z1981⟩,⟨(R u117 Z2751 117),Z6403,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z3985 u78 78) u90 90),(R Z7737 u95 95),(R u68 Z377 68)⟩,⟨(R u57 Z1248 57),(R Z4874 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2197,Z5489,Z2197,Z2197⟩,⟨(R u121 (R Z2945 u113 113) 121),Z6803,(R u121 (R Z2945 u113 113) 121),(R u121 (R Z2945 u113 113) 121)⟩⟩,⟨⟨Z608,(R Z4293 u90 90),Z608,Z608⟩,⟨(R Z1497 u95 95),Z5146,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2352,(R Z5670 u106 106),Z2352,Z2352⟩,⟨Z3203,Z7063,Z3203,Z3203⟩⟩,⟨⟨(R u65 Z851 65),Z4616,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1808,(R Z5260 u109 109),Z1808,Z1808⟩,⟨Z2487,(R Z5787 u106 106),Z2487,Z2487⟩,⟨Z3495,Z7234,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3568,Z7287,(R u65 Z22 65)⟩,⟨Z956,Z4667,Z956,Z956⟩,⟨(R u68 Z1860 68),(R Z5291 u109 109),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u114 (R Z2609 u113 113) 114),(R Z5822 u109 109),(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩⟩,⟨⟨(R u65 Z219 65),Z3801,Z7553,(R u65 Z219 65)⟩,⟨Z1124,(R (R Z4805 u78 78) u109 109),Z1124,Z1124⟩,⟨Z2026,(R Z5409 u90 90),Z2026,Z2026⟩,⟨(R u53 Z2817 53),Z6691,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4048 u78 78),Z7823,(R (R Z487 u78 78) u90 90)⟩,⟨Z1341,(R Z5065 u109 109),Z1341,Z1341⟩,⟨Z2235,Z5533,Z2235,Z2235⟩,⟨(R u57 Z3015 57),Z6870,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z666,(R Z4381 u106 106),Z666,Z666⟩,⟨Z1566,Z5173,Z1566,Z1566⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R Z5709 u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨(R u64 (R u56 Z3275 56) 64),Z7111,(R u64 (R u56 Z3275 56) 64),(R u64 (R u56 Z3275 56) 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3606,Z7341,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z990 4),Z4726,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1925,(R Z5320 u90 90),Z1925,Z1925⟩,⟨(R u56 Z2672 56),Z5872,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R Z302 u15 15),Z3840,Z7648,(R Z302 u15 15)⟩,⟨Z1156,(R Z4838 u78 78),Z1156,Z1156⟩,⟨Z2067,Z5443,Z2067,Z2067⟩,⟨(R u64 (R u56 Z2870 56) 64),Z6744,(R u64 (R u56 Z2870 56) 64),(R u64 (R u56 Z2870 56) 64)⟩⟩,⟨⟨(R u79 Z538 79),Z4177,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R Z1390 u95 95),Z5090,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2258,Z5554,Z2258,Z2258⟩,⟨(R u64 Z3064 64),Z6942,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R u79 Z742 79),Z4510,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1659,(R Z5201 u90 90),Z1659,Z1659⟩,⟨Z2433,Z5735,Z2433,Z2433⟩,⟨Z3355,(R Z7139 u95 95),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3682,(R Z7425 u95 95),(R u4 Z147 4)⟩,⟨(R u53 Z1038 53),(R Z4765 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1965,(R Z5354 u90 90),Z1965,Z1965⟩,⟨(R u53 Z2731 53),Z6156,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3882,Z7685,(R u4 Z346 4)⟩,⟨(R Z1203 u32 32),(R Z4858 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R Z2131 u106 106) u109 109),(R Z5472 u106 106),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u57 Z2928 57),Z6776,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4252,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1444 u90 90),Z5110,(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R Z2294 u106 106),Z5584,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R Z3103 u128 128),Z7043,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4578 u106 106),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1765,Z5228,Z1765,Z1765⟩,⟨(R u64 Z2466 64),(R (R Z5763 u106 106) u109 109),(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3428,Z7190,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3727,Z7470,(R u68 Z172 68)⟩,⟨Z1100,(R (R Z4784 u78 78) u90 90),Z1100,Z1100⟩,⟨Z1990,(R (R Z5380 u90 90) u106 106),Z1990,Z1990⟩,⟨(R u56 (R u53 Z2756 53) 56),Z6485,(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩⟩,⟨⟨(R u1 Z389 1),(R Z3996 u78 78),Z7755,(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),(R (R Z4880 u78 78) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2212,Z5500,Z2212,Z2212⟩,⟨(R u57 Z2952 57),Z6821,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4306 u90 90),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1505,(R Z5150 u106 106),Z1505,Z1505⟩,⟨Z2356,Z5677,Z2356,Z2356⟩,⟨(R Z3207 u128 128),Z7069,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z875,(R Z4624 u109 109),Z875,Z875⟩,⟨Z1816,Z5266,Z1816,Z1816⟩,⟨Z2495,(R Z5793 u109 109),Z2495,Z2495⟩,⟨Z3528,Z7242,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3574,Z7295,(R u65 Z28 65)⟩,⟨Z966,Z4697,Z966,Z966⟩,⟨Z1871,Z5304,Z1871,Z1871⟩,⟨Z2635,(R Z5835 u109 109),Z2635,Z2635⟩⟩,⟨⟨Z242,Z3808,Z7582,Z242⟩,⟨Z1128,(R Z4811 u78 78),Z1128,Z1128⟩,⟨Z2030,(R Z5416 u90 90),Z2030,Z2030⟩,⟨(R u53 Z2821 53),Z6727,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z493,Z4133,Z7838,Z493⟩,⟨Z1349,(R Z5073 u90 90),Z1349,Z1349⟩,⟨Z2239,Z5539,Z2239,Z2239⟩,⟨(R u121 Z3029 121),Z6878,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨Z670,Z4413,Z670,Z670⟩,⟨(R (R Z1576 u15 15) u32 32),Z5184,(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨Z2401,(R Z5715 u106 106),Z2401,Z2401⟩,⟨(R u64 (R Z3287 u32 32) 64),Z7116,(R u64 (R Z3287 u32 32) 64),(R u64 (R Z3287 u32 32) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3620,Z7358,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1006 68),Z4732,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1945,(R Z5328 u90 90),Z1945,Z1945⟩,⟨(R u114 Z2696 114),Z6009,(R u114 Z2696 114),(R u114 Z2696 114)⟩⟩,⟨⟨(R u79 Z315 79),Z3861,Z7661,(R u79 Z315 79)⟩,⟨Z1165,(R Z4842 u78 78),Z1165,Z1165⟩,⟨(R Z2079 u120 120),Z5452,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u56 Z2878 56),(R Z6755 u95 95),(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨(R u4 Z551 4),Z4183,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1394,(R Z5094 u109 109),Z1394,Z1394⟩,⟨Z2273,(R Z5559 u109 109),Z2273,Z2273⟩,⟨Z3076,Z6980,Z3076,Z3076⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),Z4545,(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨(R u65 Z1694 65),(R Z5207 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u79 Z2437 79),Z5745,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3382,(R Z7143 u95 95),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3707,Z7440,(R u68 Z160 68)⟩,⟨(R u117 Z1058 117),(R Z4769 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1970,(R (R Z5363 u90 90) u106 106),Z1970,Z1970⟩,⟨(R u117 Z2737 117),Z6224,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3886,(R Z7701 u95 95),(R u4 Z353 4)⟩,⟨(R u96 Z1219 96),(R (R Z4863 u78 78) u106 106),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2159,Z5478,Z2159,Z2159⟩,⟨(R u121 Z2933 121),Z6782,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4273 u90 90) u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1470,(R Z5128 u106 106),Z1470,Z1470⟩,⟨Z2318,(R Z5655 u109 109),Z2318,Z2318⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7051,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u79 Z793 79),(R Z4586 u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1787,Z5234,Z1787,Z1787⟩,⟨Z2472,(R Z5769 u106 106),Z2472,Z2472⟩,⟨Z3458,Z7199,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3738,Z7477,(R u1 Z180 1)⟩,⟨Z1105,(R (R (R Z4789 u78 78) u90 90) u106 106),Z1105,Z1105⟩,⟨Z2003,(R Z5387 u90 90),Z2003,Z2003⟩,⟨(R u53 Z2763 53),Z6519,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4021 u78 78),Z7764,(R u65 Z418 65)⟩,⟨Z1294,(R Z4886 u78 78),Z1294,Z1294⟩,⟨Z2217,Z5507,Z2217,Z2217⟩,⟨(R u121 (R u114 Z2974 114) 121),(R Z6830 u95 95),(R u121 (R u114 Z2974 114) 121),(R u121 (R u114 Z2974 114) 121)⟩⟩,⟨⟨Z654,Z4313,Z654,Z654⟩,⟨Z1509,(R Z5156 u106 106),Z1509,Z1509⟩,⟨Z2360,(R Z5684 u109 109),Z2360,Z2360⟩,⟨Z3237,(R Z7073 u95 95),Z3237,Z3237⟩⟩,⟨⟨(R u114 Z903 114),(R Z4642 u109 109),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u4 Z1827 4),(R Z5270 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2503 u128 128),Z5799,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3534,Z7253,Z3534,Z3534⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32543 ok32543)
