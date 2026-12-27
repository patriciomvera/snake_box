import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s37279 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7986798647) (lf 8191093040436098662420) (lf 90117)) (node (lf 55528894308389) (lf 1035922479140667399) (lf 55528894308389) (lf 55528894308389)) (node (lf 9224227824150620029082) (lf 139650057355316) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12691900403601361141784) (lf 1130525562327777302) (lf 12691900403601361141784) (lf 12691900403601361141784))) (node (node (lf 1253509) (lf 3547567) (lf 8560289131788860375062) (lf 1253509)) (node (lf 3020251171) (lf 13691297868) (lf 3020251171) (lf 3020251171)) (node (lf 55531042021443) (lf 1144037464345657420) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101321425) (lf 1022413883576811558) (lf 15101321425) (lf 15101321425))) (node (node (lf 1543675923) (lf 3473717) (lf 7010591500505180471332) (lf 1543675923)) (node (lf 8781442908838841073806) (lf 1117018059967332359) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14698504331) (lf 9150611998930776129622) (lf 14698504331) (lf 14698504331)) (node (lf 108807751488355205487591464) (lf 1022435875822960708) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1794203) (lf 3490139) (lf 7674701321951836094524) (lf 1794203)) (node (lf 9002839869819446395028) (lf 1008918478394589230) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1080987069898653840) (lf 972854491970469900) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 8523735143) (lf 8117360102938608271372) (lf 8523735143) (lf 8523735143)))) (node (node (node (lf 1138823) (lf 1693419988264484952) (lf 7674701299961603538964) (lf 1138823)) (node (lf 8412526037914533249156) (lf 123156980359214) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12685058221) (lf 119858981978166) (lf 12685058221) (lf 12685058221)) (node (lf 52233044189211) (lf 990876587061379098) (lf 52233044189211) (lf 52233044189211))) (node (node (lf 10403029131) (lf 3244303) (lf 936839987327189024) (lf 10403029131)) (node (lf 26941055131685) (lf 119855693643860) (lf 26941055131685) (lf 26941055131685)) (node (lf 47834058006599) (lf 1026938369496236110) (lf 47834058006599) (lf 47834058006599)) (node (lf 59930430971941) (lf 1022425978875985968) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 46732801122323) (lf 3309885) (lf 8191291207615796346916) (lf 46732801122323)) (node (lf 11879702673) (lf 16643981317) (lf 11879702673) (lf 11879702673)) (node (lf 121510062301381) (lf 126458467762266) (lf 121510062301381) (lf 121510062301381)) (node (lf 9150666052579048063144) (lf 1022435876628267088) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 14832607387) (lf 3424615) (lf 8117504245614475083838) (lf 14832607387)) (node (lf 105015777091751) (lf 8486529190285791756334) (lf 105015777091751) (lf 105015777091751)) (node (lf 48933972369477) (lf 1022425976594284558) (lf 48933972369477) (lf 48933972369477)) (node (lf 13577312605488510992432) (lf 8560280119092047478796) (lf 13577312605488510992432) (lf 13577312605488510992432)))) (node (node (node (lf 1155205) (lf 1007675) (lf 6789140491931134230550) (lf 1155205)) (node (lf 127005338427555) (lf 1144013269854748679) (lf 127005338427555) (lf 127005338427555)) (node (lf 105015911309487) (lf 1008918479199895610) (lf 105015911309487) (lf 105015911309487)) (node (lf 9224362949183415074970) (lf 124807320944672) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 11611021453) (lf 3195163) (lf 972880879511109664) (lf 11611021453)) (node (lf 130304007577741) (lf 139647037456468) (lf 130304007577741) (lf 130304007577741)) (node (lf 1646665) (lf 16643981390) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 990893079735795768) (lf 1892455) (lf 1892455))) (node (node (lf 14429659287) (lf 3440973) (lf 8191183127821809025072) (lf 14429659287)) (node (lf 12148170915) (lf 6863008545114027376684) (lf 12148170915) (lf 12148170915)) (node (lf 44535523106831) (lf 9150621013826612281444) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056429) (lf 1130531064583618652) (lf 2056429) (lf 2056429))) (node (node (lf 14966841499) (lf 3359091) (lf 8117504250012521594950) (lf 14966841499)) (node (lf 11511025036863824265240) (lf 112162266251316) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 65427317923927) (lf 855765299705135124) (lf 65427317923927) (lf 65427317923927)) (node (lf 974899) (lf 7674638246268285353998) (lf 974899) (lf 974899)))) (node (node (node (lf 335879) (lf 2089201) (lf 8560117995003019984918) (lf 335879)) (node (lf 3825606697) (lf 963872583899070522) (lf 3825606697) (lf 3825606697)) (node (lf 1548473) (lf 9371972912422530613306) (lf 1548473) (lf 1548473)) (node (lf 1576329145188302926) (lf 127558583386144) (lf 1576329145188302926) (lf 1576329145188302926))) (node (node (lf 3288473615) (lf 3227943) (lf 999907975236206624) (lf 3288473615)) (node (lf 91277957880799342247591950) (lf 1144034161046044762) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14564270277) (lf 1080990361923141716) (lf 14564270277) (lf 14564270277)) (node (lf 1908841) (lf 1022424880303865918) (lf 1908841) (lf 1908841))) (node (node (lf 12416393367) (lf 3473749) (lf 8117540266714912718896) (lf 12416393367)) (node (lf 11363464596172608782372) (lf 9150620983040286703660) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 62127843418129) (lf 1022398488668962828) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584194605) (lf 7305604284502109274124) (lf 7584194605) (lf 7584194605))) (node (node (lf 158331889188880) (lf 3383707) (lf 158331889188880) (lf 158331889188880)) (node (lf 16711622837) (lf 15033860148) (lf 16711622837) (lf 16711622837)) (node (lf 135804250415255) (lf 1022413882503069718) (lf 135804250415255) (lf 135804250415255)) (node (lf 1859795) (lf 8191029990041315360788) (lf 1859795) (lf 1859795))))) (node (node (node (node (lf 548871) (lf 16712130775) (lf 7305703368091958116372) (lf 548871)) (node (lf 88255274414891845003001860) (lf 11543814188) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1548349) (lf 102266795671606) (lf 1548349) (lf 1548349)) (node (lf 136903762043081) (lf 1022407285701640218) (lf 136903762043081) (lf 136903762043081))) (node (node (lf 1384593) (lf 3227913) (lf 1044919782924877850) (lf 1384593)) (node (lf 3959775243) (lf 8926167118) (lf 3959775243) (lf 3959775243)) (node (lf 97926090784102505085681668) (lf 125358016593996) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101272273) (lf 1022424878693253158) (lf 15101272273) (lf 15101272273))) (node (node (lf 1812127763) (lf 3227961) (lf 8117396144929766834212) (lf 1812127763)) (node (lf 1450033) (lf 1144039658604183652) (lf 1450033) (lf 1450033)) (node (lf 51132727140421) (lf 126458199326806) (lf 51132727140421) (lf 51132727140421)) (node (lf 128108608659657) (lf 999906876060319812) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 14698111115) (lf 3162463) (lf 8191246184813662093372) (lf 14698111115)) (node (lf 31339772796951) (lf 1144009971320078382) (lf 31339772796951) (lf 31339772796951)) (node (lf 5839167571) (lf 1022439170599796748) (lf 5839167571) (lf 5839167571)) (node (lf 8523735087) (lf 8191201122429109239820) (lf 8523735087) (lf 8523735087)))) (node (node (node (lf 1204363) (lf 16712130777) (lf 8560226080294565445652) (lf 1204363)) (node (lf 30239724216359) (lf 11678048302) (lf 30239724216359) (lf 30239724216359)) (node (lf 69823216705583) (lf 8486529194683838267446) (lf 69823216705583) (lf 69823216705583)) (node (lf 50033349713947) (lf 90166597550112) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 11476787339) (lf 3195157) (lf 882802288551657504) (lf 11476787339)) (node (lf 59926672416805) (lf 125351037140997) (lf 59926672416805) (lf 59926672416805)) (node (lf 98531217785703672605851654) (lf 1035947767908483150) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13134568224772871192612) (lf 1022438073504071728) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 83418980840614172431630340) (lf 3359043) (lf 8191345250811324891172) (lf 83418980840614172431630340)) (node (lf 16174686381) (lf 1144050653720461432) (lf 16174686381) (lf 16174686381)) (node (lf 130306155323533) (lf 139652607492186) (lf 130306155323533) (lf 130306155323533)) (node (lf 9150666052578913616040) (lf 999913473130086480) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 14832607373) (lf 3309929) (lf 8191327250706466537534) (lf 14832607373)) (node (lf 7010591510958326464662) (lf 9371981913024715604014) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51133264076869) (lf 1022439170734014478) (lf 51133264076869) (lf 51133264076869)) (node (lf 16175194289) (lf 7674521152677973508110) (lf 16175194289) (lf 16175194289)))) (node (node (node (lf 1105927) (lf 2089087) (lf 7305658333195195957270) (lf 1105927)) (node (lf 8486285992611741450374) (lf 963870384875814966) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 140200551866543) (lf 12482887738) (lf 140200551866543) (lf 140200551866543)) (node (lf 191321265094740) (lf 108858295500832) (lf 191321265094740) (lf 191321265094740))) (node (node (lf 1171471) (lf 3211553) (lf 882809985133166624) (lf 1171471)) (node (lf 6936768500368374268044) (lf 14362402902) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7047028807) (lf 1035945568885194836) (lf 7047028807) (lf 7047028807)) (node (lf 108203214782563847118798886) (lf 855787289937690684) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7896026202252887867526) (lf 3440975) (lf 7305766433879904206896) (lf 7896026202252887867526)) (node (lf 12282388627) (lf 102266124582956) (lf 12282388627) (lf 12282388627)) (node (lf 52232104501263) (lf 136354743648356) (lf 52232104501263) (lf 52232104501263)) (node (lf 2056431) (lf 6493893502061884063756) (lf 2056431) (lf 2056431))) (node (node (lf 14966841487) (lf 3539315) (lf 8117540284307098763344) (lf 14966841487)) (node (lf 11511308765289616048152) (lf 123157382594612) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 52232641372183) (lf 1022431474555158548) (lf 52232641372183) (lf 52232641372183)) (node (lf 679987) (lf 7674674275065304383502) (lf 679987) (lf 679987)))) (node (node (node (lf 335889) (lf 2040033) (lf 7305793441184017317910) (lf 335889)) (node (lf 11879653543) (lf 12482723845) (lf 11879653543) (lf 11879653543)) (node (lf 1597507) (lf 136351925076026) (lf 1597507) (lf 1597507)) (node (lf 15101321431) (lf 1022413883442593828) (lf 15101321431) (lf 15101321431))) (node (node (lf 5435957261) (lf 3440941) (lf 1044949469739221024) (lf 5435957261)) (node (lf 97318524510375) (lf 126458870685798) (lf 97318524510375) (lf 97318524510375)) (node (lf 15638143177) (lf 16107044948) (lf 15638143177) (lf 15638143177)) (node (lf 66528037642343) (lf 1022431477373730878) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14564139161) (lf 3424599) (lf 7231970454783723536440) (lf 14564139161)) (node (lf 101716973740181) (lf 136350985551916) (lf 101716973740181) (lf 101716973740181)) (node (lf 12396716465226540220432) (lf 124803965255692) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16175177957) (lf 936825693675978764) (lf 16175177957) (lf 16175177957))) (node (node (lf 3422855203) (lf 3506559) (lf 3422855203) (lf 3422855203)) (node (lf 1531963) (lf 9150611980239078457396) (lf 1531963) (lf 1531963)) (node (lf 8191327264458147414166) (lf 855766399216762902) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712114405) (lf 855765297221861396) (lf 16712114405) (lf 16712114405))))) (node (node (node (node (lf 286739) (lf 17114783927) (lf 7010591491709087449108) (lf 286739)) (node (lf 125905692565667) (lf 1144008871808172039) (lf 125905692565667) (lf 125905692565667)) (node (lf 12685107381) (lf 123157516812342) (lf 12685107381) (lf 12685107381)) (node (lf 1117015867454570696) (lf 1022420479841370138) (lf 1117015867454570696) (lf 1117015867454570696))) (node (node (lf 1646761) (lf 3178765) (lf 8191345245313766752282) (lf 1646761)) (node (lf 11611234443) (lf 126452763508814) (lf 11611234443) (lf 11611234443)) (node (lf 125907840311491) (lf 9150666036628746534988) (lf 125907840311491) (lf 125907840311491)) (node (lf 843875) (lf 1022438072832983078) (lf 843875) (lf 843875))) (node (node (lf 12013707411) (lf 3391803) (lf 7674701308757696561188) (lf 12013707411)) (node (lf 11215841098488869093392) (lf 1144040758115811430) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 51132458639373) (lf 9372062999808240975958) (lf 51132458639373) (lf 51132458639373)) (node (lf 136904835915977) (lf 972886377807675462) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 12550627467) (lf 3514795) (lf 8560226102284798001212) (lf 12550627467)) (node (lf 31339772698647) (lf 1008923975952810030) (lf 31339772698647) (lf 31339772698647)) (node (lf 6107586627) (lf 78071969611790) (lf 6107586627) (lf 6107586627)) (node (lf 17114718439) (lf 8191237151226128269324) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 1597587) (lf 16712114361) (lf 8191048005539336503318) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 123157382332423) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12819325103) (lf 9150620988537844842550) (lf 12819325103) (lf 12819325103)) (node (lf 104576584825607806998102042) (lf 96763667415072) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 42334217707533) (lf 3326229) (lf 999895880608120864) (lf 42334217707533)) (node (lf 90673421184014633310388236) (lf 126450682986503) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 127007083520195) (lf 131956428636238) (lf 127007083520195) (lf 127007083520195)) (node (lf 134705812644005) (lf 855785090914435128) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 12147957909) (lf 3293509) (lf 8560081975002093977638) (lf 12147957909)) (node (lf 3691421747) (lf 17046757502) (lf 3691421747) (lf 3691421747)) (node (lf 8117504253868195217548) (lf 1080990369439416422) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909387) (lf 990910671921840216) (lf 909387) (lf 909387))) (node (node (lf 120958896783500) (lf 3457387) (lf 7674737355146901635140) (lf 120958896783500)) (node (lf 9076653869361651826838) (lf 9372062977818008420398) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12544200349672429731908) (lf 124804502126612) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 132507057660081) (lf 855761998686978062) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 581639) (lf 14093884496544365527102) (lf 7305703369191469744150) (lf 581639)) (node (lf 1384489) (lf 1116992771199516679) (lf 1384489) (lf 1384489)) (node (lf 17114325175) (lf 12482936890) (lf 17114325175) (lf 17114325175)) (node (lf 14832853197) (lf 124808529051680) (lf 14832853197) (lf 14832853197))) (node (node (lf 9961593105863934074886) (lf 3326241) (lf 990896377800671264) (lf 9961593105863934074886)) (node (lf 8707709974640019669132) (lf 1035947769988956250) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5973352521) (lf 125359358771284) (lf 5973352521) (lf 5973352521)) (node (lf 128108608413863) (lf 1022431477239513148) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5972893719) (lf 3178833) (lf 8560145030894435418160) (lf 5972893719)) (node (lf 1482805) (lf 1035922479140995116) (lf 1482805) (lf 1482805)) (node (lf 100949364644900102929465358) (lf 136354877866086) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1859755) (lf 6493920523659648335884) (lf 1859755) (lf 1859755))) (node (node (lf 122058542629006) (lf 3424633) (lf 8191345279398627213400) (lf 122058542629006)) (node (lf 136901614297269) (lf 12080283700) (lf 136901614297269) (lf 136901614297269)) (node (lf 122610110882003) (lf 1022439171136667668) (lf 122610110882003) (lf 122610110882003)) (node (lf 2007251) (lf 7969885230639977381902) (lf 2007251) (lf 2007251)))) (node (node (node (lf 598057) (lf 3195139) (lf 8191246163922941165590) (lf 598057)) (node (lf 12416524453) (lf 1144016568860000314) (lf 12416524453) (lf 12416524453)) (node (lf 13624713411) (lf 13690847308) (lf 13624713411) (lf 13624713411)) (node (lf 17114587355) (lf 1022421580024102948) (lf 17114587355) (lf 17114587355))) (node (node (lf 9731956877) (lf 3457327) (lf 8560036937906308562980) (lf 9731956877)) (node (lf 131403519221927) (lf 1835141) (lf 131403519221927) (lf 131403519221927)) (node (lf 6107537483) (lf 9150566962934502342742) (lf 6107537483) (lf 6107537483)) (node (lf 66527500754985) (lf 1022435875420307518) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 50031738707979) (lf 3211609) (lf 7969849224932702535736) (lf 50031738707979)) (node (lf 103916265447573) (lf 1008906383766503470) (lf 103916265447573) (lf 103916265447573)) (node (lf 132505178579145) (lf 828739303894351884) (lf 132505178579145) (lf 132505178579145)) (node (lf 15906676909) (lf 7674584201973245181964) (lf 15906676909) (lf 15906676909))) (node (node (lf 11476983971) (lf 126452897726469) (lf 11476983971) (lf 11476983971)) (node (lf 94905178124558541550665770) (lf 9150620987438333214772) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9076798001593970114710) (lf 936831192509579286) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523817079) (lf 990873288056242196) (lf 8523817079) (lf 8523817079))))) (node (node (node (node (lf 1138821) (lf 2039929) (lf 8117396136133673811988) (lf 1138821)) (node (lf 125906229469349) (lf 819750798753185838) (lf 125906229469349) (lf 125906229469349)) (node (lf 12685107373) (lf 1008923976489680950) (lf 12685107373) (lf 12685107373)) (node (lf 9150593986187843141784) (lf 936833391532834842) (lf 9150593986187843141784) (lf 9150593986187843141784))) (node (node (lf 1812045835) (lf 3293453) (lf 936838887815544864) (lf 1812045835)) (node (lf 12550758563) (lf 638983) (lf 12550758563) (lf 12550758563)) (node (lf 1026930679425286276) (lf 139651667968076) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892579) (lf 1022420481317765168) (lf 1892579) (lf 1892579))) (node (node (lf 14161207443) (lf 3522875) (lf 8117450188125295378468) (lf 14161207443)) (node (lf 11216124826914660876304) (lf 16107044871) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 100344827939107644646129676) (lf 15034171482) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 136904835899561) (lf 1022439174492110918) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 12684845205) (lf 3457381) (lf 8560289152679581302844) (lf 12684845205)) (node (lf 93696104703966975552176150) (lf 1035951071275302958) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14430134419) (lf 1022413881966198798) (lf 14430134419) (lf 14430134419)) (node (lf 62129856913489) (lf 8560226075896518934540) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 106501) (lf 136904835801273) (lf 855766396733489174) (lf 106501)) (node (lf 100617059377319) (lf 12080685108) (lf 100617059377319) (lf 100617059377319)) (node (lf 17114325175) (lf 9372026953419035902006) (lf 17114325175) (lf 17114325175)) (node (lf 122610245066907) (lf 124806918242336) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 9887797121270128132100) (lf 3277079) (lf 936849882931986464) (lf 9887797121270128132100)) (node (lf 97318390243469) (lf 1089620) (lf 97318390243469) (lf 97318390243469)) (node (lf 1035937878814244998) (lf 1117018059967332430) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9003074085041039229092) (lf 1022431476971077688) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 10256777027746147745798) (lf 3227975) (lf 8117423167627042734118) (lf 10256777027746147745798)) (node (lf 3691405347) (lf 9371729710346070769708) (lf 3691405347) (lf 3691405347)) (node (lf 8707854109071898083468) (lf 1144046261780856944) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 614443) (lf 1044959922616074328) (lf 614443) (lf 614443))) (node (node (lf 12819062935) (lf 3408241) (lf 8560226106682844512324) (lf 12819062935)) (node (lf 66524279136309) (lf 837768492375031860) (lf 66524279136309) (lf 66524279136309)) (node (lf 12544200349672429617172) (lf 1022413882368851988) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 16174948529) (lf 7305649321597894688782) (lf 16174948529) (lf 16174948529)))) (node (node (node (lf 1630343) (lf 17114587327) (lf 8560081966206000955414) (lf 1630343)) (node (lf 7046766631) (lf 12214919222) (lf 7046766631) (lf 7046766631)) (node (lf 12819308721) (lf 1080987068354396218) (lf 12819308721) (lf 12819308721)) (node (lf 52232909938767) (lf 120952923586592) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 783705509597364358) (lf 3260709) (lf 972885277557686304) (lf 783705509597364358)) (node (lf 26941189316623) (lf 14630469637) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027399367) (lf 1035953265466703956) (lf 14027399367) (lf 14027399367)) (node (lf 9076870068535266394278) (lf 1022438074309378108) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 3825475609) (lf 3342673) (lf 8191246178216592326704) (lf 3825475609)) (node (lf 33538930286629) (lf 1026943871886327852) (lf 33538930286629) (lf 33538930286629)) (node (lf 62127843434573) (lf 139654083887216) (lf 62127843434573) (lf 62127843434573)) (node (lf 9224444023323630321834) (lf 675616912067182604) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 158331889188880) (lf 3187075) (lf 158331889188880) (lf 158331889188880)) (node (lf 136901614297257) (lf 1008926175378751540) (lf 136901614297257) (lf 136901614297257)) (node (lf 135804653084887) (lf 124804636344342) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023635) (lf 675621310113693716) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1253511) (lf 3326211) (lf 8560226081394077073430) (lf 1253511)) (node (lf 15637881001) (lf 123158993625164) (lf 15637881001) (lf 15637881001)) (node (lf 14161633475) (lf 117661435084876) (lf 14161633475) (lf 14161633475)) (node (lf 123710025212113) (lf 1130517866685792292) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 14026940557) (lf 3244337) (lf 7969786163542802956324) (lf 14026940557)) (node (lf 105015105872015) (lf 1035953267547095140) (lf 105015105872015) (lf 105015105872015)) (node (lf 13758980291) (lf 15034138710) (lf 13758980291) (lf 13758980291)) (node (lf 66527500738633) (lf 1044959920871243838) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1270064576834265098) (lf 3359067) (lf 8117504242315940200504) (lf 1270064576834265098)) (node (lf 134702322458773) (lf 1008908582789791790) (lf 134702322458773) (lf 134702322458773)) (node (lf 132506252353681) (lf 1022421578413490188) (lf 132506252353681) (lf 132506252353681)) (node (lf 7584211047) (lf 7305658327697637818380) (lf 7584211047) (lf 7584211047))) (node (node (lf 29140078338083) (lf 810742494416699399) (lf 29140078338083) (lf 29140078338083)) (node (lf 94905178124557991190806554) (lf 131953475846196) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 66526426865689) (lf 990874388038123542) (lf 66526426865689) (lf 66526426865689)) (node (lf 8523800679) (lf 7010501419716539875348) (lf 8523800679) (lf 8523800679)))))) (node (node (node (node (node (lf 90119) (lf 7986667575) (lf 8560036929110215540756) (lf 90119)) (node (lf 55528894341157) (lf 1080958476085460999) (lf 55528894341157) (lf 55528894341157)) (node (lf 9224227824150619963546) (lf 7896044233139708969014) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709622509769) (lf 1044959918186889238) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 1384581) (lf 3383707) (lf 792718200034033690) (lf 1384581)) (node (lf 3959791659) (lf 13690830855) (lf 3959791659) (lf 3959791659)) (node (lf 55530505183301) (lf 8486529206778466173004) (lf 55530505183301) (lf 55530505183301)) (node (lf 123709890961617) (lf 1022418281623388198) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1812111379) (lf 3408183) (lf 7231952429390097743908) (lf 1812111379)) (node (lf 8781505959783715651726) (lf 15301640197) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1679437) (lf 125358687682646) (lf 1679437) (lf 1679437)) (node (lf 108807751488355205353373736) (lf 990899676805562436) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 12550627475) (lf 3539291) (lf 8117423179721670639676) (lf 12550627475)) (node (lf 9002857884217955877012) (lf 112161863598126) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1080987069898621072) (lf 1022435872064864268) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 7449927759) (lf 8191147079233580695564) (lf 7449927759) (lf 7449927759)))) (node (node (node (lf 1204359) (lf 1693419988264484920) (lf 8117423157731438084116) (lf 1204359)) (node (lf 8412526040113556504708) (lf 1080959575597105159) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1564735) (lf 1035951071812173878) (lf 1564735) (lf 1564735)) (node (lf 51133398212635) (lf 1022438072027676698) (lf 51133398212635) (lf 51133398212635))) (node (node (lf 11476770955) (lf 3260687) (lf 1044926379994693664) (lf 11476770955)) (node (lf 24741897609229) (lf 15033475156) (lf 24741897609229) (lf 24741897609229)) (node (lf 56630687899719) (lf 1117010363385823310) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731139018789) (lf 1022431476434206768) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 46732801155093) (lf 3162431) (lf 8560226089090658467876) (lf 46732801155093)) (node (lf 16174686383) (lf 16644087928) (lf 16174686383) (lf 16174686383)) (node (lf 130306155323589) (lf 131956025983066) (lf 130306155323589) (lf 130306155323589)) (node (lf 8855486620552901755048) (lf 990906273875329104) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 12684796045) (lf 3457383) (lf 8191291221909447508030) (lf 12684796045)) (node (lf 101717107859607) (lf 125356003328046) (lf 101717107859607) (lf 101717107859607)) (node (lf 48933972369429) (lf 1022431474152505358) (lf 48933972369429) (lf 48933972369429)) (node (lf 13577312605488510795824) (lf 6493920524759159963662) (lf 13577312605488510795824) (lf 13577312605488510795824)))) (node (node (node (lf 1220741) (lf 2089211) (lf 7674584207470803320854) (lf 1220741)) (node (lf 127005875298467) (lf 1144013270459334708) (lf 127005875298467) (lf 127005875298467)) (node (lf 12819325111) (lf 112162668904506) (lf 12819325111) (lf 12819325111)) (node (lf 9224371956382669815962) (lf 138001460477984) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 13758505101) (lf 3244315) (lf 990895278289027104) (lf 13758505101)) (node (lf 103915460010125) (lf 123159664713814) (lf 103915460010125) (lf 103915460010125)) (node (lf 4899528773) (lf 1144050653250650190) (lf 4899528773) (lf 4899528773)) (node (lf 65427989127239) (lf 1022438074040942648) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 12282159251) (lf 3457357) (lf 8560118009296671146032) (lf 12282159251)) (node (lf 12148170899) (lf 100067101294636) (lf 12148170899) (lf 12148170899)) (node (lf 61029271347279) (lf 126459138850916) (lf 61029271347279) (lf 61029271347279)) (node (lf 1941707) (lf 1044959923018727518) (lf 1941707) (lf 1941707))) (node (node (lf 12819030159) (lf 3391859) (lf 8560226107782356140102) (lf 12819030159)) (node (lf 11511308765289750364184) (lf 123157382545460) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 52232775720983) (lf 1022421578950361108) (lf 52232775720983) (lf 52232775720983)) (node (lf 1007667) (lf 8117360104038119899150) (lf 1007667) (lf 1007667)))) (node (node (node (lf 598023) (lf 2089185) (lf 8191201127926667378710) (lf 598023)) (node (lf 7046832169) (lf 981886982408585274) (lf 7046832169) (lf 7046832169)) (node (lf 1548465) (lf 126456320278586) (lf 1548465) (lf 1548465)) (node (lf 1576329145188270158) (lf 138004279394336) (lf 1576329145188270158) (lf 1576329145188270158))) (node (node (lf 5435957263) (lf 3309863) (lf 1044943972181000224) (lf 5435957263)) (node (lf 91277957943850287122169870) (lf 125359358771207) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15638012101) (lf 1117019159478976596) (lf 15638012101) (lf 15638012101)) (node (lf 62129454243941) (lf 1022425979815510078) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 14563877015) (lf 3490133) (lf 8191345257408394657840) (lf 14563877015)) (node (lf 11363464596172608782356) (lf 126455380754476) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 12396716465226540220488) (lf 1022399588180606988) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 7315693645) (lf 792710503452639244) (lf 7315693645) (lf 7315693645))) (node (node (lf 1335331) (lf 3408255) (lf 1335331) (lf 1335331)) (node (lf 136901614280873) (lf 1144037462735044660) (lf 136901614280873) (lf 136901614280873)) (node (lf 135804653068487) (lf 1130500273559961622) (lf 135804653068487) (lf 135804653068487)) (node (lf 1859763) (lf 8559964871516177481748) (lf 1859763) (lf 1859763))))) (node (node (node (node (lf 155659) (lf 16712130743) (lf 7674638249566820237332) (lf 155659)) (node (lf 88255274414894044026257412) (lf 11543085063) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 33539064504365) (lf 112162400469046) (lf 33539064504365) (lf 33539064504365)) (node (lf 136903762043033) (lf 1022408385213284378) (lf 136903762043033) (lf 136903762043033))) (node (node (lf 1646737) (lf 3260681) (lf 8117360110635189665818) (lf 1646737)) (node (lf 11745468587) (lf 15033475150) (lf 11745468587) (lf 11745468587)) (node (lf 97926681079912863791333380) (lf 8855473095452583051340) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013431976714764496) (lf 1022425978204897318) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 3422773267) (lf 3277113) (lf 8560118002699601379364) (lf 3422773267)) (node (lf 62125695688749) (lf 1080990361923141639) (lf 62125695688749) (lf 62125695688749)) (node (lf 44535388872717) (lf 9150666042126304673878) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108608659625) (lf 1022439174357893188) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 14698373275) (lf 3244383) (lf 8560181066288524214332) (lf 14698373275)) (node (lf 34638441930791) (lf 1080959575597416494) (lf 34638441930791) (lf 34638441930791)) (node (lf 6107603027) (lf 1044959917515800588) (lf 6107603027) (lf 6107603027)) (node (lf 7449731119) (lf 7674701295563557027852) (lf 7449731119) (lf 7449731119)))) (node (node (node (lf 1335435) (lf 16712130745) (lf 8191345242015231868948) (lf 1335435)) (node (lf 30239724199971) (lf 1144009971790233646) (lf 30239724199971) (lf 30239724199971)) (node (lf 69823216672815) (lf 9150611981338590085174) (lf 69823216672815) (lf 69823216672815)) (node (lf 104576584825608357357961290) (lf 124805575901216) (lf 104576584825608357357961290) (lf 104576584825608357357961290))) (node (node (lf 13624270987) (lf 3227925) (lf 891809487940616224) (lf 13624270987)) (node (lf 33538393350157) (lf 125351037140999) (lf 33538393350157) (lf 33538393350157)) (node (lf 98531217821732469624815622) (lf 1117012562409111630) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 130307766132933) (lf 1022439173015715888) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 10182981059645284720644) (lf 3490115) (lf 8560280132286187012132) (lf 10182981059645284720644)) (node (lf 16174686353) (lf 17046683653) (lf 16174686353) (lf 16174686353)) (node (lf 121509793800333) (lf 1035953273654001764) (lf 121509793800333) (lf 121509793800333)) (node (lf 893027) (lf 1022439175163199568) (lf 893027) (lf 893027))) (node (node (lf 103364428988556) (lf 3359083) (lf 8560262132181328658494) (lf 103364428988556)) (node (lf 9076653869361651925158) (lf 131953073193006) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133264076821) (lf 1044959917650018318) (lf 51133264076821) (lf 51133264076821)) (node (lf 132507057856721) (lf 8191029986742780477454) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 122887) (lf 14093884496544902529118) (lf 7674593214670058078230) (lf 122887)) (node (lf 8486322021408760414342) (lf 981884783385329718) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 17114325179) (lf 123157785247802) (lf 17114325179) (lf 17114325179)) (node (lf 191321265045580) (lf 124807857881120) (lf 191321265045580) (lf 191321265045580))) (node (node (lf 9961448974183116652550) (lf 3244321) (lf 891817184522125344) (lf 9961448974183116652550)) (node (lf 8707709976289488486564) (lf 123159933132890) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436416069) (lf 1117010363385823316) (lf 5436416069) (lf 5436416069)) (node (lf 108203214782563297027211302) (lf 1022421581634715708) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1677910037) (lf 3457359) (lf 7674701315354766327856) (lf 1677910037)) (node (lf 12550824099) (lf 9371783753541599313964) (lf 12550824099) (lf 12550824099)) (node (lf 100949364644900102929465414) (lf 9372063007504822370404) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1958091) (lf 7674485122781442850828) (lf 1958091) (lf 1958091))) (node (node (lf 104463940632718) (lf 3252619) (lf 8191327260602071187536) (lf 104463940632718)) (node (lf 12416639157) (lf 1026919677798547508) (lf 12416639157) (lf 12416639157)) (node (lf 103367511432038939215151174) (lf 1130517865612050452) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13651140118577370775602) (lf 7674701296663068655630) (lf 13651140118577370775602) (lf 13651140118577370775602)))) (node (node (node (lf 598033) (lf 1974497) (lf 8191237156723686408214) (lf 598033)) (node (lf 12416524455) (lf 12483338298) (lf 12416524455) (lf 12416524455)) (node (lf 4765294659) (lf 9372062984415078187066) (lf 4765294659) (lf 4765294659)) (node (lf 17114603743) (lf 1022418281489170468) (lf 17114603743) (lf 17114603743))) (node (node (lf 3288604689) (lf 3457325) (lf 990910671452045344) (lf 3288604689)) (node (lf 97318524510351) (lf 131956428636167) (lf 97318524510351) (lf 97318524510351)) (node (lf 8560262142083443769540) (lf 16643981396) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129454243913) (lf 936853184352747582) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 972878684850667668) (lf 3473751) (lf 7969840217733447778360) (lf 972878684850667668)) (node (lf 103915996995749) (lf 139649520484396) (lf 103915996995749) (lf 103915996995749)) (node (lf 12396716465226540187664) (lf 1022407284762116108) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16175177933) (lf 1044912086343483404) (lf 16175177933) (lf 16175177933))) (node (node (lf 11208532131) (lf 3539327) (lf 11208532131) (lf 11208532131)) (node (lf 34638710399003) (lf 125356405981236) (lf 34638710399003) (lf 34638710399003)) (node (lf 9076798002144061571222) (lf 1022421579084578838) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712114357) (lf 882786895388737556) (lf 16712114357) (lf 16712114357))))) (node (node (node (node (lf 548883) (lf 16577781975) (lf 7231952420594004721684) (lf 548883)) (node (lf 125906229436579) (lf 1144008872412823596) (lf 125906229436579) (lf 125906229436579)) (node (lf 12685107373) (lf 1035927976699134006) (lf 12685107373) (lf 12685107373)) (node (lf 1008925627905540248) (lf 1022421579353014298) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 7379454317793767374980) (lf 3195149) (lf 8560280126788628873242) (lf 7379454317793767374980)) (node (lf 11745452195) (lf 131948912164871) (lf 11745452195) (lf 11745452195)) (node (lf 125907840344261) (lf 131955086458956) (lf 125907840344261) (lf 125907840344261)) (node (lf 811075) (lf 1022439172344627238) (lf 811075) (lf 811075))) (node (node (lf 14161191059) (lf 3440955) (lf 8117423166527531106340) (lf 14161191059)) (node (lf 91882494582086001678942224) (lf 1144040758250029158) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 100344827939109294114947140) (lf 139652339056726) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136904835915945) (lf 1022435875957178438) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 14698111115) (lf 3375461) (lf 8191327249606954909756) (lf 14698111115)) (node (lf 34638307581975) (lf 117659421818926) (lf 34638307581975) (lf 34638307581975)) (node (lf 6107586579) (lf 124804099473422) (lf 6107586579) (lf 6107586579)) (node (lf 16040911023) (lf 8560172032700990390284) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 1597603) (lf 16712016089) (lf 738672804677025814) (lf 1597603)) (node (lf 88859811120682653817520134) (lf 1035926877187244039) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1564859) (lf 126456051843126) (lf 1564859) (lf 1564859)) (node (lf 122610379350227) (lf 124806381305888) (lf 122610379350227) (lf 122610379350227))) (node (node (lf 9887652990688889487364) (lf 3162391) (lf 1044931877552914464) (lf 9887652990688889487364)) (node (lf 90673421238059478307651596) (lf 131948912214021) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 127008023060679) (lf 1835086) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108474179749) (lf 1022421581366280248) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 810731505810817156) (lf 3342661) (lf 7674674288259443916838) (lf 810731505810817156)) (node (lf 3959857203) (lf 6715398563727063498796) (lf 3959857203) (lf 3959857203)) (node (lf 8707800064226900869260) (lf 15436873830) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 909355) (lf 1022438076188426328) (lf 909355) (lf 909355))) (node (node (lf 990895282450497676) (lf 3506539) (lf 8560181070686570725444) (lf 990895282450497676)) (node (lf 9076653868811560468630) (lf 139649654702126) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12544200349672429731860) (lf 137998641659924) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16175145169) (lf 936826793187606542) (lf 16175145169) (lf 16175145169)))) (node (node (node (lf 1171591) (lf 115457101795695841518534718) (lf 7674638250666331865110) (lf 1171591)) (node (lf 2751782949) (lf 12214255621) (lf 2751782949) (lf 2751782949)) (node (lf 12819341497) (lf 8043744288718243676218) (lf 12819341497) (lf 12819341497)) (node (lf 15101305037) (lf 138002668584992) (lf 15101305037) (lf 15101305037))) (node (node (lf 9961593105863866925062) (lf 3178789) (lf 999903577189629984) (lf 9961593105863866925062)) (node (lf 8707709976289488437388) (lf 1080983766262743130) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7047094345) (lf 126458870415444) (lf 7047094345) (lf 7047094345)) (node (lf 131407143297191) (lf 972880880249536572) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 2214797333) (lf 3211601) (lf 7674728336952530599984) (lf 2214797333)) (node (lf 31339638579221) (lf 11543412780) (lf 31339638579221) (lf 31339638579221)) (node (lf 100949364644899552838074382) (lf 9372063008604333998182) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2056395) (lf 6789068428839538032652) (lf 2056395) (lf 2056395))) (node (node (lf 122058542596238) (lf 3449251) (lf 8560289170271767347292) (lf 122058542596238)) (node (lf 12416639145) (lf 1008923976355463220) (lf 12416639145) (lf 12416639145)) (node (lf 119311441748167) (lf 1044959918052671508) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007219) (lf 8560181040999756775438) (lf 2007219) (lf 2007219)))) (node (node (node (lf 79791760605869320014184452) (lf 3227907) (lf 8560181045397803286550) (lf 79791760605869320014184452)) (node (lf 15637749925) (lf 1144016568994218042) (lf 15637749925) (lf 15637749925)) (node (lf 14161584323) (lf 123158993207372) (lf 14161584323) (lf 14161584323)) (node (lf 17114587351) (lf 1022424878559035428) (lf 17114587351) (lf 17114587351))) (node (node (lf 11879456911) (lf 3522863) (lf 6789194542823244169252) (lf 11879456911)) (node (lf 105015240155279) (lf 1835015) (lf 105015240155279) (lf 105015240155279)) (node (lf 6107553867) (lf 119861129461846) (lf 6107553867) (lf 6107553867)) (node (lf 66528037642341) (lf 990896378270679102) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1270046982567772170) (lf 3227993) (lf 8117423177522647384120) (lf 1270046982567772170)) (node (lf 101716973625493) (lf 9150404811357684154414) (lf 101716973625493) (lf 101716973625493)) (node (lf 132506252353741) (lf 1022418279878557708) (lf 132506252353741) (lf 132506252353741)) (node (lf 15906480301) (lf 7969732107153134878732) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013854883) (lf 131950321729543) (lf 12013854883) (lf 12013854883)) (node (lf 94905178124558541550665754) (lf 126455917625396) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1777753) (lf 1022431474689376278) (lf 1777753) (lf 1777753)) (node (lf 8121147495) (lf 1044916484389994516) (lf 8121147495) (lf 8121147495))))) (node (node (node (node (lf 1204357) (lf 66528440295513) (lf 8560117993903508357140) (lf 1204357)) (node (lf 125906229502117) (lf 837765192095219719) (lf 125906229502117) (lf 125906229502117)) (node (lf 12685058221) (lf 8486466144289054965814) (lf 12685058221) (lf 12685058221)) (node (lf 1117015867454455960) (lf 1022431474957811738) (lf 1117015867454455960) (lf 1117015867454455960))) (node (node (lf 2885787659) (lf 3326221) (lf 1044925280483049504) (lf 2885787659)) (node (lf 12550758539) (lf 1105998) (lf 12550758539) (lf 12550758539)) (node (lf 1026932878448541828) (lf 117653516222542) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1859779) (lf 855780692867924016) (lf 1859779) (lf 1859779))) (node (node (lf 12013756563) (lf 3195197) (lf 8191237164420267802660) (lf 12013756563)) (node (lf 11879702701) (lf 16107233392) (lf 11879702701) (lf 11879702701)) (node (lf 114912724082885) (lf 1144037465285181530) (lf 114912724082885) (lf 114912724082885)) (node (lf 136905372803273) (lf 1044959921408114758) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14832328853) (lf 3506533) (lf 7674728344649111994430) (lf 14832328853)) (node (lf 93696104730989123407757334) (lf 1080987067549089838) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14698569923) (lf 1022418280012775438) (lf 14698569923) (lf 14698569923)) (node (lf 62129856913457) (lf 8117540246923703418892) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 172037) (lf 9187586568371679461560) (lf 936831191234117654) (lf 172037)) (node (lf 127005338443943) (lf 12080021511) (lf 127005338443943) (lf 127005338443943)) (node (lf 1564847) (lf 136351656640566) (lf 1564847) (lf 1564847)) (node (lf 9224371956933029675210) (lf 138001057775648) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 9887797121270329483268) (lf 3293463) (lf 990893079265738784) (lf 9887797121270329483268)) (node (lf 130304007577765) (lf 688135) (lf 130304007577765) (lf 130304007577765)) (node (lf 8486466154191170060422) (lf 15435874382) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8707908163813707907236) (lf 1130517868027969592) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 84023517546404981246148614) (lf 3293511) (lf 8191345251910836518950) (lf 84023517546404981246148614)) (node (lf 3959840787) (lf 7527082324569524437036) (lf 3959840787) (lf 3959840787)) (node (lf 44535523139655) (lf 16644833400) (lf 44535523139655) (lf 44535523139655)) (node (lf 109412288176133264657432618) (lf 999920070199853148) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14966546583) (lf 3441009) (lf 8117540277710028996676) (lf 14966546583)) (node (lf 66524279136297) (lf 102266661453876) (lf 66524279136297) (lf 66524279136297)) (node (lf 1761367) (lf 1130500273425743892) (lf 1761367) (lf 1761367)) (node (lf 8892402629997261095088) (lf 7305658328797149446158) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 57349) (lf 9408965512754617893054) (lf 7305739397988488773654) (lf 57349)) (node (lf 3288670245) (lf 1144014369970962486) (lf 3288670245) (lf 3288670245)) (node (lf 1564857) (lf 15033909306) (lf 1564857) (lf 1564857)) (node (lf 69825364451415) (lf 124809334456352) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 1187857) (lf 3309861) (lf 990899676335603744) (lf 1187857)) (node (lf 34637904994319) (lf 14630821978) (lf 34637904994319) (lf 34637904994319)) (node (lf 14564270279) (lf 1080989262411497556) (lf 14564270279) (lf 14564270279)) (node (lf 8781695141208057757862) (lf 999902478013808700) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 5972959257) (lf 3375445) (lf 8560181059691454447664) (lf 5972959257)) (node (lf 33538930286613) (lf 15033794604) (lf 33538930286613) (lf 33538930286613)) (node (lf 62127843434569) (lf 139654620758136) (lf 62127843434569) (lf 62127843434569)) (node (lf 1941613) (lf 7305586270103599759372) (lf 1941613) (lf 1941613))) (node (node (lf 19327623192) (lf 3219847) (lf 19327623192) (lf 19327623192)) (node (lf 136901614297241) (lf 119858847760436) (lf 136901614297241) (lf 136901614297241)) (node (lf 122610110881943) (lf 137998775877654) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023603) (lf 6493929535256949604372) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1384583) (lf 3416479) (lf 8191327228716233981974) (lf 1384583)) (node (lf 8560118009301034123428) (lf 1026932871938015239) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8338874188302428700867) (lf 119860458373196) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101321437) (lf 1022435873675477028) (lf 15101321437) (lf 15101321437))) (node (node (lf 14027202705) (lf 3309873) (lf 8191147092427720228900) (lf 14027202705)) (node (lf 131403384938639) (lf 1035953265466703879) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698520779) (lf 1144037465016746070) (lf 14698520779) (lf 14698520779)) (node (lf 66528037642313) (lf 1022425980218163268) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1269907) (lf 3391835) (lf 8117540271112959230008) (lf 1269907)) (node (lf 6936804533563976614036) (lf 9150422825756193669166) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1080987069898653896) (lf 1022424876948422668) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 8523751535) (lf 7010555458514021908492) (lf 8523751535) (lf 8523751535))) (node (node (lf 55528894275619) (lf 918828887084204039) (lf 55528894275619) (lf 55528894275619)) (node (lf 103916399648923) (lf 9372026952319524274228) (lf 103916399648923) (lf 103916399648923)) (node (lf 12691760790363645214744) (lf 1022438071759241238) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 8523800663) (lf 7231862348601457147924) (lf 8523800663) (lf 8523800663)))))) (node (node (node (node (node (lf 155655) (lf 17114800375) (lf 6789194534027151147028) (lf 155655)) (node (lf 88253503491431971867082756) (lf 1116987273641295879) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 9224218816401005428890) (lf 1008908583326662710) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 136904298930391) (lf 1130531059885998102) (lf 136904298930391) (lf 136904298930391))) (node (node (lf 1646725) (lf 3178761) (lf 855768595756744730) (lf 1646725)) (node (lf 3959808043) (lf 13691314252) (lf 3959808043) (lf 3959808043)) (node (lf 55531042054213) (lf 8855464088253328293964) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101305049) (lf 1022420480646676518) (lf 15101305049) (lf 15101305049))) (node (node (lf 3422724115) (lf 3424567) (lf 7674674287159932289060) (lf 3422724115)) (node (lf 8781505959783715618958) (lf 15301910628) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 51132727140427) (lf 8855473100950141190230) (lf 51132727140427) (lf 51132727140427)) (node (lf 132506789404901) (lf 1022438074846249028) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 14698111123) (lf 3277149) (lf 7674728343549600366652) (lf 14698111123)) (node (lf 9002857885867424645268) (lf 123156979892270) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8855446076609772716176) (lf 990868890479984652) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 7449927727) (lf 7231952416195958210572) (lf 7449927727) (lf 7449927727)))) (node (node (node (lf 1335431) (lf 1693419988264353848) (lf 8560145015501272629268) (lf 1335431)) (node (lf 8412526040113757855876) (lf 11677319173) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 34638576148527) (lf 15033876534) (lf 34638576148527) (lf 34638576148527)) (node (lf 52232909905995) (lf 999883786316136474) (lf 52232909905995) (lf 52232909905995))) (node (node (lf 13624254603) (lf 3293455) (lf 828759092217905184) (lf 13624254603)) (node (lf 33538393350181) (lf 15033073671) (lf 33538393350181) (lf 33538393350181)) (node (lf 56630687948871) (lf 14362001486) (lf 56630687948871) (lf 56630687948871)) (node (lf 13134568226422340206660) (lf 972874283179769904) (lf 13134568226422340206660) (lf 13134568226422340206660))) (node (node (lf 10182836929063844724740) (lf 3350935) (lf 8117540260117842952228) (lf 10182836929063844724740)) (node (lf 11879686313) (lf 16643981319) (lf 11879686313) (lf 11879686313)) (node (lf 114912724033677) (lf 136354072559706) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150634525732254580904) (lf 1022438075651555408) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 14832279693) (lf 3539303) (lf 8560226103384309628990) (lf 14832279693)) (node (lf 135802102669463) (lf 9371972905825460846638) (lf 135802102669463) (lf 135802102669463)) (node (lf 51132995625029) (lf 1022435872199081998) (lf 51132995625029) (lf 51132995625029)) (node (lf 13577312605488242360368) (lf 6124994650483552600078) (lf 13577312605488242360368) (lf 13577312605488242360368)))) (node (node (node (lf 1351813) (lf 2056411) (lf 8191093041535610290198) (lf 1351813)) (node (lf 127005875364007) (lf 100060793061383) (lf 127005875364007) (lf 127005875364007)) (node (lf 140200551866551) (lf 981886979388588090) (lf 140200551866551) (lf 140200551866551)) (node (lf 1810525) (lf 107758783856672) (lf 1810525) (lf 1810525))) (node (node (lf 13758734477) (lf 3277083) (lf 999902477677985824) (lf 13758734477)) (node (lf 130303739076749) (lf 1026938371845161046) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436416071) (lf 17046683726) (lf 5436416071) (lf 5436416071)) (node (lf 57731273252903) (lf 1130524465097834552) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 14429642899) (lf 3490125) (lf 8117414165925346115632) (lf 14429642899)) (node (lf 12550856883) (lf 9371765739143089799212) (lf 12550856883) (lf 12550856883)) (node (lf 52232238784527) (lf 9371981942711529554020) (lf 52232238784527) (lf 52232238784527)) (node (lf 1941675) (lf 1130531064717836382) (lf 1941675) (lf 1941675))) (node (node (lf 14966513807) (lf 3424627) (lf 8191327255104513048646) (lf 14966513807)) (node (lf 94300641405253634983526424) (lf 12080234548) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 48934106488855) (lf 1022424877485293588) (lf 48934106488855) (lf 48934106488855)) (node (lf 811091) (lf 8560081961807954444302) (lf 811091) (lf 811091)))) (node (node (node (lf 598021) (lf 16712081633) (lf 7674701301061115166742) (lf 598021)) (node (lf 7046897705) (lf 123157785665594) (lf 7046897705) (lf 7046897705)) (node (lf 1515697) (lf 131953878499386) (lf 1515697) (lf 1515697)) (node (lf 123710025195735) (lf 1022408385884373028) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 2214731789) (lf 3326247) (lf 990906273405468704) (lf 2214731789)) (node (lf 91277957943850287122137102) (lf 125359359058020) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14564335817) (lf 15435874388) (lf 14564335817) (lf 14564335817)) (node (lf 66527500755045) (lf 1130512370872401982) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 12416393365) (lf 3359063) (lf 8560289146082511536176) (lf 12416393365)) (node (lf 11363446580124630417428) (lf 9371981911925203976236) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 12396576851988690042896) (lf 1022401787203895308) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7315693613) (lf 828739301008474124) (lf 7315693613) (lf 7315693613))) (node (node (lf 2617548835) (lf 3441023) (lf 2617548835) (lf 2617548835)) (node (lf 16711622809) (lf 8486529193584326639668) (lf 16711622809) (lf 16711622809)) (node (lf 122609976533143) (lf 1022418280549646358) (lf 122609976533143) (lf 122609976533143)) (node (lf 1728691) (lf 792714901499150356) (lf 1728691) (lf 1728691))))) (node (node (node (node (lf 286731) (lf 17114783975) (lf 8117360107336654782484) (lf 286731)) (node (lf 88255274414894044227608580) (lf 11543830572) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1423171021246464044) (lf 981884780365332534) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 136904298930377) (lf 1022413882771505178) (lf 136904298930377) (lf 136904298930377))) (node (node (lf 1384601) (lf 3293449) (lf 8117504225823265783834) (lf 1384601)) (node (lf 11611234467) (lf 15033491534) (lf 11611234467) (lf 11611234467)) (node (lf 97926681115941660810297348) (lf 9150621000632472748108) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1859683) (lf 1022431475763118118) (lf 1859683) (lf 1859683))) (node (node (lf 10134659219) (lf 3309881) (lf 7010609514903689986084) (lf 10134659219)) (node (lf 62125695672361) (lf 15436128358) (lf 62125695672361) (lf 62125695672361)) (node (lf 59929625501773) (lf 131955757547606) (lf 59929625501773) (lf 59929625501773)) (node (lf 136905372803303) (lf 1044959921273897028) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 12550627475) (lf 3277151) (lf 8117504244514963456060) (lf 12550627475)) (node (lf 34638441930775) (lf 11677630510) (lf 34638441930775) (lf 34638441930775)) (node (lf 6107619411) (lf 1022398488803180558) (lf 6107619411) (lf 6107619411)) (node (lf 16175194343) (lf 7674728317161321299980) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 1597579) (lf 136905775456473) (lf 8560280123490093989908) (lf 1597579)) (node (lf 56628540203047) (lf 1144009971319816199) (lf 56628540203047) (lf 56628540203047)) (node (lf 1432213954964701230) (lf 125356540198966) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 104576584825608357357961242) (lf 91266109194272) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 7453250302387237781643) (lf 3277077) (lf 936845484885409824) (lf 7453250302387237781643)) (node (lf 33538124849165) (lf 125353386082388) (lf 33538124849165) (lf 33538124849165)) (node (lf 98531217821735768226848774) (lf 14630469710) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 130307766132901) (lf 1044959919931719728) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 10268876947) (lf 3195205) (lf 6789194543922755797030) (lf 10268876947)) (node (lf 8855234388183685070992) (lf 17046741118) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 130305886822541) (lf 1080989269927788644) (lf 130305886822541) (lf 130305886822541)) (node (lf 892971) (lf 1044959922079203408) (lf 892971) (lf 892971))) (node (node (lf 120956615032972) (lf 3391851) (lf 8560280146579838173246) (lf 120956615032972)) (node (lf 9076653869361651925142) (lf 9372026949020989390894) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48933972254741) (lf 1022401787740766228) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507057856689) (lf 792711602964267022) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 188423) (lf 14093884496544902529086) (lf 8191102048734865047574) (lf 188423)) (node (lf 8486322024707362447494) (lf 123157517230134) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 12819292335) (lf 1026922976333430842) (lf 12819292335) (lf 12819292335)) (node (lf 123709890977997) (lf 138001997414432) (lf 123709890977997) (lf 123709890977997))) (node (node (lf 9961593089371192508422) (lf 3277089) (lf 936853181466918944) (lf 9961593089371192508422)) (node (lf 8707655931444491223180) (lf 123159933149274) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5973286981) (lf 14362001492) (lf 5973286981) (lf 5973286981)) (node (lf 131407277777095) (lf 1022424880169648188) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 2214797335) (lf 3490127) (lf 8117423173124600873008) (lf 2214797335)) (node (lf 12550824083) (lf 112161729380396) (lf 12550824083) (lf 12550824083)) (node (lf 100948774286038799349235726) (lf 139653278580836) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1958059) (lf 666609712812425228) (lf 1958059) (lf 1958059))) (node (node (lf 122056126677134) (lf 3375481) (lf 8191345275000580702288) (lf 122056126677134)) (node (lf 101717107974313) (lf 1080962874132299828) (lf 101717107974313) (lf 101717107974313)) (node (lf 103367511432038939215151126) (lf 1022435872601735188) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023669) (lf 8117423154432903200782) (lf 2023669) (lf 2023669)))) (node (node (node (lf 335897) (lf 139654621692128) (lf 7674737329858134196246) (lf 335897)) (node (lf 15637749927) (lf 12482723847) (lf 15637749927) (lf 15637749927)) (node (lf 97322144410151951708749891) (lf 139650460008506) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 140202699612375) (lf 1022420480512458788) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 5436088337) (lf 3408175) (lf 999920069864292384) (lf 5436088337)) (node (lf 105015240155303) (lf 136354475319416) (lf 105015240155303) (lf 105015240155303)) (node (lf 1663051) (lf 17046683732) (lf 1663051) (lf 1663051)) (node (lf 62129454243881) (lf 1130517868430622782) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1269787) (lf 3490135) (lf 8191201146618365050936) (lf 1269787)) (node (lf 99517816152213) (lf 98967723868206) (lf 99517816152213) (lf 99517816152213)) (node (lf 12396716465226405969936) (lf 1022408384273760268) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16175177901) (lf 6789140486433576091660) (lf 16175177901) (lf 16175177901))) (node (node (lf 11476967587) (lf 100064484048903) (lf 11476967587) (lf 11476967587)) (node (lf 33539064422427) (lf 9371972909123995729972) (lf 33539064422427) (lf 33539064422427)) (node (lf 9076770979996205891734) (lf 1022424877619511318) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16443547829) (lf 936830091722489876) (lf 16443547829) (lf 16443547829))))) (node (node (node (node (lf 548899) (lf 16577781943) (lf 7674674278363839266836) (lf 548899)) (node (lf 99517413531813) (lf 819750798618968110) (lf 99517413531813) (lf 99517413531813)) (node (lf 1548475) (lf 1080963973643927606) (lf 1548475) (lf 1548475)) (node (lf 1117015867454570648) (lf 1022424877887946778) (lf 1117015867454570648) (lf 1117015867454570648))) (node (node (lf 1138699) (lf 3244301) (lf 792723697592205344) (lf 1138699)) (node (lf 12550791339) (lf 136348368306254) (lf 12550791339) (lf 12550791339)) (node (lf 918844288368394372) (lf 9372026965513663807564) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 811043) (lf 1044959919260631078) (lf 811043) (lf 811043))) (node (node (lf 10403111059) (lf 3473723) (lf 7674728330355460833316) (lf 10403111059)) (node (lf 11216124826914795126800) (lf 16107044869) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 100344827885064449117683724) (lf 1026943874973335642) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132506789388489) (lf 990900776317190214) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 14698373275) (lf 3391845) (lf 8191345264005464424508) (lf 14698373275)) (node (lf 93696104730989123407855654) (lf 1008926174976098350) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14698602707) (lf 1022407284896333838) (lf 14698602707) (lf 14698602707)) (node (lf 17114718383) (lf 8117504218126684389388) (lf 17114718383) (lf 17114718383)))) (node (node (node (lf 7158066364012550996100) (lf 16712016057) (lf 792716001010778134) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 1080962874132037639) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819292335) (lf 9371981917422762115126) (lf 12819292335) (lf 12819292335)) (node (lf 122610379350219) (lf 138000520839200) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 9887797105876965343236) (lf 3211543) (lf 846777889042399264) (lf 9887797105876965343236)) (node (lf 90673421238057828838834188) (lf 131948912214023) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 127008023044291) (lf 139653010145358) (lf 127008023044291) (lf 127008023044291)) (node (lf 134705543946405) (lf 1022424879901212728) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1237015) (lf 3162439) (lf 8560118003799113007142) (lf 1237015)) (node (lf 3557187619) (lf 6862972516317008347180) (lf 3557187619) (lf 3557187619)) (node (lf 8707854109071898132620) (lf 1144040764222718054) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 811083) (lf 999917871176597592) (lf 811083) (lf 811083))) (node (node (lf 120958896734348) (lf 3285391) (lf 7969930296323065118788) (lf 120958896734348)) (node (lf 1515577) (lf 8486322028001467220020) (lf 1515577) (lf 1515577)) (node (lf 12544182333624451366932) (lf 1022407285298987028) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16175145137) (lf 999877188910317582) (lf 16175145137) (lf 16175145137)))) (node (node (node (lf 1237127) (lf 17114783983) (lf 8117360108436166410262) (lf 1237127)) (node (lf 3288670247) (lf 12214902838) (lf 3288670247) (lf 3288670247)) (node (lf 12819341489) (lf 117660227125306) (lf 12819341489) (lf 12819341489)) (node (lf 123160135155916) (lf 118753900298272) (lf 123160135155916) (lf 123160135155916))) (node (node (lf 11745239183) (lf 3195173) (lf 1044939574134423584) (lf 11745239183)) (node (lf 1433647) (lf 1080983764853276679) (lf 1433647) (lf 1433647)) (node (lf 7047159881) (lf 1835092) (lf 7047159881) (lf 7047159881)) (node (lf 135805189808295) (lf 1022435875286089788) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 3825410069) (lf 3244369) (lf 8117450194722365145136) (lf 3825410069)) (node (lf 33538661834773) (lf 117659287601196) (lf 33538661834773) (lf 33538661834773)) (node (lf 1712209) (lf 139653412798566) (lf 1712209) (lf 1712209)) (node (lf 2056363) (lf 7969660049559096819724) (lf 2056363) (lf 2056363))) (node (node (lf 999903581216882830) (lf 3473785) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 12416639129) (lf 117659824472116) (lf 12416639129) (lf 12416639129)) (node (lf 119311441748119) (lf 1130531059751780372) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056439) (lf 8191291195521168441358) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1106053) (lf 3260675) (lf 8117504223624242528278) (lf 1106053)) (node (lf 12416589993) (lf 963882479503720524) (lf 12416589993) (lf 12416589993)) (node (lf 13624729795) (lf 13690896460) (lf 13624729795) (lf 13624729795)) (node (lf 1144037465621479638) (lf 1022425978070679588) (lf 1144037465621479638) (lf 1144037465621479638))) (node (node (lf 14026940559) (lf 3178801) (lf 6936768495413189017636) (lf 14026940559)) (node (lf 131403519221903) (lf 1835143) (lf 131403519221903) (lf 131403519221903)) (node (lf 5302214667) (lf 9371927891819419615318) (lf 5302214667) (lf 5302214667)) (node (lf 62129454227529) (lf 1130524465500487742) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1270064574753816586) (lf 3277145) (lf 7969876246530466807864) (lf 1270064574753816586)) (node (lf 134702591025301) (lf 100067235512366) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709085556881) (lf 1022420478901846028) (lf 123709085556881) (lf 123709085556881)) (node (lf 1080994217999302828) (lf 8117306059743079727116) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 8338730055520019054755) (lf 1089543) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 94905178124558541550600218) (lf 9371981916323250487348) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66526426882133) (lf 1130517865746268182) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147479) (lf 6493992585651732906004) (lf 8121147479) (lf 8121147479))))) (node (node (node (node (lf 1335429) (lf 66528440295481) (lf 7010609506107596963860) (lf 1335429)) (node (lf 6641602578041397330052) (lf 963865986829303854) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1548469) (lf 9150548930943806783542) (lf 1548469) (lf 1548469)) (node (lf 1794139) (lf 972862188551864346) (lf 1794139) (lf 1794139))) (node (node (lf 1812062219) (lf 3162383) (lf 855775192826560544) (lf 1812062219)) (node (lf 6862972516324592599178) (lf 139646903238734) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1026932878649892996) (lf 688206) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1859747) (lf 1022421580829409328) (lf 1859747) (lf 1859747))) (node (node (lf 7748434236364146507923) (lf 3244349) (lf 7969930278730879074340) (lf 7748434236364146507923)) (node (lf 132503030849709) (lf 1144046255673950320) (lf 132503030849709) (lf 132503030849709)) (node (lf 114912724082829) (lf 8486529214475047567450) (lf 114912724082829) (lf 114912724082829)) (node (lf 136905372803241) (lf 1130531063107223622) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 12684845197) (lf 3359079) (lf 8117459209618201296958) (lf 12684845197)) (node (lf 93696104730988573316399126) (lf 15033810990) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14698569875) (lf 1022420479036063758) (lf 14698569875) (lf 14698569875)) (node (lf 62129454063665) (lf 8191327223218675843084) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 303109) (lf 1040507) (lf 999881586956828694) (lf 303109)) (node (lf 127005875314855) (lf 12080701492) (lf 127005875314855) (lf 127005875314855)) (node (lf 17114325167) (lf 9372062982216054931510) (lf 17114325167) (lf 17114325167)) (node (lf 9224371956933029675162) (lf 124807186710560) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 11610988683) (lf 3326231) (lf 1044936275599491104) (lf 11610988683)) (node (lf 103915728511117) (lf 1106004) (lf 103915728511117) (lf 103915728511117)) (node (lf 1035945575462789254) (lf 1144040757645852750) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 9003056068993060733092) (lf 972878681226281016) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 10256777044238889312262) (lf 3342663) (lf 7674674293757002055728) (lf 10256777044238889312262)) (node (lf 12282405043) (lf 98967589650476) (lf 12282405043) (lf 12282405043)) (node (lf 44535523139599) (lf 17047486590) (lf 44535523139599) (lf 44535523139599)) (node (lf 1958125) (lf 1022439175968505948) (lf 1958125) (lf 1958125))) (node (node (lf 12819062927) (lf 3457393) (lf 8191327254005001420868) (lf 12819062927)) (node (lf 66524279136281) (lf 9371783757939645825076) (lf 66524279136281) (lf 66524279136281)) (node (lf 48934106587159) (lf 1022418280415428628) (lf 48934106587159) (lf 48934106587159)) (node (lf 974947) (lf 8117315068041846112270) (lf 974947) (lf 974947)))) (node (node (node (lf 139271) (lf 2089209) (lf 7674674279463350894614) (lf 139271)) (node (lf 3825541157) (lf 102259816349703) (lf 3825541157) (lf 3825541157)) (node (lf 1564849) (lf 1144037463137697850) (lf 1564849) (lf 1564849)) (node (lf 69825364451407) (lf 122052435230752) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 1140973581) (lf 3162407) (lf 1044942872669356064) (lf 1140973581)) (node (lf 34637770711055) (lf 14630469639) (lf 34637770711055) (lf 34637770711055)) (node (lf 15638012103) (lf 1117018059967332436) (lf 15638012103) (lf 15638012103)) (node (lf 9076843046387410583718) (lf 1022439173821022268) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 5973155865) (lf 3391829) (lf 8117504237917893689392) (lf 5973155865)) (node (lf 31339638464533) (lf 125355869110316) (lf 31339638464533) (lf 31339638464533)) (node (lf 62127843434513) (lf 124807724097604) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584194661) (lf 7674521151578461880332) (lf 7584194661) (lf 7584194661))) (node (node (lf 19327623184) (lf 3416479) (lf 19327623184) (lf 19327623184)) (node (lf 12416622761) (lf 1026943872423198772) (lf 12416622761) (lf 12416622761)) (node (lf 135804250415303) (lf 1022407285433204758) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056419) (lf 6789077440436839301140) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1646727) (lf 3482023) (lf 8191345243114743496726) (lf 1646727)) (node (lf 1400875) (lf 1080976068271767559) (lf 1400875) (lf 1400875)) (node (lf 1613893) (lf 1026943874033811532) (lf 1613893) (lf 1613893)) (node (lf 123710025179345) (lf 1022438072698765348) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 936845489248256140) (lf 3375413) (lf 8560081973902582349860) (lf 936845489248256140)) (node (lf 7010555477762724118670) (lf 1035953267681312868) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13758980235) (lf 8486529212276024311894) (lf 13758980235) (lf 13758980235)) (node (lf 66528037642281) (lf 1022431477776384068) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1269899) (lf 3440987) (lf 8191345261806441168952) (lf 1269899)) (node (lf 9002857885867424759972) (lf 102266258800686) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1008921229187940496) (lf 1022425976460066828) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7584211023) (lf 7231916387398939181068) (lf 7584211023) (lf 7584211023))) (node (node (lf 29140078370853) (lf 123156845395975) (lf 29140078370853) (lf 29140078370853)) (node (lf 102816351084699) (lf 136351522422836) (lf 102816351084699) (lf 102816351084699)) (node (lf 103972048106303450790821912) (lf 1130524462816133142) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8523800631) (lf 7674584206371291693076) (lf 8523800631) (lf 8523800631)))))) (node (node (node (node (node (lf 286727) (lf 16712130791) (lf 7010555462912068419604) (lf 286727)) (node (lf 88255274378863047984037892) (lf 11543085061) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9224227823600260169882) (lf 9150422830154240180278) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709622509721) (lf 124804904779802) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 1253521) (lf 3211529) (lf 936833390257373210) (lf 1253521)) (node (lf 3959775267) (lf 1144026464464650316) (lf 3959775267) (lf 3959775267)) (node (lf 55531042086981) (lf 9150611993433217990732) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101305041) (lf 1022421580158320678) (lf 15101305041) (lf 15101305041))) (node (node (lf 5570207763) (lf 3522871) (lf 7969822192339821985828) (lf 5570207763)) (node (lf 8781505959233624260750) (lf 15301640199) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535388921869) (lf 9150621006130030886998) (lf 44535388921869) (lf 44535388921869)) (node (lf 136904835916005) (lf 1130524465903140932) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 12550627467) (lf 3342685) (lf 8191237177614407335996) (lf 12550627467)) (node (lf 1499191) (lf 11677581358) (lf 1499191) (lf 1499191)) (node (lf 1728595) (lf 1022438071088152588) (lf 1728595) (lf 1728595)) (node (lf 8523735119) (lf 7674692288364302270476) (lf 8523735119) (lf 8523735119)))) (node (node (node (lf 1597575) (lf 1693419987324829752) (lf 8191237155624174780436) (lf 1597575)) (node (lf 1368103) (lf 11678031918) (lf 1368103) (lf 1368103)) (node (lf 69823216705591) (lf 1144037462869262390) (lf 69823216705591) (lf 69823216705591)) (node (lf 52232909840411) (lf 1044959918455324698) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 10403045515) (lf 3178773) (lf 855780690384781344) (lf 10403045515)) (node (lf 26941055082509) (lf 15033491540) (lf 26941055082509) (lf 26941055082509)) (node (lf 98530627489893313900199942) (lf 123159932780622) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13134568226422340206628) (lf 1022435874480783408) (lf 13134568226422340206628) (lf 13134568226422340206628))) (node (node (lf 10182981044251920580612) (lf 3547567) (lf 8191327236412815376420) (lf 10182981044251920580612)) (node (lf 11879686289) (lf 16644104312) (lf 11879686289) (lf 11879686289)) (node (lf 121510062301325) (lf 9372063002007264231514) (lf 121510062301325) (lf 121510062301325)) (node (lf 9150666052579047833768) (lf 1130524466708447312) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 14832607381) (lf 3228009) (lf 8117540274411494113342) (lf 14832607381)) (node (lf 100617327796375) (lf 126455514972206) (lf 100617327796375) (lf 100617327796375)) (node (lf 46734814781461) (lf 1022438071222370318) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507192074449) (lf 7305586271203111387150) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 1613957) (lf 2056379) (lf 6494001593950499291158) (lf 1613957)) (node (lf 6715398561535624495238) (lf 100064618512438) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12819325103) (lf 123157785198650) (lf 12819325103) (lf 12819325103)) (node (lf 51133398294605) (lf 124807723647008) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 7527046280383705464964) (lf 3178785) (lf 1044938474622779424) (lf 7527046280383705464964)) (node (lf 130304812884109) (lf 14362386518) (lf 130304812884109) (lf 130304812884109)) (node (lf 5973286983) (lf 1026938369496236116) (lf 5973286983) (lf 5973286983)) (node (lf 108203214782563847118798918) (lf 1044959920468590648) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 14429905047) (lf 3359055) (lf 8191201142220318539824) (lf 14429905047)) (node (lf 12282388643) (lf 837764094328520748) (lf 12282388643) (lf 12282388643)) (node (lf 43435743043599) (lf 131956697071716) (lf 43435743043599) (lf 43435743043599)) (node (lf 1958115) (lf 639588115048153100) (lf 1958115) (lf 1958115))) (node (node (lf 14966841495) (lf 3473779) (lf 8191345269503022563398) (lf 14966841495)) (node (lf 11511308765289750265880) (lf 1144013269854961716) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 65427317907527) (lf 1022425976996937748) (lf 65427317907527) (lf 65427317907527)) (node (lf 811059) (lf 7305739393590442262542) (lf 811059) (lf 811059)))) (node (node (node (lf 204817) (lf 2040049) (lf 8191210135125922136086) (lf 204817)) (node (lf 11342766245) (lf 1080966172666970119) (lf 11342766245) (lf 11342766245)) (node (lf 104466222612656) (lf 9372026955618059157562) (lf 104466222612656) (lf 104466222612656)) (node (lf 15101321435) (lf 792723701014855716) (lf 15101321435) (lf 15101321435))) (node (node (lf 3288473613) (lf 3375405) (lf 999913472794427424) (lf 3288473613)) (node (lf 91277957943849737030778894) (lf 126458870415367) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 15638077641) (lf 1117024657037197396) (lf 15638077641) (lf 15638077641)) (node (lf 57731273498697) (lf 936853182742134846) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 14563877013) (lf 3408215) (lf 7010609525898806263864) (lf 14563877013)) (node (lf 11363464594523139899412) (lf 131952938975276) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 101553901283135817486237712) (lf 76972457984012) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7315497005) (lf 855760899175350284) (lf 7315497005) (lf 7315497005))) (node (node (lf 2885984291) (lf 3473791) (lf 2885984291) (lf 2885984291)) (node (lf 9150418326558640242840) (lf 8855464075059188760628) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 9076798002144061571270) (lf 1022420479572934678) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9224480056518695862450) (lf 828743699054985236) (lf 9224480056518695862450) (lf 9224480056518695862450))))) (node (node (node (node (lf 548875) (lf 17114783959) (lf 8191147083631627206676) (lf 548875)) (node (lf 99517413499043) (lf 1144008872278605868) (lf 99517413499043) (lf 99517413499043)) (node (lf 173726931255340) (lf 12214452278) (lf 173726931255340) (lf 173726931255340)) (node (lf 136904298930329) (lf 1022418280818081818) (lf 136904298930329) (lf 136904298930329))) (node (node (lf 1646745) (lf 3326217) (lf 8560226083593100328986) (lf 1646745)) (node (lf 12550774955) (lf 125353251864654) (lf 12550774955) (lf 12550774955)) (node (lf 97926681115943860034904068) (lf 126457528238156) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 827491) (lf 1022435873809694758) (lf 827491) (lf 827491))) (node (node (lf 10403094675) (lf 3359035) (lf 7674692301558441803812) (lf 10403094675)) (node (lf 62125695672337) (lf 15436144742) (lf 62125695672337) (lf 62125695672337)) (node (lf 51132727140365) (lf 136353804124246) (lf 51132727140365) (lf 51132727140365)) (node (lf 132506789404841) (lf 1022431477910601798) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 14698111123) (lf 3318163) (lf 8191291220809935880252) (lf 14698111123)) (node (lf 65425170178103) (lf 8043744282121173909550) (lf 65425170178103) (lf 65425170178103)) (node (lf 5839151171) (lf 1022399588314824718) (lf 5839151171) (lf 5839151171)) (node (lf 16175194287) (lf 7969876222341210996748) (lf 16175194287) (lf 16175194287)))) (node (node (node (lf 1335443) (lf 16712114393) (lf 7674539171474529533974) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 1144009971924451374) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12819325111) (lf 9371972910223507357750) (lf 12819325111) (lf 12819325111)) (node (lf 104576584816600607743361050) (lf 124805710135328) (lf 104576584816600607743361050) (lf 104576584816600607743361050))) (node (node (lf 1155085) (lf 3293461) (lf 990888681219162144) (lf 1155085)) (node (lf 90673421238059478307651620) (lf 126450682986501) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 98531217821735768159698950) (lf 125359358771278) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 134705812644037) (lf 1022420481854636088) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 12147925139) (lf 3260741) (lf 8117360117232259432486) (lf 12147925139)) (node (lf 1466419) (lf 17046683655) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132676) (lf 15302656100) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 909411) (lf 1130531063778312272) (lf 909411) (lf 909411))) (node (node (lf 120958896783508) (lf 3441003) (lf 8560289153779092930622) (lf 120958896783508)) (node (lf 9076626847213796245654) (lf 136351119769646) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 51132995510293) (lf 81370504495124) (lf 51132995510293) (lf 51132995510293)) (node (lf 16175177905) (lf 828740400520101902) (lf 16175177905) (lf 16175177905)))) (node (node (node (lf 319495) (lf 14093884496544902398014) (lf 6789194535126662774806) (lf 319495)) (node (lf 8486322024707295297670) (lf 1080963973643681799) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 140200551833775) (lf 1080966172667183162) (lf 140200551833775) (lf 140200551833775)) (node (lf 15101305051) (lf 114355853721632) (lf 15101305051) (lf 15101305051))) (node (node (lf 81605370723237347941498886) (lf 3293473) (lf 972881979022753824) (lf 81605370723237347941498886)) (node (lf 8707709976289488486540) (lf 1026940570734198874) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7047028805) (lf 14630469716) (lf 7047028805) (lf 7047028805)) (node (lf 135805324288199) (lf 1022425979681292348) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 3825410071) (lf 3539279) (lf 8191210149419573297200) (lf 3825410071)) (node (lf 6863008549520194945170) (lf 123156845723692) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 100949364581849158054887438) (lf 131956831289446) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1859787) (lf 6051198665889813790732) (lf 1859787) (lf 1859787))) (node (node (lf 122058542629014) (lf 3408249) (lf 8560280156475442823248) (lf 122058542629014)) (node (lf 101717107974297) (lf 1116991671688134708) (lf 101717107974297) (lf 101717107974297)) (node (lf 103367511432038389123694614) (lf 1022438071625023508) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007267) (lf 7305793436785970806798) (lf 2007267) (lf 2007267)))) (node (node (node (lf 598041) (lf 3162371) (lf 8117459187627968741398) (lf 598041)) (node (lf 11879653541) (lf 12483354682) (lf 11879653541) (lf 11879653541)) (node (lf 13356277955) (lf 981896874993238092) (lf 13356277955) (lf 13356277955)) (node (lf 14967070935) (lf 855774095798157348) (lf 14967070935) (lf 14967070935))) (node (node (lf 5436219409) (lf 3440943) (lf 1044956066809085984) (lf 5436219409)) (node (lf 97318524477583) (lf 1835013) (lf 97318524477583) (lf 97318524477583)) (node (lf 5302231115) (lf 1008926177660452950) (lf 5302231115) (lf 5302231115)) (node (lf 66527500755017) (lf 972881979761164350) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 50031738707987) (lf 3178841) (lf 7674701319752812838968) (lf 50031738707987)) (node (lf 103916265447589) (lf 9371756733043346669614) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709085556937) (lf 1022413881831981068) (lf 123709085556937) (lf 123709085556937)) (node (lf 15906676941) (lf 7231862344203410636812) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013838499) (lf 8926117895) (lf 12013838499) (lf 12013838499)) (node (lf 34638576050203) (lf 8855473082258443518004) (lf 34638576050203) (lf 34638576050203)) (node (lf 9076798002144061472918) (lf 1022425977131155478) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023543) (lf 972858889278324756) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16577650871) (lf 7969822183543728963604) (lf 77978150488493595035746308)) (node (lf 125905692598437) (lf 819750793317302279) (lf 125905692598437) (lf 125905692598437)) (node (lf 12685107381) (lf 12214501430) (lf 12685107381) (lf 12685107381)) (node (lf 1117012018962432152) (lf 1022425977399590938) (lf 1117012018962432152) (lf 1117012018962432152))) (node (node (lf 1006739467) (lf 3260685) (lf 855774093314916384) (lf 1006739467)) (node (lf 11745452171) (lf 1089614) (lf 11745452171) (lf 11745452171)) (node (lf 8412634141899923931268) (lf 136353133035596) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876195) (lf 1022418282294476848) (lf 1876195) (lf 1876195))) (node (node (lf 12013723795) (lf 3506491) (lf 7969876235535350530084) (lf 12013723795)) (node (lf 11216124826914795094032) (lf 16107217008) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 100344827939109294114947084) (lf 1080987070501879898) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136904835899593) (lf 1022438074980466758) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10403094669) (lf 3424613) (lf 8560280145480326545468) (lf 10403094669)) (node (lf 93696104730989123407855638) (lf 119858445107246) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430134467) (lf 1022408384407977998) (lf 14430134467) (lf 14430134467)) (node (lf 1974385) (lf 8191291194421656813580) (lf 1974385) (lf 1974385)))) (node (node (node (lf 1089541) (lf 16711884985) (lf 828744798566613014) (lf 1089541)) (node (lf 96218610196643) (lf 12080021509) (lf 96218610196643) (lf 96218610196643)) (node (lf 1564855) (lf 131953610063926) (lf 1564855) (lf 1564855)) (node (lf 122610379350171) (lf 101161713991712) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 81000834017446539126980612) (lf 3227927) (lf 855785088431357984) (lf 81000834017446539126980612)) (node (lf 103915728511141) (lf 688133) (lf 103915728511141) (lf 103915728511141)) (node (lf 963880284776317062) (lf 1035953265466703950) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9003074085041039229124) (lf 1022425979412856888) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 10256632912558071889926) (lf 3211591) (lf 7674701309857208188966) (lf 10256632912558071889926)) (node (lf 3959873587) (lf 95669054717996) (lf 3959873587) (lf 3959873587)) (node (lf 8707854107422429315212) (lf 16107962480) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811051) (lf 1022439175700070488) (lf 811051) (lf 811051))) (node (node (lf 10403111055) (lf 3375473) (lf 8191291225207982391364) (lf 10403111055)) (node (lf 31339772813337) (lf 100067638165556) (lf 31339772813337) (lf 31339772813337)) (node (lf 12544200348022960848916) (lf 1022408384810631188) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 132506789224625) (lf 1044913185855111182) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 1368199) (lf 17114718399) (lf 8191147084731138834454) (lf 1368199)) (node (lf 3825541159) (lf 12214255623) (lf 3825541159) (lf 3825541159)) (node (lf 1564861) (lf 119859250413626) (lf 1564861) (lf 1564861)) (node (lf 1826911) (lf 124809065988128) (lf 1826911) (lf 1826911))) (node (node (lf 11745222795) (lf 3227941) (lf 936856480001851424) (lf 11745222795)) (node (lf 34637904994343) (lf 1117012563281772634) (lf 34637904994343) (lf 34637904994343)) (node (lf 13490512069) (lf 139653010145364) (lf 13490512069) (lf 13490512069)) (node (lf 9076870068535266394310) (lf 990895278759051324) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5972893717) (lf 3260753) (lf 7674737344151785357360) (lf 5972893717)) (node (lf 29140480991253) (lf 119858310889516) (lf 29140480991253) (lf 29140480991253)) (node (lf 44535523156041) (lf 136355548954736) (lf 44535523156041) (lf 44535523156041)) (node (lf 1663147) (lf 8191020978444014092300) (lf 1663147) (lf 1663147))) (node (node (lf 158331889188880) (lf 3506553) (lf 158331889188880) (lf 158331889188880)) (node (lf 16711622839) (lf 9371909858729212428340) (lf 16711622839) (lf 16711622839)) (node (lf 122610110881991) (lf 1022401787874983958) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023651) (lf 8191327224318187470862) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1187975) (lf 3293443) (lf 8191291199919214952470) (lf 1187975)) (node (lf 15637815465) (lf 123158993141767) (lf 15637815465) (lf 15637815465)) (node (lf 14161600707) (lf 8486466156383682871372) (lf 14161600707) (lf 14161600707)) (node (lf 123710025212121) (lf 1022431475628900388) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 11879456909) (lf 3211569) (lf 7010555471708161441828) (lf 11879456909)) (node (lf 96218744414351) (lf 139653010202750) (lf 96218744414351) (lf 96218744414351)) (node (lf 6107521035) (lf 1080987070233444438) (lf 6107521035) (lf 6107521035)) (node (lf 62129454227497) (lf 999903577525436478) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1270064576834265106) (lf 3342681) (lf 8117450199120411656248) (lf 1270064576834265106)) (node (lf 103915996881045) (lf 9371765740242601426990) (lf 103915996881045) (lf 103915996881045)) (node (lf 132505178579089) (lf 855760901658624012) (lf 132505178579089) (lf 132505178579089)) (node (lf 1957999) (lf 8191093036038052151308) (lf 1957999) (lf 1957999))) (node (node (lf 1351717) (lf 139646903238663) (lf 1351717) (lf 1351717)) (node (lf 94905178115550791936065562) (lf 9150666023434607001652) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 66526426865737) (lf 1022435872735952918) (lf 66526426865737) (lf 66526426865737)) (node (lf 8121147447) (lf 6789140490831622602772) (lf 8121147447) (lf 8121147447))))) (node (node (node (node (lf 1597573) (lf 66527500640313) (lf 8191201126827155750932) (lf 1597573)) (node (lf 8412490009117514285188) (lf 981880385338818606) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1548461) (lf 117659958689846) (lf 1548461) (lf 1548461)) (node (lf 52233044189259) (lf 1022435873004388378) (lf 52233044189259) (lf 52233044189259))) (node (node (lf 9597722763) (lf 3211535) (lf 891803990382395424) (lf 9597722763)) (node (lf 1417261) (lf 117656804573268) (lf 1417261) (lf 1417261)) (node (lf 1630279) (lf 123159664312398) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 1022424879364341808) (lf 1876069) (lf 1876069))) (node (node (lf 1220629) (lf 3277117) (lf 8117504231320823922724) (lf 1220629)) (node (lf 11879702697) (lf 1144046255204073479) (lf 11879702697) (lf 11879702697)) (node (lf 112713566560397) (lf 125358956118106) (lf 112713566560397) (lf 112713566560397)) (node (lf 9150666052579048063176) (lf 972891875365814352) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 14832328845) (lf 3408231) (lf 7969930293024530235454) (lf 14832328845)) (node (lf 101717107957911) (lf 1144037462332391470) (lf 101717107957911) (lf 101717107957911)) (node (lf 981902380672499858) (lf 1022424877082640398) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13577312605488510992464) (lf 8191345237617185357836) (lf 13577312605488510992464) (lf 13577312605488510992464)))) (node (node (node (lf 565253) (lf 1007707) (lf 1044917583901622294) (lf 565253)) (node (lf 100617059360931) (lf 1144013269854748677) (lf 100617059360931) (lf 100617059360931)) (node (lf 2089151) (lf 139650191573046) (lf 2089151) (lf 2089151)) (node (lf 9224371956933029609626) (lf 104460248924192) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 13758472331) (lf 3162395) (lf 855787287454646304) (lf 13758472331)) (node (lf 130304812916909) (lf 139646903238740) (lf 130304812916909) (lf 130304812916909)) (node (lf 1035945575395639430) (lf 16107044942) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9003074083391570215076) (lf 1022435875017654328) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 12282175639) (lf 3375437) (lf 8117396151526836600880) (lf 12282175639)) (node (lf 12550840499) (lf 9371756731943835041836) (lf 12550840499) (lf 12550840499)) (node (lf 52232238784583) (lf 8855473108646722584676) (lf 52232238784583) (lf 52232238784583)) (node (lf 1941731) (lf 1044959922884509788) (lf 1941731) (lf 1941731))) (node (node (lf 14966546575) (lf 3482023) (lf 8191345268403510935620) (lf 14966546575)) (node (lf 66524279119897) (lf 1008918478797242420) (lf 66524279119897) (lf 66524279119897)) (node (lf 52232775721031) (lf 1022420479438716948) (lf 52232775721031) (lf 52232775721031)) (node (lf 974931) (lf 7010555459613533536270) (lf 974931) (lf 974931)))) (node (node (node (lf 204807) (lf 17114734817) (lf 8191183113528157863958) (lf 204807)) (node (lf 7046766629) (lf 102263641767994) (lf 7046766629) (lf 7046766629)) (node (lf 12685090993) (lf 125356808634426) (lf 12685090993) (lf 12685090993)) (node (lf 69825364418639) (lf 124809468690464) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 2214731791) (lf 3211559) (lf 936857579513495584) (lf 2214731791)) (node (lf 91277957943850287122169894) (lf 14630838362) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027399365) (lf 15301640276) (lf 14027399365) (lf 14027399365)) (node (lf 9076870067985174806694) (lf 1044959920737026108) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10268893333) (lf 3424597) (lf 8560226095687728234544) (lf 10268893333)) (node (lf 33538661720085) (lf 8855473077860397006892) (lf 33538661720085) (lf 33538661720085)) (node (lf 62127843418185) (lf 1022395190134030348) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584194637) (lf 8191029985643268849676) (lf 7584194637) (lf 7584194637))) (node (node (lf 158331889188880) (lf 3359103) (lf 158331889188880) (lf 158331889188880)) (node (lf 12416622745) (lf 1080987067951743028) (lf 12416622745) (lf 12416622745)) (node (lf 119311441649815) (lf 1022408384944848918) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056371) (lf 7674521155976508391444) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1187973) (lf 3514795) (lf 8560280124589605617686) (lf 1187973)) (node (lf 3154485291) (lf 13690830853) (lf 3154485291) (lf 3154485291)) (node (lf 55530236715075) (lf 15034056780) (lf 55530236715075) (lf 55530236715075)) (node (lf 15101321433) (lf 1044959919126413348) (lf 15101321433) (lf 15101321433))) (node (node (lf 1204243) (lf 3424565) (lf 6936804524210208047140) (lf 1204243)) (node (lf 8781505959783715651750) (lf 1080989262411497479) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698504387) (lf 8855464093750886432854) (lf 14698504387) (lf 14698504387)) (node (lf 108807751456828358694338600) (lf 972885278296047684) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1532059) (lf 3473755) (lf 8560280143281303289912) (lf 1532059)) (node (lf 9002857885867424759956) (lf 9371783754641110941742) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1080978823225868432) (lf 1022431474018287628) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 7584210991) (lf 7674638245168773726220) (lf 7584210991) (lf 7584210991))) (node (node (lf 55528357437477) (lf 1026915279751708679) (lf 55528357437477) (lf 55528357437477)) (node (lf 9224227824150620029098) (lf 9372062981116543303732) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12691900403601495359512) (lf 1022439171270885398) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 7986798679) (lf 8117306064141126238228) (lf 7986798679) (lf 7986798679)))))))
set_option maxRecDepth 524288 in
private def p37279 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd3c3f3532d90820a1421283f0a657010c022833f082e0e0a4ccc999137e2402994c041008a0c7414582cca64f265c4e988e8a64b094c74a5311a62201ca991c2eb05e6101a990c073262202ea98fc3d7086e0eaa4d0c78d0db125264d089d312914c764df8998a63723340ef48899396222403948d192b2076449288d0a5cf15ac9738072a5d701cc975820485db0bb412453198bae177c0e9531792de22ce4ec88b28c1f183c04949c393ba270c3e5488b911601ca98ac1d925ff4bfc45b5223a626049c4b888a993b622a2449c89324460c62989c4cd0c014c4697b8886a61f232c0f0530d820204e265ad30d196a196467d530d8cb6197464f530b9a36329c32f8ceea613346463f864719a949360eb924d11254c1e2158b7ca5e330249788c3ea60b0ccc19b8bb6920b274c48249c593a627143e54973939625ca981c8c7113b276444e530183b225cc97fc9cb11954bf62128c3ea4f31ffc2e592790d8d4bee32c8cc4a5f3191c64c495392a64bde4ed8892994b4bdc32d8ca4a5ef33cc32f8caca5eb0e4492c52f3884e4bc62148b74a5df11f42d84ca18cb6197465052ed92b616ca467c8fb03c2263c46752eb91aa221a445c88b024e26d445652e98c024956039925512e94b9e44489cb12a94b96029830691af272c46b52e381ea024a970c64719bd4b7e0b48092994b197465252dd8f1e0c0a96dc59508ee12da96cc25b04094b5e96186410eb216742cd829125ab0a3401a51f982fe47e2969c34d06964a4248cc919124e260a968c841084e4a9a4b4c9d312d14b3e3bd865b0ff62602966c0fb012549be4938918934726fc4d1484d9082109c93747c1907a21343e083f0a5971e8418482fea5931d0439e84510e414b1e20a818b2561251e4f08946a4f71a4493d52c58ff21e0442552c38e9e1f8432052c1894a1b1a94ac847068a10bc20351dd89c6024a8edc84723b610148ee834b069a4a5245fc9d9117d4afe46692bda4aa01ca8edc8470eae0a6414d91da9213272c48452af882a4aba95dc415257305fc958490d931e243295bc58d0b994ad63bd884a936326c439d5293908e1f941a5834d2526190a959c5590f454ac642382950862100a957c17f0c294a7694e8968a5571dcc95552ad851e1064955c0c5059d25e64f0897890a320f442852a98f0e2142953c7fd109d495e039925707914a961da830908cd1856423834508861002308c611011e1852951c8470896216a950c847032a4a2a2f7c817028e0eca2f4c5ef0fb217a294fc789107a1ff4215884ca53b274c4f2529b907a1fe43c0884c8d971a44365529984da099c35c49ab8d321a741244981a3c6212a441c88313561cea43fc87f13014a5e4ee897aa52b1404949c4ff00694a4627e84f900694a3e42585818b0225ea940d28113c94a3634d869d00694a2e2ca866f0c854a263fd865f1095250e4df8942a50f277c4db52858b16191c31552838ef6244641e884c90fb1a5c3b8922890f7205c0a383ac8a8f1a44488891510f621f4476899f13620b9c2a386ca91e71f942f845478a8e1cea440c88111e54a064e989a0a4ff0a1416f527d84fe0c2c16f51e1a3c21cea93dc4a50d9549e64d189bf12d5498e429926305bd49de39d897f137e26c293ac329059549ce20f82caa4e30314168526f866e0fc2936c285066e0fe2935c5890b9549a62ca88170cde051c2f8484b907a212a933c7c707e2102423348f1937e23c2932c83d050a10a4173885324c723c44df89e6a4c3091c3c9824aa4bf0434099525d80ae091c3c99214a4b7202c1eb883aa4b30f1c0399257921649564da888aa4a711bc25c4385808a099c0f5822086f70dec3e98384a4a3054c081812503b6493e454924d93b623220bcc5950c7905de0bc800b02ed492e07281d6a493044c08887e6a48f0cfc1ff5245867a0eb28ebc81523ad490e26c857ea48317442ec87e6a47f48fc8528265216548fe1308263217948f602181650125488636884dd244148ee34c86d30eb148e60f5821f043a1fb41bf523783d6087a917c059245d48d602b828b051a0922919d0cb09924352918c26904ce0b2a916d22d21ba132c874522f88ea12da916c4d3099e435a915c4d709b214ba914c847051e1d62910c0572441489e02b826b0125489627d8758a447276c47b5221849600cc25d521f89b2160a90ec67f24371ecc2c2521980b21374049521788b6119485349ad89ce20d43d987268f871f1c3e187c10e761b244d689dd133d23564ed88d4a42b099c02b81eb0495484e176805704d20932000c00f0006000403984a7110a24d64ec8934a42315bc049520f89ce024a906c195241710cc8fd5209810e184a903c9450e7621fc4d9418f831e064c01a52058b2a211432184ff0971243e4f0890ea40720f419b87fd07f247b44265201827e074a8ffc5c50a95160643d89e28af715ec0458580a3fb051c0ea51d9a3b2190a8fdc84723f30a3c2098402a3cf1a3c3b291e6a3ef051c2f546b78d2e1ada8fac8b7139622828f9c84509f619028f8c147039d47be2488034a3db278c8f5c9dd122147a619983f0a3cf080c35451e5907a1e2413f884d23c71cec4f191e193ba26b24efc9e113bd477e43f89e8a3bb19043f28404a3b719048ecc59b0b3a00d28ebc6990f26091436f51d588ea12fa390c81110b51c7e38f80910e41) (ReplayFast.packedGroup 6 0x4ebe3b980c50a694eb64938954a757277c315873110954ea698e86a4a74f1b8424f86d6a7371b5c36e873d0f264a649cd8246a74b1b842f98820a7471e4c36b53a183de08729cfc18b082a476a9cec0f506054e6e0f586b8a73311bc25b5397890e16c42899395928625829c9c0c301254e463c8880d0dbe1b5c1368728a71f09b4123538da52e18aa9c5c489126601ca9c4c9dd270f20849c2c99113994e0e3b784930d6d4e064e189e2a6ff121c960537d8aaa152a9bdc2790e454de63728822a6ef0a3c2025375882e10129b9c9cf10494dc618183050526092a9b7c5cb12d225f29b6c8fb110d4dae14a83fea6d3221c47d8316a6cf1b9493ec76324f94b0632392c1134d4d9610d837ca6c7278c94b89a6a6c31fac1bf535f86420c7c049535d86660fe29adc6a5267b16c4991c96313354c8619989c4a61b193431d52d984ee1c8a96bc58b259f13cc3154325864e0c9404952c18b624a9e4af897ca50b221c47d8318a4fb121c3525279850a0fe2938c2770e4d49b64b485caa4cf09fc4d7526588de12ea931c5f51041269e27889a6a473210493345478f16151a90ec0392641481642292d6a40720f49675201907a498a8f4c69124f1476642291d893c3011491c49dd8ffe4b024edc78924c92766272921c93a7016490249d1884e480a4a6c69112990f6e40b83da9397211c99149c9908247a24e3c04d261927063b6933c85db015c17649bf807a4b624dec77f24f926d63b992709367109493649b1907a4a9a4d3c83f2509267621b920087eb21041fa46a58d1e1a92092c03b02491b1e34886c6841700f41054207807a081a104c03d0411081601e8204891700fc2454489807e1222246c03f091902de01c80b6817300e405c40b3807202ca05ac039016902ee01c80ba8277013409d4139809a04e209ec04d027904de0268136825300ec09440cb8096032a067c04b019d033602580cc81a7012c06940d180960342118c04f046108ce0278232845f013c1174235809e08d2095c03b0255123e01f848e841b00f410641278076049a254c051095112ae02884aa894f014425344af80a212ba256c0510959213e41e884e8d931a44364495d93ba25724cac9dd132924a64f08928911b2784446499193c226724b2c9e112c921d64da8874925f26d449748d9936a236244bc9b5112d228e4da88a292af26d44ab4873939621ca49cc9cb134d23864e588e0916f272c45b48ab939622aa493c9cb1271241e493890688db2644236496d932225b24b1c99112c525164c88944935f26fc4d849a9937e26f24cbc9d313a123fe4e988fe92bf274c4af498793a6265a492c925130d24ce492893292ef24944bb4959924a256249ec9251279263e4c789a89243263c49048fb931e23ea471c98f11c5236e4c788da90e3276c438492d93b624b248dc9db123523064ed88c090df2764437498993b22622491c9d9124523764ec88dc8f9727243e5492b938e1f2a494c9c10f951cee4d9873a911f26bc39d446d925611b2446c92908d901ce4478072910f22340394885910e01ca43cc88500e5005e43c801690eb21d400b487790ee005a439c873002d21c64388016a6b3121c3b18519015e0b440fb86a892f7278c4ee897b0c614aa641e92a887e321041f843f990820fe21f9c84107e50fde42083f690a720f44294631907e18c2315c83f0c5518b641f862c8c5f20fc31746a78d1e1a9a354c68f0d514d4602c935093431a644d052ad8ee64ab299bc76b266d4b6e02c92daa3f3211c8fc525d84ce4972930c05724c14a6634b9298a4bf010c92f525380b2494a944c78725114a2e422928a82f321140bc5247908e491a91bc267246d48861369220935b09e44d6424780ae091a124c0570491092e02b824a849f015c12744bb80b212ea25fc059097d12e602c84b8896f016425b44bd80b212f28eac05923a9216e421885a8e43210c390424d80ae093210fc045043d18fe422863e8c7b211431e4407908e101a321c8450c8518ee422863a8c83211432041f58d3a07d223dc69b08f5036602980d88dbf1a6436f414980aa0522063c041018d04ce02181328d731a5c35c46bd8d2e1af236ec6990db91b6e34c86da8db31a6436c46d78d321b5a10ec045043908960228224844301141104223808a088a24bc047092d125602384948937011c24d4499808e126224ec04709390ffe42383fe8803211c2004403908e100a202c84708091aee34b86ba8d7f1a5c35f5345808a4d12994c76d26514b0e42292c29357015c4d5486f90de005a9abc0ab0eb14d5603981251152221a23bc4bb0d3611dc3f345998b2e166401a53538ea24d4a911c157007e488a9a9c74f015a4a328efc1b5035e0284063494d8f021b222a8c83d0f0e154442991df12994d4623a84b8a66b1a641229334a69f20fc4208c56a69b1d9410182aea69720fc41e8d28a69301642f451f78ff21fec68443db8cd247da1ecc3db07b14d1e659865f19f1183e659865d1a311836306860e87b30f64049534580f60094110534380aa015c1d9534187c20dea99fc6910f0a200499f531f90164c7a99fc22d0d914cf619482d2a677055492c533986c20abc480c90111d726fc47553378082011c2b98538a3d30a148f453358e1a201c4d05333844e0c2416f494b937e252a998c65b1095488e2d69222a65f)) (q (ReplayFast.packedGroup 6 0x3d407c80fb092e3ec47b390a70d3e1acc16c909703ca2e56153823128ee081a387c4c1098e432c26690c908de12dc023805909a2433426a90d50aae390472191dd0afe09cc13b85030a4a146c2919097214e3d9c3ac81e5054e17947d880a901b20a4c367c14500691796035807105b2025c11880b725ee237a0c9c4c72196135486a86cf0d9a130426890cd099a432423785e510b61b4484e86c121a6011c02c855700d601c425b870f01ea03e407d8fb1060a3d9c853809705b22e145cf865d01962e540e881451142064c01a88e103c608c2387d1dd0e1e160a2f2c5e5096d51fe45a947d9152049aa3cc4b90e0a15fa2abc557219e133486484c7219611bc26890cd09aa4354037806b00e2130424a84990a06149434f86b3096e12e47b390970b761b04368909d03ca51e47f4815f02ca40e485b83910466237c47192f7117604ec00580b4a8f3155c86784c72196135486a84c1099a432423784b90da242740f284d1219a12dc2dd852121a201bc2d5947906ba42dc0b0947ba072040409388a71166271aa3cc06f00e20824a3a812aa8ef2374469547591b622baa39c39103ca08caa38c06f00ca018c459886f027607941c3824b2139499623792650e0e1262a2fc09728bd51be97b889ea8db3fa4037806b0a0614947b38097024e507405a45578aae1304a3690cd28de432426784c321aa432c25e9471010e51cc3448582a8e715cc3868610a8e3021ca38546f8aae51b48668087098251bca38c6890af951bea37803302c640e40b38fe9020205a485b808d00de1244a388895115604941a8835d0442425aa38c1670aae51b486685251ece51bc2488503006613049cc90cb02c640e47f4810102d242dc046806f00d602d405d809701320a7c7d89085043e06fc84b90d306ba1724a11c125284604e2a37c4c10aae4e64919946d219a058c81c81671fd204040b490b700de01ac03884950a0614947b384990d3e1acc84b835d024a22b444b88d9016a0034104546d8982131426590cb273243222abc0870982181c2ab857d219a131426590cb219251ae23784948aaf51ac86485bb02c640e40b38fe9020205a485b806f00e213042ab90cd098a134c86590d508de494c24c86d10d3e1acc84e9097072207941ae813b0412236c45d4557a8d64324303816902c6021c04684c10a36148c2c187b3246617742eb846f24a612642ab878d0db251b40f88079010202343e986b928de091c1a4833d006a0a4410e546f80f20204046828b052e08741a18034a8db07c41d6824705ee074aa35c607010e130426784cb21aa4334a34c7b30b05519e035807105560c42a32d0cd09964322a30c09700d6517e0669461113d230e41987268f4f04240ba8139116e230a2abc4c11c82390c2c1857d0ed61d643d3878d097248ca08dc4c11c82390c262855709a2134c86590cf21aa0164929846f096e1b3c2dd85d30bbe175c81c90d30a8a3ec4a3287e728be046c0e75463a8c222d208dc04700de01ac053811b01b200d404380f301e20d040f790a71ece425c15380b7112a22dc4e381331fd1517e7218e41098a432c26890cf098211bc25b85d309a6435492986cf28ca1f9c2ef90390b761b343688059008e01bc03882d528c64214053811b006a078c149945f05fe238c07982771176024c4e381671fd151963578498a8c7131486584d1219e130423784b70bae177c0b681cea8c34bdc05a545f8982131426990cb21aa494c36086d104624272a2ec099016605d445f88908f83277c48787c0a8b71f8c3eb83aea8b31ef43e39457922247b41f8545584de0882a29c271043d514640583aaa89f22dc09c51dd808e4772a26c6b30939512e04f80c6a89325744e75447932e208a4ebc96d13ad51162c68589199d510e49489cca883038406f90aca87f0274066543d81da038c7d64569807600fc01e8ffa8ac7158c0358568a877134479654399e263a3c3628f388e07221c4c78702a86f194c34554358b3217aaa19c7e50bd550c614282e2a4cb135c932542f932e2792a16c1e5040950ae15c821ea853374c1af8e7ea84f127c2e75425824a508e45488b4a8431e24429541f84be4af2222c345088a10029fbc76327ed507644b88aca83713c428c54198fe2213aa0bc24507655056074856d12a602daa09c331072d4d861e89360a8230d143f352018f124802a07c345085e0ffaa06c2030d4d502e19889c4a8131ce41fc54078d1e27129b0c33d26c14ef620993bca80b103c4908876a8071fcc4e25401867a0f441be53ff85160b3a9fec7ed0fcd4fee1458758a7f3080c1b053f7890e1aa220bc41727c54fd647c890907914d963f69364a7e7204c3f353f18ede4fbe3f686b6a7db1cd431553eb813e00d29f0c795087910c621893e0a7d317d42e653e784361ae29f2d281267d4f8e19f8400a4cf1e2c93353e1852a4ed29efc99710494f76062877327b70a2c18d82cea7b3134c9ebc0ed27ab4afc0eb53d38122023430d53d18eae0b3a9e7c72f10954f3619f837ea6ef10649bb53cb88ba216a21ec43d10b54f264548884a78f086c3b886bea78b021c30d53c389f64eba9e0c18b27754efe141833307ed4ef614783fea77713ec328864086a7257c4cb89c50b660d4c41253b9851e4ed29dbc20f05954c3627d930ca76b104492353b388e612529d8c43126d5) (q (ReplayFast.packedGroup 6 0x1947f4837921aa48cc26984cf00b24334864846f0932125435a85030a4212dc2ee85d30fce07bc0378fb1005200d405381ac80df01ac04b94630326433c03785bb0bbe271c81c4379802a425c0228193219e155c260827306f24324a26847f004e11bc357809286f301940c990cf1066130c8658fe90326433c2ab84c10c2e186c5ca837888ff1acc24c40298052008c07a80d901264e6492987930476177436c43a58202049a1bcc193219e01bc2dd85df28f501c60f7822080cb0e9400a9097015e064c86785570982390472180652192133c26184cb21aa432c866807108fe04cc1bc836d06ee1f9c0d885d30d06184a23fc273005e49241bc86b1044101c641685dd0c2d019600a90970326433c2ab84c11c82390c03290bf06ee04cc01884990d661ad491992490bba4e62032c3a5002a425c05785570982102403290b706e604cc0d8803109321254359852121aa134c8664065874a421404c806b055602cc44c88fb112a242400a90970aae01bc038946706320b5403283c9078e0d441c3925f026640e40178391213a099c12340658f2e130440c8064874b005484b83090aae043c099819906e6119a032c6fb21aa09cc3598728802b0e9486484831fd20a9c03590d1074a43242b182a7002a120c7f4857904da42740f2855700ca018c03888951122235c4df820706a211fc09980ff021e21bc04c9084a1a302cc05d80990a2242140cd90d0874b158c153801509063fa42bc826d213a079413c83090aae01ac03883a5006204cc1a8820511ae22540598099210a066423343a580d601c426083a48af3010c2ab84c12432024c86580570986427486481e50af1120e2b18015054e064c867855700de01ac2608483001a00440f285e50166427444a805704da22ac8ee812521920d745ca90b71072186a241c563002a0a9c0c990cf0aae130424188c306ba42dc13c88390c362e54864857923b92e560c990cf099616bc866868321a1230e037806b00e2081446d88af11321b36092800b016515e603580710982014c0138fb10932025c34f94848907047c2b18015054e155c26085790906432c26284c3219a43248ee805500a6009c81c8fb1092a0404a3645e580de01ac00680110d99120e00a85630aae0164153857923ba43242608093003e064c867806f00d601c446188ad024e04ac005810102060d441ae80b32072421485b88950bbe20e41f388d709760e8c10381b70d82427424185e51f61230e0358071112e236405d8483040d15e6037807104da09e484e90b703ca0d7409594750409158e91990d5099e432423784d3219a07dc0c990cf0aae130424c84950ede083635c87e903c71a2430d401583ee064c86785570982005486a923309a6133c86690c908de126424a876f0aea1ae43f4861a802b00547f485632192132c86680f51f62025c26190cb01120a9c0c990cf0aae01ac26081e3090602dc44a88991122235c47d88c3002204044df903906ba177c85b88390c2d078e2b190c90996433407a8fb1012e522400a8fe90ac6432426590cd01ea3ec426190cb01120a9c0c990cf0aae01c426081e5213a1b440f1820d06ba42dc41c861b0af21c9a0f1c09700d6520a00ac5632192132c86680f51f62025c153806b290602242b190c90996433407a8fb1002a004407f82a70aae26fc1a88132802b025c26190cb054e01ac03880b3112a226444888d711f6230c103820d03c600540f28351213a1b442ab84c10266497c0189039097616eca3848c38986432c035806500c601c4260869f08fe21bc0f181e5213a1b44124872305aa1e5c1894563854e01ac03884c10ac6003404b8fb101ea433426290cb08de0e9624c84950d3e140c10388d7112a02ea1cfc3a5073e1f9a2b1c5630326433c2ab84c10932127423786afa196131486685751729158e04482a70326433c035807109821a7c3578503016e225444d88d712b2081c0f2909d289e15d486684c50236158c86587970da2230a357c4c1092a11bc86586af098a3ec407a90cc8d5f130434f849508de432c2398469006600c43578089015e0c240c990cf0aae01ac7208e43019203f4a3c90392912079484e948b0cfa15e48698549291a185c39385bb0bc21b043f384af074e249c12388a105aa033aa46c605105a05241d387e6a917184c30d85e10e0e1f9c1d3824aa9130a9c03580712909521e46d8898a90b081ca41c8d7290322540595479826a0c2405780c901fa064c867944f28ef19f40e9544f8326433c2ab84c1172b20cc30d46cd81665074093419389a24334a3b80f51f622e5426890cd28ee03e47b380f51f62025c07d90a70112064c81c84cd2192131c865846f09aa4354037806b0982390472185030a36148c25b84b90b761b0436686d10eb24274a3c85e5016e0044a278894a8f30a7c15390970d6607b410f5477832640e426690c9098e432c237805909aa43542ab806f00e213048ee826d04e609e484e9097216e07941c884b7097216ec360823311c622ec09e4b9589aa435426690c9098e432c23784c1092e1acc84b869f09a2433403884b928f21b0436880f901f642747b390a703ca0b645ca498d8206049a0c9c4c72196133486484c10326494a387c8a31319064e26084d1219a131c86584cd219211bc26a90d500e21b0436686d1213a064c3d9870f0aea) (ReplayFast.packedGroup 6 0x16fc64d55278d2e1a646738cdd99ba1b8c671531782724c5c2fd4bf78dc62fdaa92c6e517dd548e44e80caaa43039404c951fa49a02caa7dc5090b5231ca698c6970d3a53ea696cec3103e3cca695cd2d1a561bcc6984d2d8dca1ba4696551d921e23f2a8dce0f1c120d746d655198d46391aa8bc14d0271545649788b8aa2701440268dee999303ac9424cc78d2e1a6466486e5198d54463eb87e10d321a6c25c85ecaa1f1a5c34e827304414d6e3b1848726b5543672385ad1cad542e34b869b0931542634c869b0bae12eaa83c2d91059541697b80b28a43148426f8496aa070e446ec54f9808653e2a80c7d70fc61a6434e83ad075e113412454ff9cfe374c1ae8ec695d71a5c34c807d00f61c8a573c6970d322b8c57386e315d51ad607c86b4a9fb03e42be54fb84e2088279bce391c560d746d84f199e323cdc2e28dfea9f3043c050928ca9ef139c3db94f581f6160aa79c77b0fe22442865c7ed2195495692a85faa9e31cf43a28302a9df07cc1a754ed870a0d2ca75c7710d6d53a60b185df0291539e2088614a9cb058c2ef94e389b6185a580c81f0d462c02a70c46f0931537e497897483bf077c46494dd91520492a6dc3c729b3242498754d784d6092a92fc15f24bd0d2e0f5821c85330d2c14c83fea71f1b7c9c786d6a9ab1afc13986b6a9a74a840a454d18ede124435f54cf8ee60b42a66c0f701f614caa65c82b10621f9aa64c7b908cd075602a805303a9531e0ca94c5a5265312326c4fb0c9a18faa62c19523b2101a949c7e5252547663ab829905364762a61c58d0c614f7e9ef89e4a91f121ca4754c18ffa24428eed1dd139952fe45188c4a97b273441249dd8d222772a5dc66d10b54e263be86910dd24e22949c6430a024a4a998c7fb266118e631c91daa9731554370879ea96f4a840ca8757080d52d63798820a96706542005411908e5042a58d26f13d62442a57c7ed043652b620d837ca95719940bc54a9a89a1a9aa52c66526190c4e05994a50625529e07383110166529697b88f6a947513441054a192221ccc1f845a391fe265c4e283630b462092a4fc823293b265c4dd549b90261b5aa4cc20312564c743535497935e24aaa4ad42f1221524e98e897ea923523428c548f8d4a144ca46c9451335522e1398224a9130cc44945117a23216ac88b54858e0e20eaa3dc33d0fcd51e614183f0a8ef1b84a38c3090f4151b60f58246a1931dec3f886f321922442a33c7db06f94f9e9f389e6a8cb086c3b882caa8c726544dc5447a88e2792a30c6f30d4e5134411544f8de61a92a26c995139d4ea69d489d4a8970d0c097837ea7f71b8c35253e793521e82919c7d9107547764ef884aa1a74a1c42550d18b2a4eea865c77127cd4326943879ea17f4cfc11689a5120e0e7284ec0df03ad04660a481178232045c3f3509785260904842c79305fd40e650d88788a731cf43a585328a6314e43a1853091a303b446885649fd30d2c14c84049f6304941e08f67921a22ba2bcc4c308d6049c2bc8488972b1b141184aa181da4c3a544c0e50072054c09588ad112e4af400180b4945b058413583a307cd286e4598136942f0dcc0994529907213a439286bf107214a43b4872493b31fb435f48bd927a22f2479c051009a41c244cc79110b520b644388fb06251c4e5168a1b084e285a385c4891266226a2c2c0fb0b091ad629385848d6703e42c146b1826e004411746af8ca24f0a306c73d0e9614d22eec77327f515e649988b08ac71b8c6834557812202242c1452990721c9a28ec4c911110ec619e94508753205c0a388f30bdd0de640a8793048a1b62106c7430eae0b2a0f1c3dd08cd064e28e85290eb1046e1d887db0751009e0ab81010b8a04ea00ac4c1002a429c01380fb219a131426590cb219211bc24a8503002a429c01380fb219a132c86480f71ece03cc7d8809702365182013c015214e130401390c9099e132c86a90cd0f6e160c01390c9099643340c98689219d01be544865d154100a63448584804f00548538557008e009c86684c509a6432c86a82772431009e0238015214e155c260802704ee024c02b909d0982064c86780552072155c01486130c36202441c90b700ae01541da839107622932014c05300aa51da013c047002a429c0c990cf0aae1304919805908de024c13780270a46083424c4027898251aa00ac06f2196131486680151ece130c864852501f200a40c990cf13b2078c03790cb098a433400a8f670986432429280f9005201040c990cf0aae130424e84950c26185c01387190c19078e03790cb098a433400a8f670986432429280f90052064c867855709820de402a91dd093a1c640f143798982064c86780151ece00a403790cb0986432426290cd0a4a0de42ab81e286f320b49d985f080df01bc2608379219a132c92990c88907268c49543798aae064c86784c103c600547b38029032620cc867406f802a3d9c01480410326433c2ab84c100de185c93287132192486426580f9219901be00a8f6700de00a426085570326433c02085d70bbe12d41bc92190e16126486484cb0d1243321bcc0f103a501be01480410326433c2ab84c10c36184c3838713096a486424c80f928c90196078944a8053130486a923309a6133c86690c90a4a51aa00ac193219e155c2608e411c8602bc00a9097008a)))) (q (q (ReplayFast.packedGroup 6 0x50aaa20c0e3288150f6077943ca7bb107c9ee494d8ff225324e3c14b138d0bb613482ec936721044d9552381c20c5ca9188f4a8db099ca3642eb81e60baaa70c4d729c154c60789530a9631384a854899901a22629e3c7ed278d4b5626c9350a4bb07ac92e525389ae494a91bc045246d4b4e21394b110994816141842707e1478e34891e325350d0e1a1960c8bbb4a4496981830809147e2ee851f05990616062869709f6481429b8759030a062424892d4a7ff0c749ff47158e2a4e0ab22c7ed043626d4a688291051a00d41a1812f0705590e27d86510c7d5906adf86d6923324641fb54af867a0f2ca57563f87720e52b1ec8150dbd58ee3398898ac7313a430d52df84ea4b7ab1bc7930db558d601680c6ac6709bc10e49039386240c1ca5631892a57ac24c562f89a203bc43c562d89ca185a25ec4d9097958ae048808b057250ac01580c6ac53204c36e5627809a05444445625843a4fbc10f56238fd21ae29abc0f301b20bac9ab40cf801e033ab10c29705f64d5ab0fc6050bd15876132815d1111586e91b834b0fda4e0a461d24d2bd917962f288c2ac330d74095561788760bf2b0ac6450361584e2d7924eac2320242f8560f81ea0362af9c0f92be5483e13b920eac1b0d0401a457d81ea15f2a6fd4df091148a69bb92292c17061c0c1928cac1313bc28954ad867a52b2b03c69b0d321f843eb85e7060b136425c42fd860a1d3417e42e38efe0b8ab02c70706f1327e3398c9ea397202c8e5560393d62142b00c345085e4ef2affc34526d54fee3ae93faabfb1654336863aabf70f2c92255f98fa60eb29c4c7ff0bea4e228e5c3d70759471614289d09faf3f5c8e58541238947a637291e89917040464543a582960e92afbd2bd12ea17faafad2f72b7557ce29280c6abe30f14a3f8136abdf143caf6c09701ba02d2af5c76f0d71129e29f84a6abd3079411755e7807e132c95e55e58046006c0b384e50125578e92680b4abc3136c0495599813a5662aefc03901da56960a695a4abbb01449ea55db8a0602d2aecc7970af5575e04c95bc85a70d741e442c985921d1416955d58d06186aae9c13b2a2b22f4255547d8b5a11ac0139515091917f62fe947d12e1537ea6f85faaba305a441c83e6ab9f1b44ae6c4dd0971572e2979308ab93138c24c55c789b212daae2c21d29d60882ae1c169107213a430b55c189ba12da9fec33d27f956fe23784d709291c3e27086128cc3038c2a28621019a1c3c33055bd81d2142c05a55bb813202d2253c4c5094d4c560a69315027156e613c8092ab6f053c1328137078e51fe48688ba9917052ca3f8c8aab6b037406655b3915256baad8c4db096d56be46481e0ab5b09cc90c451d80a21472ad5c1ef069d56a6262853f0ac91b3697b86cc9ecf3d9c09555a78a2202d2ad2c04d27a9568e4e1899f0d95486e028846b27152636273868724350dd613c872486d304cc1b483750fcd02960a9898c8147028c0528758ab4313940b185db0c25567e01d81e11192232c4548889000a049aacec545019911fe271847eab370b74065434b84ce0d2aaccc5410199222e01d888aab2f11ac36284a8ab2b025c28580b680531394014559388e6126a97cd2f91a51564608185798b5e15e2a43c5c5027102e605c94872859563e081835d02495636046808f0da21c9aac5c4dd0da24d42ac4c90d0781561e4718232ab0b05340849315026d560e01680d8a413022c904558184a60794104557f81d64f52175c0a905d60362927c1d9249e049a9ccc4d7273155f641b8610a41f03ec907557b85de092401580d8aaf3027406555778b8a380aabac6a7132b26544cf55738d463342918d23105da0eb4125557182b20f0aab7c0a7251955963a89564aadb0f4469852f580aa015ca2d4deb9df235e47598e871bd6099401c80e502b24bd2ab5c055022a55a60be928caa9355247358eaf06be36f2ab3c0df1b451ad626086b52a815596168954b059d558e3ce8e50aac336c40ab8e56aabf1ba466c55458a1603a405d5527833e381a648c35b02aa0492646c14b1917040409b4be78d322f9ca93848719222fa63718c8c97cf1bcc3728c8b090e33825f2c6970d322f945f486e917cd5506aa08f0d09963cb2992d545264a39faaaec35f2859556e3da871eaab3056c0a98dccaaaf1d44aa987e10fc61a5c34c869d0f9e015c918824b070a4a341bf83a3023955561d1824aaaa7011402082d097ef1d443f186970d3a1f3c16782cb29f22fdaaa8d2bd103e242c1e4554f81ca553604c80b2aa971a5c34e94549a17059c30d4bf786fe08822b1c6970d32342c2b18d0097e32fdc5f85549aa9236fc1ac8db4aa930d6c1ae8e6caa8f3a141ad8db68d6b1a1c35a554584be09647325543807e00f4739554189a6133c77e553f83ca4baaa9ec50b243954dea9b8884aa7703940768d7eaa73222444288950d9b22a43665537915204aaa9ac52b0935332e6828d010dd233fa663ccc71995326e3eb87e10bce36c47288e4b1cae543464d8e5e86e70dcc6985533809e012c6cb5531813e0362a4ed49d0f41541e3ce9506aa5f54bc75682551d2954be13182591d012b9e0278ae71d29542626d9508aa5b05a426d861aa6f71edc9bd552b8206488aa94c2d91b55341e792879d1d51341634b869919fa341c3798d04a1931d748644c9b8a7e) (ReplayFast.packedGroup 6 0x15c02c86deae6b0244124573382da5c1ab68c58b2da1168e3fb83310b455cc611689bc92a7254c2b2572f83d60922b96c64f031652aab95c56101ca1e8c3988516a6074c0c0ec55e381320394af157298ede1adaa12d425026d5c9e081812483bf054c0ef5725807600fc2db57238dd21fcc41157218ede1aea4b6c6631312254239dc7ff0d2213cc32c84a512da1cea9e3c691278d4cbe0188033265d4c8e99186a8ad671d7cb59927cae3f16dca0d971d823e02bc0d5571b890e1a3c27886470ebe4c744a189af24fa1e6428957198a0213fc1a18035041e0df2a00c7eb28015c5e4158368ae2b08fcb345713889a505ab88c11f0b6543ae2d690eaae1f035407e570d90ea22e2a46d48d283559fe347967eae170604333863c93c327841bd57098b2a1f9aa0dc64728355c1e33491f0ae0b00cc248967aae070d2401a5701902a1b72b7fc77d2ddd5bf647f899706c616ac41356fb890e513ab7cc4990a615bde12283aaa39347242858f9aa4c71fd493156f581da42fab79c0ed2b0952462439491289d5bc6243944f264616dab77c5590f3d518ea31879e83671d742c584f1090e5a9ca27816d133625144b185190b6e02bc08f81b2addb199c0c0864cad9b5b341b14919923245eab75c06503595ba6b6a917aa93b17d468653c78ffe2712938c75d0de65274b264471a78e432c9388470adcf1a443f9967cadcb194cb3856e391b621dab70c6e121955b7e2c5877f050a21043af917b24ee1ef43e396d4adbb1e4440686d8adb717d42d956d984fa26bab6bc10f02655b56420897d13062714937873707f15b4e2708494a2f7191cb5a5175884204c4b615017a2ea405c8bd56d189e618ba93bc64709e249da28fc7430eae0b42238c28b08e21dcc1458697278e086c28f44718d2e1dc49e384712da15b3e02280410591113e3ca844f0e41141e28387a293b32764b6786b8a7d31fd49f456a386865a8ab68d3c721965b3e2718494a44b1dac91256cd8b562092b57c6472d5d502e3fb940aad9703dc0635277a4ee5ad2b64c5f51a255b1e3b389aead8b083c1685175a2f616ac2d79174a02f404c2d49016ad87194c06281b4a5671df495956c1845a5a0a8ecd1d9252610128f7c7ed23dd5afe6ab8d470dca353ab5ec6f31aa15aee4d487a2ad5f121cb5796b58b165ad2b5cc6bd1a995ade98e894326b151863ae9460ad6b13c431756a78c8e5a9ab59d4630f415ac64948992ad5f524c354447188e21d62b56c73d0e9614bab55c47109355aa62708498ad4f1d74379858b090e13c435294930c5d5a963bf87a0ad47084c1be56a1900e1b628efc1b501ee477a8f7c76f0d6e47bc35c569f842600d2affc21303e9110622095fead3b59ecb438494ad3711c424a569980e625642b256978d721af426b846f0ede1252b4ac7f50bea2092b49c16702655a4602c84b500695a3e3718d54ad1b518ca064991932226da7e2cfc50a92456a842c2452109505e40a9416a9171ba46a254498f2609040fa948b0db145ee8bd90190b5a45da693c05500a6074a688c5b12892208223cc4790b3d330e6938cc30cb23442b45c7270d715356a6a87270d6d5a1eb3d809109c65a1ab44d29904915a1e10e86b8ad0b05fc20056838fe61de437486c9270a208ab40c5310a6a011c948567f939e59f641f858b138549c62719270a52b05fc94a54c5832a199ca62496d92da173a8f7c21323dd59ee35f94d5043959e64d186caa2c3458480685ad22a959de14a8447080d4e36998858d0cb64e344f153338f1a1eec99989a0a8cf1f34a3353b7851a4edab3ad31d13521a9c15287a0ace71e4c17f94770db159c606281b0acdf0de48eb84dd2cdb4b6c9178640acd713ec31f56698cce599e3279662accb04d40e65663acc2063c31e863f0b3a140401a56618b3613fc31d565f89f603143b98536acbb05fcb2dc33f26ed48462ba9210acb31d74379931d1352513c284879eacaf13fc280818f006a04bc0d756558de6594ea2394f2a7cf1dec3ae94f30de64f9a965c79306f2091437092caaca30a2c3b68758ac9f475cae08378ac9b1bccb0e54a58b2a5292a2ac773299e515416747c9907a1e241428429135e24544bf83f90f9218baa4fd49f0f41592e3b286f32c3a5134a0656498de6591aabac75d0dc655d4b22564788565874a1794f2ac8b1b8c99f54798666102ca3c555f8de6557ab0ec3b90fee208aad1c6912b45567e0a9959ea3c720f48f1561382a6584aa6fc4cd29bd17f60ab85fca437130c90d55f1829e57c205cc25301710da60b2836897ef1cfc5fb55578e7e555a927c153249d3ec60aa8fb088ef016423b52d38ffa4b4aa3ec4212c894c5626a961ca17f042498a4661813a198284ec4c728f920060ac909c8a5309e42944639900242fa319c6330c7151663979458a583162c9605251807649424f0c26713c1481619b9204a9831deca60561b808a586ab0cc1552c3152b61e594acab1f0554ac7559981c65662acec0e32b39565e2679596a7fb1a5c9fe548782a2521aacac0e32b295576129955cac770534a90557b81e655eaa2fc0dd28bd2e5612c8b94a4cb138c93253798fe64de2446c693111911b6349846cac1b2034b1d55a18cfa5682ae8c2792ba150b6129942ca89f1d74a2755658e7e559250bc165142d0ec61e883b093bb1e0c4ee542b84de)) (q (ReplayFast.packedGroup 6 0xcf400e8d3d15e62bbc40c887b246a119c3088cf9173a21b42fa842929921ed48b890cf233e275c8d5557b847e0eaaa96c7e52e0613fc32154cd836254c40e85235a46a119a9fed6912723124423d52c98bf20efc41241898312140432151f18cde06048f852a58e9a4aaa91ac32310d947a63c086ca9d4b0d144f0c4152d09275e0ac826527b1111620f831b08cd007600e841502fe111200ec43900391e2e3fa85f50b1225a44cb85cb274e498a228d25f0355007600e97b510c21cec3c8845088e31ba4b9192a50f410a76328965e803b10e414e934f1022007423888610f161e44b9b889918b62f841998cf90fea17d468c858b15e22f8420f86571032184465989d7259e25f44af8997138a16ccb4a835b1da5275e20f8645261203140d881b502f606ec099808f010e0f542c1811b275e090c948478b803a11c44308d1918b62f8469b8cf91a660ccc37496e7139e498a238c471053917365ce84eb85160c6c8424471aee619cc0a3843d0e7a1d3420f97632f1a54c407982ce803b0a74408878b10c2007444c8657295e57ec09a84eb0b1634dc67c84711a5d13ae68b8cef1a2a1624238c5f50fea1bcc2e689d724c5007614e878b10c220643088811067a4d0c2108471079652bcafd83ab0e3e04fc2338269246a0924019801d041e12fc19289b50af613aa238c84310321e5422784710cae47a23c5c811028e57ea2cfc75d135d13ae24d84ea853b4d3c40c8861053a10e42cf861113c234645ad8c5b17c234dc6598b9d19f2162c141830b08160ccc3b084f30f1617d43fa94971da6118c75249e18872167c4088795089e2784b9b82452c9e0de48eb801f09ba4b2408d83d308ca0f5490c80d505f94b2609f81c526be0bf24f0c8610e7734dc6598cf9271234ca2cfc8111032167c2f78673028e1f941d4952d02351c8610e96872d15167e21e88111032167c1d183d50ce65834bc6808b2f05167e21e976d0ce658340a383472f1a0224124447984d255ea14ed7bf05390ba6134832c853b0f2c19e841d102210e41d595fb10c24d3c233826905d20cb407b829d0eb64b2432b81bb036219543b78d1916b6316c69b8cb31a5e2e7467c82830efe13cc3478721111d0a7620e83cb08720cf440883ab13c257ec233826910c20ba419680f7011604bc40c829d08f222649c881bb273248bc0d894cd0ca911e621c88112bf621841748135269e316c68c8b5b1a6e32cc5ce8cf91a66162c14187610efe1cea14ec33d2f86204442187ed27fa0df423c859f042600b4b44829d0f221d62174c41d079610e419e881107562784afd84672f8604bc42193e10f2a091417483210cae06ecbe0875923d22044421876f27fa19542cf963503615f0e3e78697246e0df2be0c811108611e49fe91e8af7f0cf41e5976caf7b31fc65985591a6d2f0e5e18bbeaf77205c2ca81470cde17aab81c3472e055ed6bda94baaf7326a449557b7830205e2bdac1810e965eb25e1cbdf0ab22f0abd9c80f0fcd05e63378178af63011c021901693b35a7c4ec57af8c76068432151e999f232cc6998d2f0b1217d4bbb878323d15eb62ca866d0c855eae3ab8640af531e54a5dc80f297554b6a9685eaadb34d8c427535992864c7434787632db24d62bd3d28f134d47f622691fcaf4b121c5ee56418e0a590435b57a38cba4b5a9f6c9c5252e4fb23e5c83d0f955e8624f91d6af3f1e24488579d84ce0922bc4c7892f115e6e379944f0b522082bccc44d24895e5e2c092cea943244ca5047cba8b21f2c4e2926f29432794a505795a5365b9c4f154598e6e5162bc9c765292d5e463729379270a2532bc7d67d13c55e360e981cf2f17029c06c57898f0e2e12a73c17f29cd5e1e3078d3c816f025c06e80b6aca31e3cb28578589c2186abc1c61b2f0317ac2f4859709715dfe0c5841688a319c4228577d97c2502c61252a3901e19cc951577b8302590a390c99712d217d43fa8720aeef127c2529776aef3127cbbbd1d71a655dd618e828b25555dc613e828525560c745ce4721a56e5a5409a977088a31144390577388a219cc3905771876a4912bb7c1cb10b20732a12c10102965092bb6c45110f54dae28f8536889311249b554898fee5222bb5c33d02620f3c1bf57698f221b5ab04c7f52886498a24ec4e10939481e9039608ae1b5c3409c443d901e1e54339843cadd3162cb74569f808e011435f49d9ad3e2762bb3c44b257d4bbe243933d2df5209e4af8997104e209437087bf25de1adabb2c2c9034a0dea9bfc58b26fd5d8e22881470ce6074a938c77f24e15b6e2c496daa18f207c86357158c9e199c31e87d90fca5d2c22681d52e2a0eaa9f4c58927d15d864cb9694aebf1a443c184f3135d5d760e8925f00ca06aabadc70506f1500e3489402aeb3498cba285b0a57f05fc20b439b81d61fdcb4a8823104a42fc26a82630bf20e6c0ec804f257d5d5e3a787e6aeab0d0c3f353c78b124f1ab77c6e12ddd5d4e9248132aea31554345489190de22428d7c79d235d59ce1209672ae9f202c3f583d110755d36351848aae97010402181aca4671f449195375867e4dd2ba4c4d311115d1e0ca8402ae8b1b8423e86b6ae87201c36b42e5809e012c172571f890e5c7aba0c7d30fb620eab88c68b035e17ccb88573f8cb24b5ab9ec78b135d5cee41085a1289d5ce63708378ae6f) (q (ReplayFast.packedGroup 6 0x346441e84150316100c958827d0eae5e2432186571096278c8b88d2ea97b062cbd58402a7e717d4b8e4ec986363b229e1c6b72b7e4e6a9d3c0af0a2d4d9e34a9366a72705bc0b881dca6cf05bc0b8935990ea23340ed8e3e93af275ca7951838b2a4fca2d1c3b9084e0cdc3f88841294251642d14d77ad0e53ca623c28325a526862c5858919dd25ae0a0978c8e2b156462343ef89de1e7c9d3854a85bf007461282df18b625ac4208337084a35dc5ce8d37087a33e44d0896b087a33e42fa88190c221e5438a8d190b162bbc57988411132203432b878b196625f4279877d259e18c4984816f02e20fbc9ee8b5b0ec2223c34986951d6339540eec87503b93a9620e837e9aef21844b541dd919a076e0ed806703b91c5600e8c2512d61c54420833710c234dc67c86711132268669986db8d221b6a4b5c01d0e7730942138d3c8e2b00746128427084a34f421e8b9c8de359e44b546ef852659ca36dc6e92c11151ea4494bc85bf0b7c62d439b984a32cc3c389110e76279a16fc39b1aee210440c97b50fee151c69e82df19f21844a5b89e5268e4b4216fc5471a7a2bd440c886d2f6a1fdc6bb8841003a5de416f881319661e1c48889e713ca278c48291eb0cda2d6c20f876d0db631fc27793591a5e1c1486589a117c2089cb1f46db8ca21b6a336c8130f1a51e4bdb873b17c2194434787151a5d0b7e2a38d3d15de2bcc40c886d0f2e5ed43fb8d77108a007469986910f024a6c4f389e5263a23c44d189050e762d6c20f83291d4a4d9c69786970cda2e74142822d267e0e5417382df0de21bbc1de80e125093a9663f89c18ca25eda39dc59510820a0c4e8816d277632ccb638c7e8db74f7420f83292d9e1db43c68845018a597c9e18185138253843d9946d0db519b63c796510516083490a82fe8a8f5ed46bb88611a6e1cec3288c7f0ebe151c7588d328a8f1fdc42086910dd2582467c85952f5252ec3368b9d0e9632cc142822d0a8e5bc44d9473b9d4a3ac439d4ec985165192758c671113135de00e833718491c563f687692c810e6e9a797b507365efc68c8c5b0b16206443687f70e2a2f8469e87cb0812102c5ad8d771207191498489032eea0314bc481b102da274238ac58b103221b43fb841d1a7a5e5469987151aef5e1c64fd2d127da279439789c48e2b4c2438a8903aee20a0c5ad47158ed619145788af506a2240c347872f1c7e34bc4e892510fda1c54382816d1b821ae40d8813104324e4a481c58b2cfa27144f1891325a218841fc439baf6a1fdc9a788612f7e34642c58c5b193e35dc5778d3717c20ee44818eb10d221cd42328d331c7e3a6c44c86570c5625f4b6a8905132e0e6a6bbc861193e191c9848d3717c20ee44818eb108c2119471f8ec91d36102c0758b5b03ba03144648d7725ee02ea481c3b90b161fdcb3e8903139e089cb0e97230dc25b746994c9f8b165cec69b8c9f0d221cd469988990f22203432b862b12fa1e2cb068cf8993f10741a8858b0fee27144be97c116b6327c63f865509e25ba43af89a723060fb432b949711321de46994c9f8b161fdcb3e899f12562bc457a947d27ba34bc5ce875d0de6591414285cd2c1234cc64f8898af83162c4e2891312562064141876107f25f0467c86110bea4bb492890ceaf8310f465985cd17395cee3fb8819261234dcb9d86911a66583467c86110bea3bbab9dcaf115ea162cb3e8929139e264cb9d8b5b28fa5e6c697573b938a244c141876107f2188ca4b877d1965528e379973a8b4b169437994a3289d5efe19b8c5aaf6b0074612578390820a0cb63c4ef2d8d52de2c485f51dde2712949c1950cde4a4ca5b57798c8a5edabbbc6e90d8d4ad63f892b4aee71604998576d8ef64cc29f6c83f109627949f689e2ac131624b045759a3da53ca993c75d06165034993934cae7b497c0e7571d9252256c4e69758adfb10a4a7956f182da190aa8ec3330506080c1fb951d06cd5a362fa858912be265cb4685b4a8af10a43c4828528ad5a36ba29262a5db16242fa892925d95a2e21b887aa54f16cc953862aad0f1bcc34787f1107a279c4f2931d132e5cec4e254998fe220f434786f3293158d641e9634ad0b0d6cb4a56358d221e04a4b54918ebe13c42c596a72de252440b6971cabfb0c2c3bf86f32d1a1e82a73d237023549b64878992a3570cf41e583aa9d4b52ec3a595fc852f0a5c18349d793c647aca3c45cd89e65cf200ec4370b9a007469e87f11d4a316c2148b9d13ae47c467c85890bea46aa4ebc5cd003a34f47528c5b08522e744eb8be106661fc441e8d190b1649b467c85f50cb6539c4f2896928065de42e554e7a51232caa64c32305f949b60a38d190b1617344eb8be1003a34f43f8883d066610a45ce978724da27944f189c528064a5c39a8d330c6218ac122837907d6046c37083b52df949b64258787196537a620a93b08b9b17347528c5a8b9b37a44eb8be10666007469e87f1107a20643088cf90b1217d43e58eef081627145ad89e512224a6c3c485cd1a6537a64eb8be10666007469e87f1107a0e1c2dd91f1028e34642c597950f9634cc2058b5b09d62e743c4891113ca265c4e292c91c7e37a40ed9235a5fe04f28d5d34719664a24bbb919fa4da27924ebc9d729ce316a4ebc43713ad45c63478595277631fc659876309de47824ebc41d0796) (ReplayFast.packedGroup 6 0x10eca98464d866e20f4326523d88ca0b2a1eec4fb0ede030c999852f07ba124c91e464da61a19342c3816d138a1cdc4e851c58f1247121c4d2a3230621aca5e8c6d0fee31943bd8c570b1629bc5358c550bea196c99897a713ca310c4b48997256e5a549318389076a0ee437086f327da2eec62f86450fda512ca5b91eea97b4a8c8c194bd18da108c43587f70856315c6328b7d0ef6534cb2dcc432f4e591632e8c48a9a719a43bd858b189213cc32e92b513ce27944f1931d1352265c94b97a30c621914bcd816d18be073cb2081af29a6497ab20c17d01ae0742b1fc17b028a073aa66c8ff132e5b32a5ed2a3230652f463653a7ae2206c42aa93a686731a5419c8928a97b4d2c4358c6529e6278c94b8c57299a310c32394bca99b162ca7989e3252e27944cb890513ce26a44a5931d0ef61fdc32994cd18be19a4a5b94d317760ee4198940b104a0e5c39a85f3026a1a2c2f48555093e312432e854aa9a719a43298a6b14de51f4a518b490dc21d84a4d54cdaf3652f6bd18c4883eb1f940fa54b7817e05f40d854a38ede1fb435b84910d72084c8f78599068604bc0bd81450239526e410879f0be65d429fec59925224ff401a544d817e13f429a51db8ede4a448ed8034a7e75beca26964c8043193cb76802088e31de4238496b810e25aa951d18327e64a8aa09c181035d4fce327838726fa10ec0c08667036218f40d795310b3a07349e0c15f02914df632797b6a6671fb4a25876f0a6a14bc05f84912d4600d2951d2a323054ae624293d4a54b193c0c0866729994a8e32792a30302199cb9e81aea547193c1c381812f6e199c31e81af039e16740988148a3b712442975183803a5ed24d8c3b9282526863b489038fda27623c5c9970d1e528c4e247058d32460a224c793293506ce1dc9694803b06cc219801c8043062cba591db089206c401080772cb6031a224c18b2e9606bc8ed8023804611220eec6930d2a077472c439b918e076a00ec1b3087e0e6c62d801d0e0a34f419b88411342206430887f70366108c3e584091a325e5467c8d330bea196c21d878d2db226c464f8b9d18fe279448182850f121dac4e2878b16b627443478e550f9a102c69792512d191c16382839aa4e30ee4207517184365d92382c01d18b60cdc42087f70366108c69e8d190b165e54699843b0f1a204c5ce82850f12534c4f389e511e2252c4e2868f0e6a34bc3b487050dae4ccc24f978726fa32ca00ec1b3087e0072367c16d136500761cd801d0fee06cc62d8d3d10820cdc3678cf90b1210ec5ce94d313ca265c4e292632d2a1a3c37083b91a5e432c5f046cf98b60cdc69e801d06521db420f87f70366108c21d81810cde2e74367928b29a62f843ab89e507720b3c48283972a62599200ec1b3087e00741cdc81910d900760d9843b087e1fdc211801d1032316c5ad8d3d173a210419b828307361e24a6994570c2233e44e889e513c6102c2c485f513862f843478e551a5e49443b487ed2d1919b620585a287370e6c348872f1a6624444f389e323d619b277bd2a50309346e37996748e43395492896da8d9f5b3c0c085950cde4a2c0c4875709fe0834167820f2a62073402a86ce8bc71944b3841b3803a06cc61242df88061d3495141b385be105416f91f90365112603c813283670b7c9f98449261219549e091710fee00742f18ef7080610043a287d30fb62d6c5ce8d191a6e31fc5f0830b0ec21dfc0d983b9293e34bcb6086e1278634ca2f1d2b905bd11269e0917105be20642248ef70ede0a6420184010e9a0a6c3e987db069a1c82224c449278245c45ad8b9d1a5e34dc5f0830b24e111269e0917105be0a642f187f71032112495887d30fb60d340c38d1b1a6e2d6c6978be10772080ca3053f385be178c0c5840308021d343ed867110b54f0643085e2a2e30b7cbb385e29def05fc16f4d15810e0cb2390d69f2e0a1c825ccd2970b1618bc39a967c904f0ca495645e39a7a209c00e883f0b162e648b8861d0bc6195498487f7173a10aca698ef32781178e5cc85e31a2a3bda9e0d77d13c9345616f841505321dbc40c89e102fe1f4c3ed834d23f6100cb4f97050e9a0a6c390cd150e413bde8b88b99104e1fdc9e045e3904e45c45cc87f7278245c45cc88270b1620fc30e87f717c22e741dc83310856534cbca89e51a6624144cb89c50f1a1c14bc383952d2a3bdc1138cf90db2178cb1453c197c22e74697833129a61a3cbc75171a5760b7a68dd3dd0ede5c14390969f0f263456b9b80348e431dbcb4f87212e0a01ec01a4ca78ef61e1c6584b99a57e0b7a5c8c05500a6072a413c2df104e34545c88d1b19de4afc5ec83b92d2a27344ef9289194d2e4640c886d0ed20b7c20a818b08061004958874d0fa61f6c3f293c1297a59043228d3d0fa60cbc40c86110fee20f48b88b911732162434893f29a2b0b7ca5b934b1a2a33bc4d0868f257e2f641dc9489139a5a52a5bc2df082a062c20092b1065e34f440c86110fee20f45ce91718856534c4f294b719f1209e8b888271a31534e215979e904f2064436876905be105414c87f70b2a5dfc0c593c1297a47ec2018401256219143ab87d30fb60d343218657104e34f4bc4884a904f59ecadf8595003a27944cb8be10772587441386e10be61ae42f6821d011a534a8b8c2df13c234f416f87e50fee))))) (q (q (q (ReplayFast.packedGroup 6 0x1a54349872b0fee21d443788cd03b638fc22d845d1c6e38c41de83bb061e07d437d8878895f281c2de422b861626f4171822b056200e444895ec845700f4b71958081a753cc4f187f72cfa1a5434987350e561cdc2c5979513ca24141ce9297132e257c4f389a911e21dec28186472f464e34b92887503ba247c069856124e208aa1cec04f009a0e72069c6950d2621c443989371192227c44a84af03b6034c7248d910d0e56fc0328e4f1c8a56f46b34561861615822deca0b280915863d182e305ca1584438889f287d12362de829f03661934246816d02e205bc3248abb156e502466f4649853e109ca7989e5132e24144f1877b074a1fdc19b8d770b1659f45818b070f961cd434986952dca21cc43a8c89123a22e4323840f271a0ee49648139072d123621394f313c647ac3fb833707f2123439b967d0c9116f60d9864d084e1fdc19b85bd02e205bc4df8b531a36337a4dfd4f313c635dcb3e8b5d16062c1c349869510e6232c0ed8e3f08ba10ec718898586162e8a2dec42729e6278c8f5833707f2123414186491aee2d7228ac79f2e8a1452246c337084e53cc4f191eb07f21cdc8e289e5132e24143fb884107725934b0e940b2e460e5c1ca882517461b846a185bd044e13d468143dda19651dca3241b3874a0fa40d984270c9a53cc4f389a90ef6333c1ee8b53091a2f44324816d0bc631d464e875f0ab243243cf96e119bd19265e88b53084e53cc4f191eb13ce4c741d28337238a0fcc1fc8b8d081e1cb41438ec9123a26fc66f448d8c9e109ca7989e323d627944cb890513ce252c3bd83a50fee0cdc1dc9723072e0e544128ce5044e12340b685e3295631d46668c9d0ab213bc32f91fe891b109c19b91c507f22e3413e831b0f264e6a1eec3a507d206cc667864f15722af4213864d29e6279c4d4877b10820a0c4eb87611a3627445e88cdf02da06c40d780af193a04bc2468c7507ba02fca5c91ee891b1d844d489432d8e156427786930f3e145c28a86fb0c9212344978984a813109ca7989e5132e279c98e87f7066e210434793e72caa4324a2794b5138a03bc1de83bb099a163492a49bf91ae4f9c37989bf0d4d2446a0486308c9b1934b60466d90d63352326d6cd074a109c8c196f10cda2d9c4888c9327ba5b943268baa9223162c3fb94a08cdb460cb668427066e1fdcb788b19162a162cb6c83a510820a0ca69866d19262fe4329876f0fda24444f289e3138a47ac349869507f205b40b8816f10ea077431081af119a047c0ed968d1cba19a468649118fee2442b78c86b23055b763348616adb35b04b6684270fee0cdc8c196d90d1e59f44f1886b12215b664358d46ad9b0e941f481b32d8333544358ce89a37109ca7989e323d6279c3bd87611a355a8e3a58536acf321043c48285135d08ae3fb8395072e209411581512e1959ce1de83bb27a959963e28629240b21041418761135d346e68d9204acbf5b8c1035363a6c6214aa69c58b2943191c999ccbf147a1974bcb517180aa014c0e645a3917604e21d2d3330812109c19b87f72942265c48288ff28ae168ca6983b92c3a0d8c1b08397072a09648b888af074945c60f29170a66710242d19332a9a7107420f8b3ca97b0a2c3c7831d05fd1cc693789eb122e21fc2c6865b10a61cc4318539b88760bfa999c28325a61e1c64e4129a79204a28b8c8e311b608c49bc820697d75b543174add807a28dc35490cb16052446a79891115b31e1c65f45a3883a10242d1841f08122cf414192d30f0e2f1251ec7870cba214a3d3c7870cbe214a1c4c78907111c8621d81ce8a9f020409891de89eb204c3c986d887bf022404383e687131e1c5c341f58f421e7cb17882082d7181c0a0813107be05aa0d9c849230621ac1c4842703ea13d469194f30a9e27944cb8cf303662f6a2a7c42729e627944cb895f13ce26a419b8d770ef60d4441e87f7070e460c6798d1f0b1217d493196950fda271437086fd0df60ed41de8737219627440b6944b0a9e06c40d7811f02625b6cb4685b502921dbc3958ad915ba31ec0328509039a1e8c33f957f1ca9153e2fa91830c8a1a1439044f590d628f4691842729e6278c8f589e5132e24144f3894b11e21dec2dd83370fee2b7456c8bdb0772587496483972e4620941ca86e10dfa348411388132c521b64656849f0f262e5c14289b302121e9c09c809d09ea22cc171962f0a9d28f62138337147a35dc68f8adf15b6109c3fb91710ca651f4a5b8b5729461d843708beaa2e319a43f694f313ca265c4f389a912961dec3fb838718f61d7c99996530f42526c5f583b5061245c45ab533398f61d7c37086e91a42204c9cd93c3195a127cadf873d0ab213bc95986bd0db2153c184946d019210eca784beba9e6279c4d4877b2ca61e841da83090616119c21d8b96947b21ac691464d82da47120fac8490712460c9be9333084e21aca5e94f313ca265c48283371aee1dec3fb864f0cce1934a6981f524c65a5437083b9147228f45f58b3d030259a43b8863d04221f4435c41f58c9e1fdc5ea8ac71592340c5aa83b92cce06041ca828d042218f411381f4a9a70a7c14189d102da06c40d7806524be0732a5ec427066e20f43fb8bf91a1a0ee42c49695139e27344e189df0e5e2442999d18326fa0e1c3278667030206c40d7812f02620524951c1cd039e) (ReplayFast.packedGroup 6 0x4df405d456f884a2dba28bc283123112be2d2848c817702ec00e43bb887e583205dc86301750e56431801c8177007443580d31a5202ec00e430d81a61fdc19b85930ede12ba05dc0bb0ca6191406987f7066e35645968b3119321d7c18686910e5e3554409839517325ba44dc89cf084610945d986690f261bbcb20963f0b325a442f393a50dad0e5634a869316562cbc2dd817102de21cc465898b0cd2076c72e86870cc60d962ac8e4e861b1d7c27880d30b161fdc19b88412cfa24a44e2892b137224fc489897d0c5e05c4186816b198a1df42ac92b32f061e7c28b8263294d05ae19b932c8177162c06987f7066e210405d840902d635645978b2b083a107c6008b6b07720a0c3b08cc50efa13cca4b86690c9a0fdca66891282d702ec2c580d30fee0cdc4208d59083a107c6008b6b07720a0c3b08cc50efa13cca4b84611d8102ee0698337077605ac05d86471ab232643b783650b7a1cdc395872f1da61a2433f944d1db618841fb890f0c910d96069864719322cc45958b2f165a162c3fb83370b5633143be84f30cd252dc2b0864d0e6e164448783f6817705ac2c580d30fee0cdc4208ed71252271449f895b12fa356405d8c9909e21d7c1b289a681770eec05d856e82d70eec069833702d60e543238d59165a2cbc5958b31193216f439b86910e561cbc6aa8669296e1924487864d13660fe45d9842327ba58fc5b593fd081600cc149824118020d0caff464d8d2a1a4c0b8816f0c4221bc1cd8e5c8c9319a45988b2d0fee26dc4e6949b104a1b841dc94a3180116f60698b31165a162c3fb8337108259f449589cf104a0ee4600947d198a2dac3be84f324090e560b580d30fee0cdc2de8d5919320e54314cf310d123c8c2ac8cc48b7b05ac1dd856f8ede16ec06987f710320cdc6ac8b2f165612bc7988e590d1219fc7918f3b198a15742ad853f1e2a59cca7288251bf2273c85f8b98895f162c06987f7066e2104b3e8929139e256c41088250b621b841dc847d27de30020b5c3bb0b16034c3fb83370be612bc32385ab0b5235645968b2f16562cc464c8cc50efa13cc33494b70d1615bc2b087370d2235542c8890f0b7a26cc1fc8bb308464f743c9963f16d64ff420582930482300417f816b26bd16f6a5b816d0c4206c4b3895f31e11164639585f30cd21a2c2aa85f90bee26dc4e6949b0f461b8440f86fd294655fc6d78e3708b60594b1f81328ac3034c3fb833710822714495920512262dac9ee96e50d9e2eca257c0bb0bf217dc2dd80d30fee0cdc6ac8b2f165632641ca86910d2639646aa8cc50ab2076c79188c7126a12ac78a84b30afe036c07c93d52ce606c437e882302da2e644e743958ebe0c362578cc48177140c2fc85f70be60eec34f80d30fee0cdc6ac8b2f165633143be86690d160e5439586931cb2076c46492f7125a122c78185251b0a03949ea967301761bf4186949e872b13cc3be858b10822714495920512fa2dac1ca96d08777034c3fb83370b26158442083370fee034c2c585f70bf216448618ed72cfa24a44dc89cf12b65c946ac8b2f1a9a1bcc3ae8823077633149ea877d0aba1e7a2b0c3370fee034c2b085939ab23534b3f94b486cb195c1b296b48ac3210419b87f701a615842c8c58b0b5235646a6944f0d1e5ac22b0c3370fee034c6a6868f1ab233143ae84af9082162c4e2897d0efa13ccb6883ed292d1236347944329690fce0c081cc87bb0404a1143a5850a0fc21cec75f25650e560b696e486cb05b49d3430f88de125a144d1eb252e2442118c6750399082eb1f9690840f1dec3cf41f58ebe2d320d9c7872d8d034e069801d19a9034e10581b3040e05bc0b880d3066e1fdc213864d29e62794482839d132e279c4d4877b10822d4c55b966503ea2712105c29f0366081c0b7817102da034c19b87f7084e1934a7989e5120a0e744cb88ff074a210410583b92c9a58741cb88250dfa1bec115858d0cb6502c64f86930d2a19140d7811f06ca00f4b2f422b82a24c5a105c29f0366081c0b78171066e1fdc213864d29e62794482839d108208c43af822b0f962714207868f0d261a54105891d160621ca118c0d3091a2af455c8bd128fa31d2115c1b3040e18a43e280d3084e1934a7989e713521dec1d28841135e09f424683dd17a1081e1038337084e1934a7989e323d60fe4141828705121cdc39683f3238a034c0d987f713ca24141ce8997108227142c985910b1a08ac1dc961d2e460e5c1ca88250dfa1bec0a882310bf625dc472422ba9e6279c98e840f123a25cc439822b007e1b8456e42078c9a034c103422ba9e627944cb89e713521dec3fb879f1042594c26883bd0bf5081e19b842729e6278c8f583f905062d4a069c1b3066e1fdc213864d29e62794482839d132e23fc4f1877b1aee162c246967d0f961cdc349869513a205c40b780d3053e082c1dc961d25920e5cb4a86fd027222ec45a88db10e2081c01d836484170a7c34a8693081e247448d88d710e623241058a3703b6086c71440d3836619343bd842729e6278c19b87f72cfa1cdc4e8816f02e205b434a86930b161f2c6bb89e5120a0e744cb895f13ce26a447888eb074a034c11583b913ae4b241cb9695140e5c32115c6950d261cac39b84af045607d401e80392e4a28dc51282b10c8a10ec18481af08ce39bc0978a1683eb)) (q (ReplayFast.packedGroup 6 0x4b443f887d30f9a15844358c6501a630dc21b83cb075a04d49f4929d1dad16062c08ed68c5721ec1da88250be60f6c8c144818e0a460a085c10b10d612022d0c4292401120666a81e9a30609f2085c8490fd621b413e8e291d7a2b6495a875d0ef61bcc9688eb113ce278c0ae931d13524a5ca2786a70f3e1e8401f825d24aa5a1c6d7927d090216840f48a8318f618ac316962f09ee042c43752558ef61d7437989a90f3e1e84077931d289e133401f8c751576333c92a84f12cb24e3256cc27d0fe2348c6748c9315b25e9a933c76524cd36be6d792b4a4030a149004b8b8ef61e245c552d18fe24ad4a1794b4a59f10ec2334b7b833e14ba5b9cb73084e2dea2d2c4870b494ace14285cca553162c24386470b6d49c63e887cd0cd217c213ec7eb04fa21ac69d52398cba4aa28f4c487291a4fda378c6f10b9d09f63f58d3b04fa1fac75e8d249d93116c1d7427d84fa1fac69d427d8fd633ac8f487eb0fa6355c660827d0ac231a213ece290eba1a3c3f5827c9d831ff461d427d89e619743be858b107a09f44d38c971d8226bc76489e708464aa213ec83d12fe21fc4d792052cf227a413e8b69175e4b44962843b063630ec8428d50a44b1dec428520784fe0b8e18582e2a3ff05b431851e98fd643266ad90c390c634ea81cc58b2e3d3c8e33893e0882310447914f3b886e57ea798c7d30f9a5bda794c051009e164a791c43329653c563e985609e130c2493f4f038fe64e1c4a64ef78bb61842714c7ed0fd6337c6a48e2923053b6e1e5968a9daf1e1c32e884a9a3713cc68d4e298fda38a43f687eb1a92337c76b8433086e30b400e8c5e9daf1fb43e88edb0f9a1fb43e98cdf0fd635247818c2d2bf604d41e5886b1a8e1dec3e8887b1a063bdc76b4f03803a158462f4ef78cb63b6e3828d1e9daf4cc494e93e89b5f279c4f2931d132e36ba764c77b107a19742799203135e343c4bf89e70c624b440b6970718753b061428283175e4f745b44ebd8fa21c12758c7f1288e4ad25c4c77d0efe2e22673ccdb19ce1b946704cddaabe3372737cce91c9f33ac3798cde9c9326dc4e6949a9c8b10742334e2990c635326fcc6e90dc635226d7c7f12f3536464d3949327ed361626d84ba929f202441d4907920e253a6bbc26527a9359e27395b89a371e1c9c64d118ef64e3267ac26502b24f5264fc13f07aa0eb25ccc66726192c1e3f8884a96070cc44e14adda4c650bc9984805900a216a512c2532a7d1ac645b88e10d61285e04b80ca93c3076497f8c8c93b31384023805301e64b7a4dfd3790dca4ea2094c157020604a24d9d27d090e52324c5c6e10d7525de43a88c502e525062c68659259d24de988954e925b1c14694492b8202222a48fc4f1135d24763f197c29223133cba648e58ede5c12447c84524491e9e20d8ec88e0b193cb8546db8ff61e9a326c8450e0913ae21a84ea8b271fe48f44561886627822adc76528190e56027903886731cdc91c430daf1a03cc0e9416b922a05aa0eec80d2ed102ee4be8983138a49bc39b83f6803b0e5400e886b01a602ec0ee83391a26162418686450fee0cdc4208387193230046ac864707721b6c9f9875f1a525a546aa8d4d13aa273c333970b030226a44e187d10fb218fc3978743198a5bbc9e14339872a0ce400e44af88162daa19cc0d32dda34a405d80d31a26162442087f7066e0c3460083b92d2a273c4e186930e6a273419c92970bea2cac59781dd095e19340b8816f0cfe3ac2257d2fb0c610c3600e8863003a21ac18680d31ab2156c33380d310820cdc3fb81dd0176344c2fa84af1a9a1fb45988b2d0c8a598cb30802b005e27643a181810c7d156eb76830d803a034c0ee886b0176344c2fa841d061a35645978b2b1a52191c64c85930cae19fc3408cc50efa13cc2b08e551da63c7c076855b2ce65a5475e89cf08b64a5c77783eb0c61164e06981dd10d6356419b87f70176344c2fa8d290b262cb45988647193251f45b587610506210420e830d111e1a2466280d303ba191c64c8b2b165e19643be84f30ac219347948e5d0c62156c2ae897d2ce65d82447ccc50cb21df42798f35292d164604785908f9703acb95479b8ce219520eec1dd0d9f218c8c14519a72a1462314c18127750776b78801d0176034c0ee85891a25077636781dd0c9e02ec0698d130bea356464c862901a61fdc19b884113864bb44e7811f2d2a0ee4600841d28251b3eb7681dc861b162c2c48cf483bb034c69483370fee034c05d8d130bea164c5958b2f1ab20c3464c81dd17661b3c60083b9104a273c94b973f198907763af84f10b160cdc4208425050a5b7c3bf817102de525c0ee86930d2a1a1475846cf883a034c64c80bb1a2617d45958b2f165a10ec7648b6b05061b3c34386850f361fdc19b8eef1e3e395476983eb01da157c5cc967326e51e6e3af84f101a61fdc2c583371082271444786ef8efa3312367c5f50fee0cdc3678f311cb23b5c779868907d63c8c5cc80ed0abe273cb3996948d9f1d7c27887f70b160cdc420967d2c124bb44e2888f1372273c37d811f12821e6cb4a91df215e5cacb39430d8176034c68985f50fee162c6ac8503061a194c7988e590cfe1a240ed8f3b1e46233432c80ed12ae159437d84cb1a211926b6788450ca23bda2dec08b2789169627792068b23021c2bf40bb803a) (q (ReplayFast.packedGroup 6 0xbb4a2d4d4baa3238aa217c6970d3235642178bf7ad1e3532217cd4b28123b1c5fb83510fae1f8c34b842f07560e1473f956f06b2107c76f442f885e31b422b8b2d1a9650247638bf706a24bd43eb87e30d2e1a7434d8edf06b60d642058dd31cfe2dac1c29565075e02f4a4d54098d321a5c38f93ff90d234f25fbcd4b0fae1f8c5fb8c0127fe09dc22e84630756502448e53ff9a964bd43f18c1f0ea21a5c39f869d0f9e10741be944b1e124a3405e82ce97ef2fdc20e8c0097ef352c3eb87e30d321a743e78c0106fe0df4ac482152a521d44a078c6d165a3b7c6a592f50fae1f8c39f86990d3a3ab41678bf71c4e0fac77c843504922ecc1d793ff021a027c94655898f9e352c3f1837d1ab21f5c34b869d16d6247410f83ab04de10d4756956386162eca6a5c3cb1802118434c869707ae1c7c6ac8d4b079634c473f8751281e3b7ca1495632adf35341018b6aaac73b7c3a8873f05960b445988c6d08b253e477c83eb1c4d533634b8699299954fe1ae8fb09d4b1f8c3e78ea4aa530c6c124845d0755539601e825d27a9499e3a7873f24cd51de34e869b28ed534e1ae8e7aa99b2fb43718bf4a973106c10f4cbd8ef21df465e54b39e1e3bec2858d7ca95736e42d68e9ea947080c73f54a181160224391549b821a00d2a46c6990d3657326a5c6991a95522e7968f430a8a36aaa3bc18f2585352e6a586f30dc6354a6a5c6970d32522c6a55465821a4d4a15bc6970d3a0adca27c26f043d341e6838f3ea88f3984ab18e32a88739f43518f04a86f1d3c34b873f0d36137ca11c535093524de7238d7b1c2a03940a98936a81b512c05e928ca8130c6c4d554059cea3c6c3518efaa70f0454ab746c98fe61b949c386c8a7ff54a474a53fd8b7a4fce272858293a7274c69d532784fe4c9a9f7c4e724a92ffe5ff8bed0dca2fd29e2c0e52777054c0eb53b98cd217a2971c4e525c5164e96292810b254eae8c18d3aa75300cc12184b8a74f460c55153a58cd25e329cac7d1010202142f692710c35110e0bf8443068a051cb3b807f00321c7606c81ca8e371c6c38e8092a71f014c02a83f2a6e701e403e8612960f1e1c583480d80f201f430b47918f222034b9b470d8e1a5d0a9b5c0452b594cb602a80590be14c5e0c0928aa61b1514a2f4c9f80b257821efc3df08cd2136bd6874b29750abe4f191eb13ca23fc4f388eb263a1d9414183330816080c2ad884d055e0d8415083670d52133c131933a819f01cc444893d1142033c25447338fb21f94398c437193d19363298d3a8513196c2c6873105120fe44f1873310a51046208864d25161404a9652ffa5364a044a652ed89b212ea714c7ff1c514bae0648552a53b042c422874f0a025d52321c8452eae190a481c59b0b3a1d0c481528f8b16271293dc30b0739167e347859ea4cf02fc29b498d81f2263292ac6990d2e1c92900c0c1059147e621394c08db31b7c36c84752b813c56b1984669e1309cc10f446f9fd2100420187d30fb60d343a2874d053659ec9c7846f00693b6e24885369cdf080c7384e298f0649ea6f4c43323f136be050803499af2114b8449498b2625242a94c4b839e029c0e94c1f8216011402183809207140427d890297330cf476d48ab887257ea13ec8ab10e6017c092410b973209f408591829823304460f4c45986e00746324c11803a3152512c25b062223e446b8889000e081237cc04f14491a9624286f90d4930363b9936a97333354085c8630215120615383108217042c2408cec92cb1a3c933492d8eda4ffa3f5c52f035214ca240c27d230621ac240810b04fa1f4c6898f15125912063f5810b04fa38a43e99263090227544d48d590eba32644b28c3f003a31b45cc8de917652e663bf87a108660c2c9dc8b6a92cb09f48c187d104fa042c3f59263139a25943e68b991a523cec09a92fb27d112063f58e29021609f43e885f50b124d6c2408d3c95b31d5c29749d3a306335a3f5c27d021633b43f59182925b3b6c3f6cc6d003a30fa3f5c27d1c521bcc085886b1ab11206323892c88235eec93484db13a5042e13e87d108221204085462d981a034c622462b98ae034c610410b821632943e98edb04fa042c3f5865d0c5a18aa3f5c27d02161f4c31580d318423b6c652466d844e3c22315c10b1e2a591462b441184fa1f4c3368c1701a631443158411199d18ae315810a8cdb042c3e98edb199a197c64e462b8cba32722aecc4b01a63042150c2b501ce0aba0f4d5891175079e3e987d10c55042e41e827d1c521a3c3f687eb06a207a455d8ab7193a1e1c0858ccf09e619b47378ce9256a1d749688eb113ce278c8f0815d263a26a4a2786a70f3e1e84266825d0542079c2ae92ea8cdb07a4336410b83d2042c3e88b9919a92a66624862d81a6303a0f4d2010c5a042c13e8e290fa22a643c381e91732348c95a875d0de64b444f385f30bea26a4679879f0cd21554a1b4a9984fa460c316810b0fa22e64656462d84fa38a43169201153236bc65f4a999c5209f408585030c5a162c3f88ad91326256c4db89cd2e4a495441085f70bf232fc3ae877b0f3e1e84353825b01de15944aa8a99111149563798cbea4035bc413e4ad992f24eaa316c27d1c521f4c3168ad9230636bc4358d0d1db6158475ecc3701a6319256cc78704fa1fc494792d68c5b09f48c18e290bea) (ReplayFast.packedGroup 6 0xffc1f48425100215ba5b7c69d186a1a5c5bf822317520b9c515838b1cd62dbc34c842f2ce62ea417384230ea21f8ca07822d080e2c44b0543ff87fe1a6434e842f049e30d434b8b7f04462ea41738e65082a15bc5d2820316950ffe34c869d085e093c5bf8c3517520b9c21187510fc60ffc2578b771d092dfe17384230fc64ef45eb8bf51aa62dfa5fdc4631d092fd61738ba917ae10945d94ba598c210945d24bd785ce108c61a842f1cdd2f1e61a8ba905ce28ac34c8bf5178e2fec7638f1b071a1294701814517ad2fee61a86970d322ffca66886717f539be73787510e7e0c6c9394b6f90022dba765c7470ea2014c02b83069cdf1d1c3a88699242a552c17f4c35986a0b9c2118751276a2ecc6a9cba905ce10946364c3585ce108c515842f0e8e1d443f186990f9e30d417f9215083a0df2633c2a7294d30d6173842314560c6c2318c3498730e4c6f2463996961a5c6308a2b0d3a088c31c8bbc986b1d1c3a887e30f9e24741be965f05fd2fde763838b1d292fb67358e7f07161b9c7324ba9885e30fa180c6970d3221a4435871e85cf10bc61f830108c60b9a517c6990d3a09a41254447945e015c22347858f0a38e2223c7470ea2111c9728a2f8fc659e2173c2e7145610bc34c869d0d3610ec5178eb31d3a2ea412592152b72024473884b9007a3b8c720805109920564abf4bad80861a7434d80a7021e00d25d4c7470ea20bfc3738ef885cf0c0420f8ba905ce1a5c180841d16de200422b8e7097531a5c180869d16cb10741114b1383860472400cba504062ce2373c6990d3a09b4125430185ce2ea41808ecb14563abc40087e30f9e1b9c6f38b13183e0dfc08681c3251a38f46ce809502b2037c59fd30301952c4e589843b16dd28fe3f186970d3a1f3c60f837d06fe50aca3246e7962628ac757842f0fc61a5c34c869d0f9e01341c8814f1d0a092c12782f924264854128826d1b3a3a641be8edf01c228fc5f694cd0dce4da2589c42f0d321a745898e850876093a589ca2b1d5e0edc1c88de70372070c7088e3d1b3a037c521d3032af1200602a805710010c0618082e7085e1d4439f869911022ecc18d82cb242a28ba440c7510fc612bc9d8960d080912be63684af18010c061738a2b0fc61f3c1be8301110126966ef8e030d8a37ba440c8810f9e28ac3f1837d2cbe2692517c7470ea24e6a4d2d2cf1765220651587510e7e22044d282ce9427382c6eb83911c1d26963f18c1f0f9e5032440c31b17650c062178699242a1d1c3a886970d3a01ec0298a2f043e0c6c1804785aa0638ba31cc2031cd50b9e17386990d3a10bc16a824f0d2e18e41168e8708ba115c3c28c6117ee07dcaba8c6710d631723c2ce851d021d443f1840511021e146b682ab14251e167428a2b1d061f8c34b869d0f9e1e140cb837f04462cfc1528e6491031f8c3a8840514563a0c39f829f2aa60b3c3c287e30ea2101451587cf1486065c9e64785832e551a31cc2e70d322c4c5888c630c721e12400cde707223a123c2c6990d2e35143a887e30d3a4ed49de8bf516ca088c737463988ae5022173cba9175a0a1419b86990d3a10bc16a824f14561e141168639267e3a547418e87133e269422e91eb11023a0471783f905ce03ac0848801013a231c44e88b3019a545c252948d1d152fde7328a2b0ea21f8c34b873f0f9e0b2c1be9632975b2eb44338bf6985f53641e44bad8d2e2ea46ad86e51a992ea634c8d54945710bcb47845b185e30e45158425186a3a1a515ca2b0e8e11943a8842f2d1e116c17f86970d322eb45d48ba510ce1b945d84c3994561f8c230875108b60ffc34b869918c2318c37286e318d6219c6334c358d32354c617822d1aa930be515842f0d2e1a646178c350dca1b8c61e88671871503e2128b769aa728ac3a384650ea210bcb47845b05fe1a5c34c8bad17522e9443386e51aa52dde631822d16fd28ae3f184610ea2116c1ff874708ca10bcb4782ff281e3a5476f8ead1df20b5c5bf8b7714560fac1c98e272ad6380a3f6c7ed19d92fde5fb8d58975b1a5c34c8ba9175a1b8c5d24d539aa630f41168bb0adb31d1c3a8845f08a60bfab66d6cd1e1d5b46b638e4aa87750ec26a84d31e4150eea1d8f388a431a5c34d8520ad9b3cb43628e8cad8f38bc3628e60ad83133c26a8f00ad6b39ccac08e88ad1f1a6434e94d6ad0f1a6434d84b8acff3bec3518e74acfb35ec6c185ad1ac159e6b059676ace7296c589822d145d2fde34b869917ed5436a868db0ace3352c73054aba9563a9aa07c835281d50263a887e3281115be2b78bbca6f71a5c34c84e726f5503e34c8697281e1c7a936c55b24da51e2b32c4e92cc309dc92a565f8d2e1a74a2756599cee35ac2858e72ac9b35ec2878efcac8b38cc1528e3cac6755bc60052758ea21cfc93a52298e8e1cfc41a87ba94871d1c3a787e30e7e2ef45219229167d58be6ba8ecd0a163b42a1bc6970d36542c24d8653286d58365158a2f2c1557fe6b48e33054e38aa509ca13141e582aafdc21f06de0b3aaf9c2d91c5d57861368248ab9b09a44d555c19d2e39ac1538d72ab7309741308e68ab5b10dc233549b8fae1f3c3d9883a885f10bc433949aab133a0c3628eb6aa5308e413d45258a4a125aa8cc6990d36177c25d549b885e503e43589d2a813582c20252f58fae1f8c34c869d075a)))) (q (q (ReplayFast.packedGroup 6 0x9e618382791aa63c34467cba51cdd09e607c80411e025b0446784c71e1a058477d827924312c4e0278bbd2d1e3a2249bc103004e22a4092835106be34c473943159c2a040c01388a91c8e054c09283511a6239cc1af8ecd062a23ee22f8e9e862b00ec72381532afd0c1e08f803b0fc21f8c34e869b1dfa23ec18a8e89009e2ffc1838e9f04aa391c0a98ba91dc2318416c8d9f00a64cfc49b8041013e2c4c01a4937a67e0c5474483071d3e095402788fb007635ec2408936a67f0c1c74f83151d1200ec0278bff04aa391c0a98efd11f62ea47708c6105b206f46cf4c619dfa318447d93689753095402782d718c24da2240c6970d3a0a7c15394531ce50c1e7238ba91b3e12046bd8097004e0c547448bff009e23ec97b803b02a60c1c739825327a9120622f869d0d2e50ac73983151d12009c46a88a91d9a0d7caae829f267e0284240533f8e9e1cfcb65852f033e120670a8e47020612025d4c02717fe22a40298bd71ce6391c0a98ba90082027c94680ff25ca3b34981c35f02494b963a7873f057a06a4297806497530c54744802711aa2ffc5eb8e731af62ea4939c45f1d9930d6b268bf583423c125ebc05304ea009c97b86970d3a0114698821f28560d4414f8d7b0d9a55340a58e15270e37b25d4c2ad2ab90c5647d8efd04d626ac18a80ef01c63a7c1778d9e91f7130461a4315862a5a3c1d18ded02962ef41c3803b257a22e4646431584d626ac16a86970d3a2ea445d88b911f6228c18a8e9f05de367c50b80d11af61504a158efb1ce6523412f8f0c862b09ac4d582d52d1e1a5c34c869d04b6098c7398f0d2ada087c38f829f0f2e0c52013c8b5004e2ea65eb968e804f00ec744804f17ea37b40a58ba91cde22140138bff88ee3bf2013cbf51bda04045ff8026a42703947234bff916a139426c8f01290e3bea23bc0ed1c8d009e7448bf51bda052c5d4803b009e22d473788850fae1f8c3ee86990f9e484c780951108ee3bec5ff8026a4273a245fa8ded02962ea401d804f116a39bc4428169242616ec5f68f0b0cfa184a909c101029604ec5ffc3931dc211645ff8e9e9cdf1a6434d84c1186a233c6a98f0d0992366625c8efa9aa709e441c93ee919f13043eb87e30fba1a643e78f01098e54444674c358d2e1a6461a8efc97f7037450b4bf597f63b845fa84591d3d2fd65ff8e8904aa013c01d8d531b322fd44424d99974a20d47864d539d12013c01d86970d322fd444284c1174a0dd47864c3589a25504780883906e92fee7448bfb1d1223dc2328e9f04aa30d477e80ef062e318634b86990f2e1e7478688350e3d30d674484651d3e0954027803b0d3226b47868ba517ea22145ffc0eb1c8d2fee16b84651d3d2fd60a98e469753095412c8e9f17523c325f6c5bb0d321a6c2e185c91e02361477d4bd787460e1c6468dec978f013c12c8884977b013c0268e89074637b25d4c6970d3220d4aad4ba589825b042648b7faa323bea5bbc7e30f9e0adc1bf954a945704049aa4a15903222de34b86992ab5128626096612a81071e3628f0c8197367c0e380cb1d11071e07286990d3a093c0dc82d511ea227450b40cb9b3e025c02580cb116e056407280390d321a6c12b888909822854463889d2b6a566c4918ee11e1612e40e38efb1bda1284a8b4a1582b2492a251c2770f6a1c8a240c15302490c1eb2f829f016506e634c869d0496093c90a8a2f04a20b5418340cb9b3e037404b80af00961a6434e8011019622940dc81c11bda3c2c7238101029a371449188a1113e4bdc47084a31d12093c16a84809247025c34c869b2b3a56d477e8549060a3bea251c03909463ad40cc83731d9a39cc15680b2894722dc3eb87e30fba1a643e78257072208cc444813d098216ec25188cf88ee3bea452c0ff1c2a040c0848dc51bda010c440c05526a512066cf80dd142e229447d86990d3a092c90a8a2f04a20c1e73984811d3d032e3a3875101960c1c51783028197367c770880101fe1a6434e824f1d12032c6f681090726385450c8a152ad1032e6cf8ee1012e0374065889d118e03fc0578055110238549a9810300863712440c0551c8e220402193c51b89220607f956890031a6434e82d505ba2002065c6990d3a032cacd82d51003093c7444639919e0c422b7cec71cfe0d6476f444781be03ac6cc442f8d321a5c38f8d571aa22da46fc94a2885b0f5cb4743ff8dca1b8c6ab43b79bc204346dc42e78d2e1a6434e842f05ce2ea461a8b7f04460ffc16a8801085a248c4638a2b110215bc1258a2f0106111c5de8c61169618e41db82031cd238ac5b7c0eb03ad22061ff82d516fe30d42048880945720041ff8b7f186a2ea4173842314561d1c3a887e3044e0e4c1c583070c7237940db840690030ffc5bf8c3517520b9c2118a2b0e8e1d441f484af1002089c1c582ff08c63aba400cb7f186a0fa425782e708460ffc765842f0e8e1d4434c869d0d3615bc12586e7145e0244041830301ae00d425c8bc7186a2dfc1f48a2b05ce2ea4257842f0ade28bc3a383ff0ea2108c18186990d3a092c048869b09723b2c04180d7006a094434b8223100239ac5f68e691cea38ac1c683b700a213240758ddd27aa043401d8db490031a5c5bf956e8adf0ffc17384230e8e1d445fd82fe87ff1a7461a869716fe088c5d482e7085e1a641278b6f1cca) (ReplayFast.packedGroup 6 0x2b405f81a51e0a190498440cb804e371434c869d0d3637b40dc8e150196023c046816502ce12ec75a95011e023bec12585c51d120e4460c41b98142009c6e280430fae1f8c0878ba502fa07049468d9f1dc2015c9a18ecb1d1220041c98a18819705b430e80a1004e37143a787510fc61cfc72382c31e0a032c0d18ecd080a06e425e95ca91f7014c9f544bdab0a0e1c0a680271b8a1a6425e8efb03b242fc46585c512123c045ff881909023ad41b9968f1072550c992851d1e1912061c3814d0d320e441e08e89079248541ac8e728373009c6e280430d3203b407580df1dfa3a7c6cf84bd00a6072477d920f1dc211e478683eb1d121b1463140cb9c8e0b0c0b680a11af606c40728d2b2b0a03941c384811d6a0e440658e8911f206e2240c48111f5032e1c3838d019607247704d2bac7635ea161c14d058518760138dc50c3a060470a92c30212069c0d28ecd1c8e35ec072810728b916163dc858498c30b6ca914c3589ca342a5ffc16709ca18625fac6970d3234aa5ebc10d25192ef60e285ec97531a5c34c8819103e3c3431dc7b30e3d028678580a11e0a2ea470a86210e9e1f8431d8d189753009c6e28ba9032e35ea5d4c0271b8a2e946cf8f0b1c8e248c44e839a8143009c6e280a11e02066c0d381a51c2a3b347238d7b02b604ea5d2c05317592dfe2dd85bf126f3bec1f1c6990d364bb2050c0a1004e37143eb87e109ca059c309932d1c8e009c6e281a51af6059c27286130b76066c70a861b00861f8c3e780e5217e37b4086925f26a6069c9718ecd07c63ad41be815904de54841558e9e8143391c77e80271b8a03b40508e15126e056475a83731ce6069c0d281db1d9a35ec46482ad16274bdcaa6493781423854161c0271b8a069c0d28ecd1af604eea908107853e0ab41558e732cbe3a7a082c5fb230617fa050c02703363712013c0a1004e3ad408f826104ba3a7c5bb8e72814304140138eb502aa02846f68101027635ec161812517fe041a161c0271d6a1a5c34e835106ba0d6c7398ecd0586088a09dc0a11bda04040828efd004e3ad40aa811f0e8e1a5c39f80e9020e04941a8835d1ce62ddc1c2950f1d3e3a24a2d8f0d0f760e443ce8c36820f04040268efd004e3ad40aa803b0d321a6c45388ad11664af42609541098a3bec25d85bb02760e1c1c886e71d1102860828efd004e3ad40aa803b00aa041c49b88ad08ee2c4c6cf804b110a4bdc46a80a11ce60d74ac781251c2a03fc008820516de35ecaf682ad2c9a2fd47664b6f8d3a1a6c0208dae8143041477e84770076041c0138eb502aa2c4c6cf804b110a4bdc49b88ad00aa047c3f1869d0d361f3c0228b6f06a20dfc09280ff020600d470a80a11af630d4af64b6f804e047c5bb8e9f00963ad40aa803b0d2e1a741c2950f04463a24786829f2a0d2c4e0828efd08ee24dc456810700aa009c75a815500761a5c34e8b131d3e2dbc7398045270e3854081812506a20d6c1c2950f04463b347448f0d053e0b0c5e38d7b25ee233a5b7c937115a2c4c74f81051dfa11dc0838055004e3ad40aa803b06ba563c0928e15000a00449c38885008223546bd82a704092c4e0138eb5023e2ddc739958f036e385249bc10517fe24da50ac269135b0bbc4d54937820a3bf408380271d6a055401d87d70e8e1cfc3e792bd00a2013c0258efb1d12367c49b809109b613744d58f011e1a20ec177881f1d3e1eec3ce8d56926f00ec0828efd020e009c75a8155257a0144b438efa820f130426884c516fe3c02082ce47020a385408180271d6a041c1a8811f0fc61f3c1c08155024a22a44648b771359041e0828e150206009c75a8155020e049445488c91c8e24dc4d6cb6f1d3d24de013811f16ee041470a81031d6a05540838125115e243445688d907821a647d883c9070e28545178f0d2d6a1ee43799524919f026407380b2820f041470a80271d6a0f040aa811f00761a5c34c869d0d360d741ad8e731d9a2ddc110950f04460b0c74f80911e1a0a7c6bd80e72a9a041c44a41059c8e009c75a8155023e041407580e501be3a7c6bd8d9f16ee01040ce8053037e4e1caa48f0b1bda2fb41ee4105804e3ad40aa810503ad0f0634b869904a209941308f0d1d3e1edc2738722820b009c75a8d5d0d1a232c18a8e7307820d4408243c1804e3ad408f8b771d3e09840aa803b0d2e1a6434e869b2a1e08847868091020f14746cc4105804e3ad408f868d1aba0c547398b771d3e09844658909119222a40aa803b024a04ac1e483c1000a040408381050fee22246f689c30bee2e94352c9cf10410c564658909119223544548155007609741ae9619024a0f241e080050022041c08287f71112081410489290eca264c35243078d2e1a74784841b2a1d009e34c8307004e3a7c723815316de232c18a89ad1e190c560138e9f04c6391c0758153162600ec467888884f3025c059402784f2009c45486970d3a0c546bd8041014250ac0ce8e731d9a0d7c7238153024a03fc080928d00aa37b218ac02725ee484c18a8d9f012e02cc14f965f126e39ca18ad213062a009c5eb8e731c8e054c3668937855a49ca18ac3511a6239cc1af927284f3391c70a82791af6009c97b81532a9e24dc24088fb1d9909e670a810316260c1c01388a91c8e054c09283511a6239cc13c831504b6097c74f937b1e19)) (q (ReplayFast.packedGroup 6 0x38e2300ce611ca2134c6d886011ad203a444f88a502aa055c71c89d91cad22964008e2b142a38bc0278e6104be00f402386970d36221497b88a51c0e0f64add48a5942a38bc029869d0d36029c9c380351bb203fc1ca8393037a390244fce510c0235a40748db11cc2134c4008e2b04be00f402980470e8e1d4439f94470f7657fc1668a03113e4e1c6ec814b0d2e1a6c1ec921c913f280c6b48db11c0e553444a889f111118066d88601113f055c44f460180a61a6c34e8047013e00d407f8db11ca239844008e2b0d2e18040778e33142a38bc0f2953105aa230409288a711ba2e5445248c188ca3cda300c69b0d2e126c73088011c56097c01e8e5109a6230495e897511122554281852b2962396c6d884d30d2e1a6472b85ab0ada557c30048c18d2e0144452d4e11c95227ea588e56910338e473087d70f9e17cc40f883b1101200673088011c7209942e18e5109a61f5c34b869d0d361f3ca588e571076057440f88812856597c6b4829f0936538407485031c96014490e48818e8e1cfca2387bb1aad200673085c31ca21a5c34e869b04e234c41b9821f06a20dbc6d894b11cae055c3db953500760a7c26987510e7e35a416780e90d9a2f1c4d68e2e8f6f1d3c9d783ec8c3b1a645f88be482ef009c30e81768e4b3cb42a08f1a8cc3109c17343dd82960f7230ec69924a6392c2a085c31ca105de013869902ee494c72543c582f655a20bbc027078a05da2e1c4df2a15168e0a5892a8acf1a5c34c856682ef1a5c34d8e5109be05dc24b8d690a06517a2b3c7b725b114961d1968e878b009c26283c51cb614342aa94b11cc2395c071804b0d2e1a6c24d85030a5635a401c8097016a225444d931512b238e42b38465288d143634b869b2b9111de79985c51bf50f162628027078a11da25dc35f17891206152942c88ef381c23b80e31ad2025c2878953016911de54d817b16dd0fb634b869b09350f1634b869b078a0f66281849a878b1314071856512a22274acc43c18d32494a161c38d2b6d05de34b869b09be1492083c42905cd032e78c80cb0b7e170c6f740cb9e2617246fb40a180aa04545b740279c8e032c78580a11c2a0b0c6cf80271b8a037c0cc81971d9a35ec0838097124604eea3780b28197009c6e280a11c2a065c1e040a18276028433f813b01421a240658f050586367c7858621078a1f843a7816d0c8202740138dc50e7e1a6477e852f2b3a1514330889f18de32a43c088c103a2068c286850502ee108c76683ed23c50f160658f051af60b0c0b688a51b3e02741e08f0b0c42248ca5f8174878335ec1618d9f0276032c78280a10cfa542477e964d1df61504a2f42c3814204ec161867f1e150b0e1618efd08ee0f046f68bed00a6009c6e28bad1c2a42fc72343c185863bf402980271b8a04ec0658f05008604340e2928d1e16025404f8d7b2c9a03a405a889b12b256a477d84db2a310b0e09d8689014104ee7808e4702b60b0c1ec8e15078237b4084813b02720e6e459839a8783009c6e283c101420b0c0218055021a4a3404f8d9f0d02391c06f83d91c2a3c040ad81d9118e2274a1f82c31e16581c2a4893687830f6472380271b8a010c6bd80e5090237b408688810586009c6e283d9019606c43f08e471af603942408ded24be0dc475a83c10e9e38543208f050ea24dd41a8810d1e02056c0ec88cb1212010c029928d038a3c2c0e180d717522dfc31096071dc20f146298425171d12061ec8e150586391c780813b217d0f667808e4702b6009c6e28ba50332065c6cf8ecd1af6037c08380972a3d0b0e7808e4702b6032c78280271b8a3bf407682c31c2a2e940cb8d9f1af6593446142c39c8e3bf407680a101961a2c780815b0d321a6c0ec88c7113a19a425f8efb2b32367c0e28ded0373171485f413b8b76171449b40cb8142391c065815b0d0a3c02065c0271b8a391c0d28d7b033638540d3813b1d9902860138dc50086028406581b9038e0b0c08683d9033606940e2935287b3009c6e282c3021a032c0dc81c700863c14a3b88008587032c0dc81c70fae1d3c3f0873f1bda17b416184bb1e0a4c249159510838f1f5c3f0805500b217b20dcc0cb0b76028434c95090bb63beca898ded038e014c02b8d9f1d12391c0a680df07b23c3426486c504b227c443c81b911663854084813887b3071c03d807d0d2e1a644198724838f032c05085db1bda12ec1618f05004e37142dd880101fe391c0e3814d0b45071e0138dc5019602842ed8ded05863c1425d8e4702ce2004097861d07b2542477d874f0e7e1a644868d332612071c29785371d6a13940d1861b1d9a2064240480180864a3493393088c3b0f6406580a10bb637b425d82c31e0a542477d80271b8a059c021874f0d2e1cfc34c869d0d3618747668d33261214bc933853709ca00d407c80c50c3603fc09780930446206440081c7ad1e57440e38e8887b31cfc06580a10bb637b416183870c3a3b3425d8f05004e37140b380430e9e1a5c34e869b261214bc933853709ca00d407c80c50c3603fc0978093044620641ec880184a239cc75a83592be118760138dc50332068c7238e151af60394ac244bd97ea34ea161c0271b8a066c16144bb804e3714021869d0d3651dc0c782c39c2a0b0c72340cb8142009c6e280430e9e1f843a880cb00aa04340dd81c5251a) (q (ReplayFast.packedGroup 6 0x8ae3928177004e18742b781ff0c0208aca1d88d10ac6097c13184651cd1158e013861d0ade158c02588d7a7aa05da2b1c03d0ac6235c0cb8e088e4b05dc0ff8601004e18742b7943b1b563ce473f804b02b600f40ec88c71196227444488c105aa542c06884d70e49248e0ad803d124507fe1158027008e014c0ff928d013e029c3dbc461036119ae028804f1d1507fe0ff866b1a7608ac3a3875102f61184216846508b606c417f953088ef11dc78b466b8d161edc33582e68f6f07fc34c87b710d235423dbc68b0cae009c96289e70f6e4c7430e805303fe011c2b7874f0fc21f8c39f869d0d361f3c49589370a6a513401a8953025e0e0c0ce81c50239254e4348b6923ce2ff249bc3ed004d1ede3db802692571a5c4348d4883ff08ac01383c1076a18742b7874f0d2e1a6c24d93af114a1a2c32b81ff125619ac17392c513ca265cb4a93790cd2340a495c6970d32350c34583b5126e21ac49549378cae1bcc758886305cd24ae34c8d4e83ff229434b81770d3224ac5588aaf16a233640ff955f10d633820ffd43b1e723cb473f815b01da2a840ff888892571a5c1da943b02ee1a644958aab155221ac66d955f1e723cb40ad80ed154225cc44485fb264a1494461492b937e1d945a948a59032125e9d58cd48457009c30e856f0456125a2b7c74f0d2e1a7434d821f275e126a24bc1770c02227ca1d8027092e36ac6cd8d9504ca00f49ea84bb80a20f046d04497897605dc300889f2876009c3a786970e7e1a6c4688497114a15bc70483591c22068ca11456fa87605dc44f8601097623444528497009606640cb856f11ae35da452c04b1d723b0c7638e0f1cd6097c0cb803d110a35cc97b95ee913f056c400c1591d7d125e02584bb02ee1804a1d80270e9e1d4434b873f0d3623444528199032e0b444008535092e135c46b889f178a1c94491c25f27a9227e73b889f1ce9235e01e80391ad523460258177004e1a6452181d905aa231c466889d24a6230495e803d1cee566473a48c184a226ac99248a58096389c7078e0904ca00f49ea44bb82ee1804013874f0d2e1cfc34e83ed2ab214d49d7950b29c201f4048821f09760b544528a4311a21f8c3e783810e7e009c1f6944d008e4a3407f81770c0256bca6e88c091a355240ce951a914b1f8c3e783810fae20ec6d58da51b4e366c6c68d950b56207c1ae8bce8c0303b4ab344bb8d3a1a5c3a7802707da4ebc3e7950b0122087c2b187e307021cfca7085350a0605dcaac89ab2a6618040ce9549118222946d58edf1cfe1c9425d48c19b1a371c6e4889f8a822f12300c69d0d2e087c4d593250ac6227c30048a58d3a1a5c10f89ab264a50ec452489faa665564a1d889f114b4f5c3eb87cf10761a647928f211d725b342d5881f19c5227e6c68dc71b9215044684563807600f46da422b82ee009c023874f0d2e1a7402983c12a16024411583ed275e087c2b193870c021f3c3eb883b0d2e1a6445288c1113e334c3728cd09183227c69d48a58fae1f3c41d93ab113f0714345468d9a76460c5e44601a8763ce479f8ec71c4e3c6c7968dd31cfe53fc02880ed007616ac12e81288ac7014c01380470e7e0fb4a26928d0fc61f84217c3c5023908ae01380532a1602441e0804728ee1f5c3e7883b02ee1d1c3a786970e7e1a7434d8ba5093614d49d781a31002087ca04925f11ae2204115953105e61eec217868b097910be5d2925f11021f5c3e7883b0e8e1cfc17987bb072a1d3c21187e3075e4d3c9d7865710b20b9c300842f24be22043eb87cf10760e543f183af0fc217b43f8884f13ca278c8f58563113e2d0ca3c8c028ac70e5434685630b12502a300c6970d3233744918c4f01a63052115c73f0e9e14d4a9888810c0208aa440ce271e5a380c46196f48c031d1c3a882ff0fae1f8c1d787cf10761a643008881142623046a889a52d9a2294b7a48818d2e1a646188c2b06460ffa300c7d70fc60ebc3f085ed0d321804495889f1102306c40f958892571a6400e88c118c6207ca1c422b8e8e1d4417f87d70fc217b43e7883b28761a5c34c822b19ba331c491889f11820c8c1dc8bcc924734ec4358d568457230c11548d78fae1f8c34c869d0492092c17c83ac91873ce4abb8f1a91833a0c61c8eb2914b50e44d285c5071a3b8a44fc6011102207c75b85c51bc9220679096f31bed158e1ca85631a0a0ee4ac4442f8d2e10bc6a448018fc61a5c34e87cf06fa087c30ec0912a15180670f8e27103e383a251c5631a0a1ba43728cfe84573ce4713822b1c050e5634c8be50c3a0ffc3798bee84570424115417782ee009c34b869b1b2657241ca43d98d2e1a6425143958b8639844008e2b04be00f402980470d321a7472884d30c0252c472b83951c66511c44080ef07b2235cb138dd9021a4a3404f95ff113e09acaaa489f9c5e50b41a8925e87b303bc4aa86970d360f642b643958c0252c472b8e511cc2014c02387d70d321a7434d87cf142a38bc1ca80e91ad2027c01a810d1bb2119471c883b25ea207c1c88c3124a65b421cac8011c56285471786012962395c5d28e611ca2134c12f803d00a6011c34e869b113e35a404f803501fe04346ec8151072a0e4c1c88e4108b638e244fce2f009e381c7308e5109a638ac12f803d0d2e1a6c04c889f110a4bdcaed849a913f52c472b815d08ca) (ReplayFast.packedGroup 6 0x36c06c93e105ce1f8c3e787e10c86000435182d500a6010494680ff142a1a5c34c820906be0af476e8e851d9e122e65086c51a390af600086a300a6010404f928d01fe2854033806b01b606a415e80c70a06122c498893311c622c409385af1d223c5c0f28b9489170004247848b0b5e11ac78b420980ce01a434b8125114e22b445f88d92b0208247058e93001a32840ba44478256027c06d80d905e60b540e4805300824a3407f8a1507421a7434b942b00ce01a47018e951cfe3be42b78dd3088e049445388dd2bd211945fb44479ba61a7434b942b1cfe0d7ca7f845f1dbd0ede000803f0d2e1a640f286a310e205c468e43a189ce159a0e4c09f01b60364095809f00a6010494687e10fc604d408e82f3073603fc0958a1500a6019c06d9517026e16ec1f181c907260e447718eb3290e09d40b292e31de1072607f8e871d160e34a438e831d1e09d4af2412b81d603b43f087e3088e12ec7518053013e0104946812b026a0724754819f034a04720e4c0eb01da3a8c00083b70b523a9c27285af1b72059c25d844700a653e406d812b0082027c94680ff0e8e1d4434c869b01b212e42b68eab0cfa07242c1861b1d3a0bfc38d881907423ab41618e968adb3a8432287e10e9e190470681350fae195c31085c90be21a2467743b781d612ec22380ed1d46036c095813500a6010404f928d01fe1d1c3f087510fc60edc75581bf0392383408e84071d3a036417f87510d2e1cfc0d1812f1d320e141f58e6905962ee46268203168d0ede0ed88c71166545c2dd85c907c63a82095c0530082027c94683b71bc20284706856d025602922b6cde101421f8c3e787d70fc2071432180530082027c94683b7023e000423e85af29563aa429386830ca91486128826304ca097c2908e968a1b1a5c34c863a897b0394052941d2b75126e081924e87db131495e43c189924af20ffcee902ef0bcca98412b915223240ed4027ab6604aa000c0272962009c286802703fe1a5c34d9535000101b634b869d2a5e50ac99240018002126c12c83ed078205dc03683ed0002126c12f83c104a2098c29080690a4a12f2290c7510d2e1cfc34e8e692bf634c225ec6990d3a092416a968f070e009c50a84bd1b6a35ac6ee8d95142e47d464644bd8d2e1a7410f82b72ada24b4a1b84bc80db01b403482510d2e1a746db8d6d264a34c410f8351053e148224dc3ed000201b40348251078205dc34b869d1ba6126c698821f06a20a7c3928d8b0a431b34ad7449b80da01a40bb93252d1e0e1c1d189e11c050fb600083c1004e07fc29081770d2e0dcca70932503365a3c1d183ed11020dcc992968f074601a4128825f0c3a377485f8e0887db3ce412f8e7a80030f0401381ff0a4250ec0bb86970d3600047908f3901da0fb4a9a849b1b06066c2818e1f2b76226c4ac856d0f3a119475343ed800224ac7898177004e07fc2908f2101da3ce4aac8dcd007614744df4073abea2212000c0270002140c1f64001804e07fc29081770d2e1a6c49b81ff004e1484a1d83c1113e24ac000895302ee056c1da88d70c9a170c4ec888500e64bdc4ac95bb1356371c0cd8e16935714844f889ab033615b43ce84651c1927c66e48dad0a8214fc6c681bf1ba11936326802693b3254c0bb815b076a170c039895913b1235e0ff80270a4250ec1e0892b12a605dc0ad803b11ad26fe46589be93b3009c2908d7f0ada1e742328d6e937f07840bb400192a605dc0ad83b5004e148402386970d36542c24d807d0a5654ec2e1888500e64bdc4ac85651e1e35fcadd8e1b016a57b40008da30b8a4e1c6f945c3807600f401c85c31ac1254e33585252a2524dea9a953a913f009c34c925302ee009c0ff85211e5a03b40ad943b1e3601443928d8b00724f52392c02703fe193634b869b2a690f0601381ff0d2e1a6c39283c10c9a54d46c5488b8206222a326c02703fe1c941e087d70f9e20ec34b869b093614ac6c18d73103e1932392c7d70ea21f8c34b873f0d321a74128889f04c6099412f82591d2e39ac7418221043e0adc5bb8057142a1c94918489f84a21a5c34c869d1d8e098412b825d1d5a3a5473f80570496285411082b716ee4bd4392c19b147d0f060bb889f004e07fc290943b078205dc0728039004e1a5ca7095dd1e350f0601381ff0a421c940bb80e50072227ca1d83c12bba3ada392c17701ca00e43eb87cf1076227c01381ff0d2e1a6c49b89531b9a126ca7085031e26147444a8724935b01446e349ab9b92066c70d4953903e34ec01386970d36194c24d493782ee02bc3eb87cf1076227c01381ff0a4250ec1e08937103e50dc69d49379e2609940bb80e50072009c028851d112a00e444288a90d2e1a7434d950b0936024428180b5243a002c14f8125043e534a495c3c1004d234634b869911a24952491c26304b6098473f83731d8d2346a4d87228e4b02d4af680991b4a2e9470f43a18e8e1d4434c869d04d609241259227074203ec9ce461d8d321a741b993251cea092c2e283a31bb9170e6b583731ae515be02a8bd683ff009c34b869b2b9207fa2b1c2531d0107fe01385c303fd12ee07580e51add08ae0ad814d1bed07fe0bb8027287618742b781ff0c021c941158da51b2a12ec491422b82ee009c02386970e7e1a7434d822b02b655640a68df7021a015401a944d0935)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x423e83a12ce21a6450a82bd2da2350a092c01100ce041c3f181a3034a396c00087d70d2e1a6471980e101de364c728806b057a04bc72581250b52395c0938373070a543c1d787852d8e30ca093c73f0ea20b2c71596450d122d6a092c7510e7e04941658e2b2c8a2d4a092c7d70fc61a5c34c8373070a543c1d787852da2304a033c0110082041c0008067033a067c6d88e5b0b5e049471980e11b26014c1e24125820e38f46d88011000211f43f186970d3a1f3ca1581371c560e0c0f28d9280cf049c0088041020e019c06d800108fa1f843f186970d3a04740358db11b26040407180e11ca238cc272942b0742082471596711c5e0adc0d48e3d06be0494a3a9580856f036c00880410412041c6d880010d2e396c2d78aad19164b7c3c24127826e041c03380011cae36c46c985ad0202038c0938e51114e05d41f188b303ff521c72541e586be038c5e58e51074259c209bc01100821f843f18053085e01ae020869d0d3623ea008c10703ca039c71982f3026e05d41f181e501ba041c000847d0d2e1a641d081ff00220e1c5178dd91b26395c7308e2f2da2392c1c985c51c8233f46a581bd056e0dcc0d5401183ca03740838011142a364a008c2f3074204dc0ba83e3020e019c035806900020e6c72b8e2f2da2392c23585c50956574c49d80112b0d0e6e0838dd883ff0bcc1d0813702ea0f8c08392f5145e07fc3eb87cf107638e434c8e571cc25b4440f8c3083ff4bd4517878482eb1f5c3f081750bd904de0f281ff09ca04dc0f280e7020e036c71987b90b0504de0f280e701ba03a4083800108fa1d3c39f8699026e0e6c0ff83e30d0619f46ec8d931c66392c72d8e5f074228542e485112da214dc63b439b9ca21f5c3f0867d057a17c209bc1e501d2041c3eb87e1026e17b415e8e50826f0794083813705e60edc72b839b1bb10ede000847d0e9e1cfc34385368737039c06e810700ce01ac00086970d32364c7198e4b0742285423585c52da212ac63b8cfd126a121c4b785fa85e707940ffc0e9020e39420f2c1071ad105d626c9510826f1a6434d84be8257136c25c410780d6000407280df025604dca9d8d5f074228546c58d6d057a35f423586c5020e358c0f28d65021205d40ff84ab117a545a0ffc2bd1afa16ec2e485c51b12360c33e81c989ca059c3094175826e03940838d6300d654ec06f8d5f025628546b683a11b160af46be86c502ea0004235805301b61f8c34c87cf1ac207242e28d8309ca4b7c5bb8d7307024bd46b5835d07222ed20f2c001057a35f42358ba5037e35846c485c9039354544e3410781ca04dc095953b0742362c06f8d5f142a35b415e8d7d0d8a05d40299387020d05d600086970d3201140ba8af8820f04dc072812b01be357c50a8d6d2a760e846c582bd1afa1b143a887e30d3235940838d75080a318c1f581c31af105d63518d6a820f05d4021856f026e039409580df1abe28546b6953b0742362c15e8d7d0d8a000415b8d6b0d4611543eb87470ea21f8c34b86991af2101c63181c501ae216c0838ba082eb039409b8d650256037c6af8a151ada54ec1d08d8b057a35f4362805300021f5c3a387510fc61a5c34c81ab056e35ac351817515f2070c9468d79080e318c0e2814310b619846144175826e039409580df1abe28546b68d6b03ca0004a9d83a11b16358408182bd1afa1b14235805d00d600fc04a801710ea24f446281c52b2e12ac0ba86591b1104de09580ed01b6000423e86970d3a0104a1581c90c024b9473b8053013e28547688e8d05e607fc70d81370ade37241af925083ff1a7434b942b1cee000423e874f0e7e53e46e4955d053e2dec063413781da07246f9839b01da0724095860100a6010404f928d01fe28547468067026e0e4c0ff42f381da0724000869d02561a5ca158e770c02285474680530082027c94680ff08fa4b9403388d311b222b41db8df314360bcc1c88ee908b23ae21dbced1008215bc9818dc885e7019c1c98a1a83931a7409586972856037c00087d70d321f3c1d081c91b56365435182bd1b420bcc6d2844700ae28bc17683870916149441d8d9b076e207c65c84a5028e3402245cda51b4200046c7909d1b1a53e40e5444781be072417982bd1b42000409583a11b561a7434b942b1b2a1a8c6cb86c508ca0ede6d28dab0fae1a5c34c87cf1076366c40f8d4085e7037c0e482bd1b42000409583a11b561a7434b942b1b2a1a8c02080db0d3213941798d8f0412365c3628afd25be4bd46cd839118510bce272800101be072415e8da108d604ac1d08dab0d3a1a5ca158d950d46010403580db0d3201540b192df0126366c1348d970d8a32dc17989311222140ca7e857f2b42217c49d8da905ce197c25542f383ca01ac03488e311b6263c119958107721bfa104c057145e4b7c97a41c98392014c020809f02f64a320e4c0530082027c946812b142a0e8434e86972856017406d87e30d32072406c82d505e6272c22382bd076e08247328e091cea39c43628c6307d6118c73643b781fe00043a787e10fc61a646eb811d1bba377c6f789a5034a07942358b9518c619041db88de857b1a6434d83048413000422386a3013e036c06c812b00a601049468a150fae1f843f186970d321f3c2b781c5028a190c9f083e305ce08246e88db70916371a104c09f0fae) (ReplayFast.packedGroup 6 0x195c02d8093015604dc09385f3102e051c226801f089e064ca5286050e520de425c85f107521f94113887b076a07c41028b09163a2a745948b110efa1b22102c65d151e2a44bc88a9483e32b3c5708ad315a22b5c3718f028327195c0938147089a007c30d81e50972064a0f2c379048a20e408d4193902e051c22686570be21f941eb887a82ef19745454137824e205c0a3844d003e04dc30d9335097217c43f2883710f504de3299336824f205c0a385eb2f021f94b8940ab80b6024c5638657089e2cb432f8a9681535a7c35d87e90e4d018e24391e680bf0cf41e58c1e80bb015c02a87e50fb20eca02dc05300aa195c22681d2800b013c02588f3209a3eac054800500ba3d7c02f80630ed61dbc91b805b208a42040939057054e280c4ff80ab0d4641dc291906a824f03cc1744063815223cc0318769026e049c83b804f209a017c05480630ed248dc822805d1ebe142c4fd8a7b054e1a8c82b87ad2101049e027904d00be02a40318769246e411402e8f5f11e613643d887ab061e415c840906b054e1a8c4ff406380963eac479806320ee03d4921406380ba3d7c4798063210202ac53e8177024d018e031805f00ba3d7c00280a900963eac027904d04da1aac356906b208a142c4fd82a720ae03cc196412780ba3d7c4798a7d0a1651ac835406380be01747af804f209a23cc91b805b208a42040558aff14fa1a8c0bb830f20d5017e02e8f5f0152013c82688f30ee61db43b8805b2102017c26c817720ee02ac53e405f81521dc43b6877300963eac479830f20d6017c83b80f50afd017e479804f209a02a43b6877100b642043b9805d1ebe02ac2858a7c80bb001402595311f55016e13684dd0da21c8a002c00500ba3d7a002c127053e017c02d838700963eac027904d05de415c0028061054e41141a5835106de0ddc82f8fb11fc10176093829f00be012c7d580a900ba018c03080650352068c296907d207a3f8483585af2b3d049e02f80a900963eac0c98f5f01e2027c1638127018d064e0258fab009e4134177905705aa000c03094a682ef136426b90770a1641aa02fd06300be40f2093c04f209a016c122844f015201443b98a110b26280202fc04f209a012c7d582ef20ae017c054804b1f56013c826829f054a0aac8228f5f246e1dbc032405f80963eac027904d05de415c16a805d00be018431c405b80963eac027904d05f2419c177905705aa016c002800300ba017c0318061024e48548228177053e064c83182c90622289447a835f117e3f840cb903107d605ca0c9c41f02ef013c8268127242a41140258fab05de415c054800500ba05dc15382a51ebe418c032852d0352068c835907d207a584c7f0417782ee049c0258fab009e413417c80a90e7a23cc5008a030326284442d8805101e281491086e92101064e02780510b2505de027904d024e4854822804b1f560bbc82b82d501521d0c001805d00c238046ff87972ca21dac0328f5f054e0c4a093c04f209a012c7d582ef20ae02a43a188f31c0237fc3689081024e59443b58769246e01948228f5f054e27fc3518137a0d6135c187412791e6013c82686d12102012c7d582f911321b0483382ef20ae0b5405487450e7a000c0308e011bfe049c3ce907701ea13642bf81930ee61dbc7af923718ce4112093c2d500ba018c030804b0092013c0288a4f163e27cc21387fd062e299c47c8431298e24e45498a3515aa1c043c3833109e60ee42a98907073102a60258fab015203540258fab015203d483b80f11ebe03cc82b8089009e41344798127048e0934a3681f10da61b4482282cd21021eec15380ab1405049e21b906700963eac05480f520ee03cc044808b009e413447993a904921b4c368889921021eec0558a23163e10a49578a668153012c7d5804f209a23cc70081370151001e02d8009000e0014001805d06be09f4a4040ab824e1e7482b40a981b200b401580a9015648ecb9a84b8826f012c7d5804f209a23cc7008dff05ee0bbc17c82fb2c42415c833875909da562c23a9081026e05dc3dd855509b24b5425b86d5047609041bc889903ca27dc10541e591e6079452289ef084e5a441028a5c83cb012c02480510a9a1e1c4a589e710962c1c3fe89ed14a2024c305943482ef23cc23a84ed009227cc549817703ca4754b2782411132293c01a8b1f084e299c102c18d069a59da0f2c04b009e0144259843d16162c7c3c1894882ef27cc23a958b26a212dc120837911325a445278b1f084e073c0c68a66826f012c7d5804f209a23cc004805f1c0237fc3cb879d20ee13642bf85830a061a1c344907d20f604dc17b82fb0eb248bc28d85bb20d616a4a6f413782ee036436984fd01521d62093c04f209a012c7d58dff1c0223cc0938797009e41340258fab05de09a4079832d026e119482f413785823d7c0258fab053e000c02e8061290604da0bbc0f509b2560c25c4137809e413447980071c0237fc093829f057e0aec831904506b20812093c2ef08f21b4c9ab4125a85e5a52033c763291d00460838dd90022041c000847d0e9e1d443f1873f00ce065c0d281a31c0e396c71e8405024a049c728852f01c614246c98c4307d605dc7204127820e0044033869d0d2e0494a158197000211f41d09671024e0af434b86990d3a350c0e582ed2da1049e34e86972856)) (q (ReplayFast.packedGroup 6 0x591c3d087a514aa1d7c2aa9601150229ac29982090a3d07e621581f88547011422b90f708520a8a0c9c249162e08141848192845f08bc102401f84922c5c102801900fe010c02280470106007c184832d08c611941bd8a3900ea2c8c3f8820b160a1dc435d95530dc20a3c535842904760d64b29420bac924f9c0fcca5508525804535401f84922c5c102801f03270c2c0c98a08803f092458b820500ea2c8c09d89b713be4a7ca798a550852007a09dc13b04922c5c10287890f4207e4105413b84922c5c3af876115022824b67813b041229aa0fcc7a10dc207e4540839d152d0ade287915285471054535424990ce2c8c43593a684770ccca2b422f8f12017c0428a5525a629aa104c7f108120814a2b8333084228e2102c019144d07f62f985b483f3011402397208327107cb67413b808201141478413299d04de3f88824824f1e3438640ab88124d02054c0430082193c0da408582164caa040c54928bd006600c807590d22bc202dc147023500de3bd87a0803f4abc535401b809a168a00cc01b003201040228a8114120a2c3b9831b0599006e591823b147200645408ab9026e020403f8041008a020c042801f14d6211c14a803713ca006c02d83e7024e01d43c783232b82223c10440758106020403f808500b6295409b8b172c962c1434b80a90ede1e4c3ac84fb041100de55c8b2300322a0400f8a6b132e105455c8b2300322a0400f8a6b047628e40228047276211043e98a552c3a1b848c186bd10d6082a00fc23b147204dc040807f010602141f4828308160ccc09d805b0036278c8f583f702da010c02081ad0ca62bc200dcb07152d0066040807f0086011c041808515722c8c055805b04fa00642fa8ac70492006c56d864f003e16a42d59026803f010c023902b0b5a46fa00dcb23157200642fc85f7040a020c040807f010a02ac02d8193026e162c27889a712fa21fc4f492b5162e4ca4504876701620a8c00d823b1471006e9948a09070e27d409b883d05aa00dc0228047040607f40fc8b0510f21da4bad88dd0d762c3411786e10f021f0ca0140198106020403f80850156016c0c98ab91646140c09b883d00ea006c00c801f056e2b6c2c589a70c8e4dfc4be887f160a257c4f485b3256a2c5c4d0975b14722c341ab9402856f09f41028083010201fc04280ab00b6011c15b85110a1e0aec8de868123690aee344867f236d0ade13e82050106020403f80850156016c0c98b230576282415382ad0c9e0adc30b824922c6118c8ca42bb826e1fc4022804726522c5c95a92d113ca2c144cb87711316208215bc041008e47448dd8681239109f69d58ab8840b2ae49d58083010201fc04280ab00b62c8c55c80430082011c10285f5158e09247ab85ad1f210926041808100fe0214055805b026e2c8c3f88ab90cca2a5c56d87872f4d0816041808100fe0214055805b1572010402382051f1e3e4496086170cca2b6a102c083010201fc04280ab00b62ae40218041040a092432385af15b63d547ab86650c2d09260408041010a3e7cb6e8f9a840b0104342867b1f3902ae55c8b23026e1fc4281883d0102010c02080470106295409d843114720f9c093820501563e147a98d710b4e16b42a342058102021430d97b1258e1952055cab9164604ec2188127010602041f38043008e021405590170c2e08148bb86472e5a2b6a102c043008e405c288850b0d1245e2055cab9164604ec2188127010602041f38a3903261a14102850b008609242d680aa84931a1c80a42058086011c809835f082a45a20c9cb23157202040218045008e020c0428193027610c41f3812704923fdc88185ad0b5e142c88391092baa44120c9cab9010201fc041808500b6064c9d58083010201fc042805b008a011c13e82050086011415b85111ffe16b489242b78086011402391171ff509f6041808100fe021402d8045008e09f433d911a84fb09f402180450a160adc33c911d0b5a3ff215bc043008a449c2d6900084fb011402386770d06446c2859120832702040218041008a011c0428f4f1ede3ddc2d685af1ee6064c7ba424981020104022808307ce049c7b6423b826e10c453580d300be2952105cb050de62c5a102c205223244a4285867d223d081602280470a22143c88d867d222907c615590fa826f04dc42e8b2c83cb436c8758ff0832719dc30d4137965a04dc4318aec82ef129493541378d9e04da09dca55003a29aa09bc8631545049e52a8a3907722c8a055c35f082a45aa037c09701ba04ec50b405b826e016c049817700de195c02d8093003e11340558147024e0114023926909725c4c0f287d303264c5a0bbc13700b6024c32b844f157d04de226805b0126007c32b844f0156051c09b812703e2186c0f284b924d22bdc0bb8aca83e3195c00f844d028e110c22781f1075217bc25c832f067a13ac0e7818102da08245438a7115c2283c257851683e3195c0938605003e11340a3820b0be60114023844f048a12e493892690a52011402386bd044e0ed432b81cf02da21ac11d820503e108ee5438b09163a2ca4b538ae08417205c1d6811b0fca091425c85f084132a5c32e8ada83270de43a187570d7e4214191872881530114023876f015104de0558817028e113402d8093003e011402381370ede5a7c35d87d30fd24e54ae785ee826f) (q (ReplayFast.packedGroup 6 0xfac4578921081901160a5838d03d20112409c8130bd906460c8803488df1004201846f0fb61d34b9b446fa56247ec237470b877a0e5c0a888248027475cb279399006659ea005d2230b5a002c009870a813f014c032809f0a4611ec01a493d8b1a4dbc4a0493ba7ca4a7a49cc4d504ca207cafb493784ca00ec0aa851c926700eca9c493189ce51a2496c4c308d61504aca84a9127a226a2fec5c5020217f2495c08d1a29247e889917306ba408a488c6370395241e25289c312ce49aa410c65b134d2016402882085b33ecc85082d9215924063fe87f90ff6306a47dc675039d20864108b4a91f303cc04948f580aa015c08d48f38406121c88a48df86621ff49f646bf80ae09b4049449580625a7424a86be8627056418948dd8b3e279a454c1ef0445145e28b88a891b70a0c1fc42ad97b2196c5e941f183e20a941568f8283e307c47bb48d9973615645c248d784ca056461748d3a7f226648f348d1855a233e3518b5c917f040416148bd937600da458c08b01220cb2455cc590e2b1c5462048a9a21e0a9c7c348a79846109c69a4821966a10ac5a04805900a208244fc89f18ba309c2128b9e913f227c5bc842b1809227e214842716e10c7e1a58225063e0bfa35fc1ef0d7d223e5198f291481220665a930a806300c4019834e90e3073439080d890bf024404686128b73121c4cd89630b711c0e35184cf0e0520865a2842516712016214842716651f2e886916706ba40723e1d53103950fd6142842907e919f627f867c831b0d340c6840089b31bcc26c47b1890e4cf49fb47ad8eca57f23d5d6bb13cd1e9619994068f1f196c68c4785854e553a271c4e3093311cc24c41138c82044c0994103820654fa263c76b06fa0d0412342d785ae4c3a082c151098e171408245078ebe26a428389ae8e1756f4285870a8efb1a5c3f487e68edb1dc4b11476b867a0df2387c1670e1d1da61c6813c8ecf10a4a10472984de0df2392c49f25d51c8e133972e8c93312c32440a38146031a14bc44d028e475c1228793282e12d432480d7052d1c6e18596a48e1b20fc48f470181f653dc9c185828a3f031428f93ae8dff20a436a452b807200f401f803b1ffe3d3c2958ffa8da71b4c57746cf89e24e3228cc039007e191c278875f0a321b3a37cc9dd25024a2236cc0f706591b569249692845b10ac11645fb886617ea369c86916411b3e2c597248d9b0d9c48082b4867f0cfc2b043c5807a00fc354401980320f122b7c0190add1b2600c92e28d8300649c346bd8032582a358c01928111aae00c947688df0064237467d80324a7233cc019193d104600c84108ccb00648ed46618032531a326c01923b1192600c97028c7700649494639803254b2319c0192ccd189600c97188c3b0064b484601803247ba2fdc019298917e600c91de8bef006490845dd8032598a2e6c0192cd1170e00c96568b6700642ee45a7803251f21a1c0190685061600c81848b4700649cf418f8032063a2ccc019241d161600c956a8adb00643194567803250d22aec0190b31153600c935e8a8f00649a9432580320c92291c0192521146e00c928c89af006490c4035803200d2049c01901250ade26b82b722ba142c8aa42b78a220ada26bcf811efe14247be422d845a135a28bc2ab054a3dc227ecb73085610a460344d9ac3a52244e6444b90865eca16fc17f08960b7a26bce2925021b6a25fc01909ca4b321efc0f307bd12ee3b29498896f1d7c3e5430f80a20c3a259c83f251d0b5e1c982d685131fec14444ab807a1be2247d1830ab9122e3bd8adc88f320fc959405f80a2017a042c559010911d627388d088ab1d2c36c444f86425c3a223c7631365110e3b191e88883102ca8e443d8ec65aba218c1031921001e1568006885f204445544138ef62e22203c10b2ed50fbe08594ac87db042ca25437d82160df21c1c10b07050dfe085837e800b013400243b78c8e52421d7c75d2ce90e763b7864887371fe4b1a4399852651221c0c83f24ed06ce41e81b286ef20fc2e6436f83025c521abc83f2e350d563f8965286471fc4b2a4317807e486a18acbe700010c4e130957e861f03b41f641f98a1607e217cc31b259d0bde0ad815910490bce02c80550b2a5842177d0710a8241da176c05900a6439c7da854121c10ba64d3949324f90b5e16b82550d610b6e0858380858f4c0408242c18216497a15fc66907510aee00c97030bdd0a8e15588ce84fb00646b3405f8992017a039c03900e5092606f849a845f055407283152495082e35185ad17950826405883a8113022c0448726840b13942c240b9855a02e20fcc0e52b75064e26584d3236504ee01d80391e9902ae32f92d081531df44d4894b0ab20fba042c4ef0efa152a041c25707220f1ca3f813c80ff0b6c16c913880eb3f0c7de82d71f99017e01e941e808f0b2416781ed044101161c68c8c80330064431885d04f9010e3ab853280831f6c2b0401f86ba425200ccb2d040a010c022801900be021452a8a6b050a034c11780ab1645006651c8193003e092458b82050f12212441e801900fe010c022808300ea2c8c3f8804114120cb413f87611cce3fd4151886d21ea04ec1aa89bb137226dc05489c523c2277c56d86252569010603a8b230326092458b82050f120104022804703f2082ca798b0513ce1dc44d486bb0dc2) (ReplayFast.packedGroup 6 0x4cea5b8d0a7058642ca5b0cddb1c9a36cc50b8e6296a737f47a08ef505863b123b6ce531c6a1e747314217842e1db25a8d0df217227cc87484c9169700ec99d4b47a1a61e8a5a2c75d0ec22d72012c11b2b560d3c13d8024914f34bc37188a718c52d065f48c86967f13a4a6a871e967332ec2798d20966b139429847158e2a0a1446c4a2780024f5451384c31e1d2cce20f81b4961316bc8a94ab994fa4f545848ab8965b1df4b184aaf9ec6517c7d649e1abe6364a48fc773059d0b7606181b081c31cf4b51407f93c2038203ac8d9155e01fc03a82dd123d248685990831ec6248444a95ba96530a9c84c4b2389924702021c74500852976a588b16945718dc32a4045962e06944c7401593fe052c4f9923f02762a0450c8a2b008a00524e5c14b27ae007e91f8a5d13e62a0450c801f1396429a58fca5d003d2c7608b941102912c5e39f874f0a5d2c4639f874f0a6d0b7616e912e823b1f8c3f0811c961b21744318610961704349e04a2b93e62a040268a2a8b9337ac72043918d32397c71c8e4b1bb238bcb6885c90722306a497c04d125d2c2653e8acf27a9006e4f98a11003616bc86e8b05a1521e7486b485789c25a6a3cac79510ae5e32522c08b010e185a521c03f0072290a239c4e108e658c2520ca41148a43cc12f9142942328448724aff8002371c6de8159062d23e613b88f880ff01fc03a4afd9562473c83a9179159e0e3492c4af982b2495a168c73f0ea20b42038c26f00e20e14a284af7995e156463e4af18e7e1d441674aed8e864f42352c9c30d4927c637986e91905052e4f8814a80df3dac0378fb6925b0004b688d931ca2392c4968d6895c31a3c3488d44947f046c1a58a3e95bb1d74a5494b495b71dec65e4a3f91ea54a404941dd947e077256cc79d232d28fe2eb889893eb27d4829477d947e56ac3be4ad7a21e4644351918495ab00ec0a993d4959f133c26491b09437054c50d410393e6426484381032171286e0ac8a1a85b3054c0ac9014819f2afc4f990e905b242e486f8fb3159e0384850803b02aa132436280ce874f3f148b2424f874e07cc1274ad3883e0c942334ad1828e2a2a00fcfe5003e4292567d0e71f66152486f41f58ec207d24c2c98516b92b2e6fc96bd1a85222e0a9888a958f0564a6d4abf80a2013c0258fba94a3107c20a834b147e046c34b8a509547107c2334a39ab8a01c451c49ff93fe2a8a55cd1c3098646e2497c051125d29567f690cd2172426481d908704c229520a5c14b1fb2053c7f34393870e53bc1c94ab180a201348364aaf8f2e2f0a556c6f316c12aae128824d12cd2a3e5558a8e948329145204aab829a0564827879d20c1290e5218f7c95531e5c34c871f288d27fe07589fe954727fc07780e71ed12a8601d803d00723d3a54ed6712bfe2d7254bc001059235bc74c8ead11a239a254ad0d50f3a43320c9c4c50325283e507825d04ca44aa549cfed21ae439484390df029656421c9c39322de41941c8913687270e4c82e838b20950e4e1c6839322652a463a28ad8951f05340ac905c823b047428d4a8b8d364cba543c0ed009a0534af3931a950340d43ce903e942342bc3ce90ee8037006c4f94489809a284200dd22d247e122400d4a7d81da076446588cd11120c3c0c94a27807e03b45134a13809a284a4fbc9f720a529c607580ed22bd278607589e087fb10541fe81ae93e727cc7f640e181c227824f8c15313e129ae0a6923503ad299e1c6900494bb0c243ce89f3143240fc84d908921aa29561c6810294a356ac3f340e181de0382527c41f00c92916131825b04c228d48854097812e492c59f88c906165412521cf930f3a3e32007c03f1112225428895a7001e4e2a520ca35146528fe454822314731a743f34a3584a253b44b34a3384ba099487e4a2789964f52512c2a516b9288e01f93d493e73f943ce8ff289131554244879d13e5286e802879d20352866852879d217926ce1ad89b2942f132443c401ba45a006c81d4a1380a2013c8244a11809e012c7d24a0fa212097c8bf4a0d80ae09a40494a0980964c42502c03b2a6d22b613288ac8ed33f247e587691f51052e0aa8153029640da376c6fd0dee1bb46a048f980a623e2501c26f04ea0dea4ffc9ff01ca03b47bf49ff9ec603a485649fb93f627fc07480e31e8d27fe7b480dd1f6527ee07280ed01be3d2a4fbcc8b13eb44f41c6914a8783457c1e0915693e742b4859903509a6006a4f8c159029a3f724f7c05301e2024a4f6d3e12a612786a20943d1f8127660ec80e501be3d22040d00f1ea23e8c040900893970e34a1249bf8ec228324ddc7410ea614d24d9c1551ece0f2246cc79711b22e02070c0e11f651dd63ba80a293570fac45547859eba410c3c2902e934b423c7cc878522450b5e8148ff31fc6400c81280ef05ad24be0258fa6919f0a9c4674025804a024a1e0c0510781009e0a98026822b04540a448ad89aa554235bd2f7000602ca244cff3003640fa052c7710fd21ada004c153014a222c4568009125e12224d0c2ad17c52666419963890f3013401d88791166184c2dd89c68c33058c30c498f8e7e1d3c299498b80a2013c84f496792ce262c13182552269262e4b3912d04b2450a4b3c25704ca0984898494986b60d7c880494182b25392490c2652e910b4e12e82d2915f09a412341e9ae4e)))) (q (q (ReplayFast.packedGroup 6 0x34cc07686e31e5d04f63a482fb0efa09ea09dc0cf00361e5c2dd86730ba217642eb85db10da1c540a588190c12182c41984570d6601d4078953113de1124128841d083e019451f850303b25ca4b568a91063e15a409d801f152504ee3cb886d1066206409d88d9038204f40eb8b450326233443c830f20dd04ee09d8af314f904ee558813b01d62ae20ecc251029614b411787490eaa2dcc3b682ff0076099c94c824d01db03b46998d2f03b21b8c466830f1e3909366fa8ebb1cf20d741ee422f882a1074128814b15165aa4b18929914a203fc041822f1a65020e50c8a331502020c5b8879d214508be1178a7101d603b44fa90532b6e44f2117c14b03ae231c46588cd1166545c0ee81ef20b24144362904683df1e7416b907300760c3a0eecfdf20da417449b9078838303ac076915c82f32a2c59640cf8382006c0bc9309036e033c0b389991a0e1e5c22b81dd03db107492f41dd82ce26640e7867310da1c5440c841d2d261bfc07f8b528283006c0a041c1836e033c29889bb09c2059c30d950b105e107437f41bf90da203c339845710b506de00d80258f2e00940a0c45700e904f683a91a1239e45e408482c28277402c58489f682034eccadf85f0819f006c0d64097a39a458c3ce91d28103052c52a81d7118e232445992f72a2e1e12037c06f219901d60e585db03a100c669d848f13a5009607a93f28037009405381bf0036203c9f080d910ba16f200dc79710da00940de88290c1620cc30488190f2e1c540db8199014e06fc02985bb02f606740c0817f15a6006420e807500621f942e9855d10f602044ff814b08e62a84298805f00364c2409d831111960e3428e879d15f902064ff881902960d2c0f689671426020450883110da60e349ea879d16450206509896713fe4c2430682ff074e0f1c040813d200e299c7ed403193fe10742f880310fce2944b4b94e10a62006c9848311071a1e741c988bf22f100c64dd84fd00624c24adf8dfd00be2a1c78340758f2e009402985570d9100960cc8181004901be8108ee71dd63e2c8b7822f2221009622b802480bf28d45204025804a17642f081d2804b4c64037807f0f2e00943e98715105e21ec33993e11132216c39e874b12d6186cb1c809109821384555824d0a5e067455f93091486017c5084025804a4c64037879702f606740bf841d10da210c33993e12ec6226469381d310b600640a085d515a21834225861b2c725b4cad5824f09822aac5218097261201d204bcabf00fe033c02fc2d927a900c69848f26804b182c419860900de05ec0ce817f01fa009402a81bb028e175400c80930062025c42193e103ba112c02f824f06d609ea04bc14702fe107402f87490eaa4c24181889f1de9017e0bf8ad1038100c60bf819d13761f9c0e0841d0061009630588330c12206498c85bb03a6174420e841f004a052c40c807f02024c240eb8311071a231c3ce8b7f1166025c3b44025883a03f452e853113761f9c0128057012609440a5807f02022944b188031070e2b1c02f41c180f605ec0be8019006a1f9c0f981ef04f504ee9dd81d702b24062040c03b02a6227c9ea915109924522037c4e50f2e16ec2ab93f30d6615ec9fe8077010e036c417883310520204ad086730bae07040a583fb00de0f1c20e841f02750f1e0a5923f216640d47f28a17215504ee40c8503027620640eb88c925ee22d444f838716f202da09eca6b158e413a09dc2fd16b20d2c1c380b794d6017c82c8265158d01be41785d7029607044148833103216ec00c841d083e1bac91f813b16c249049d083a7247e24bc28182d529e22d6435c838700de02dc09e8f59054e40ca05bc8bb121a0f1c7b280b71f5d1bae40c83a705fa2d641a583870a9322fc02fc1d714d6233482d906100be41021fdc84707f61af492040818f2e4ff42bd84e50d66155c0408457105220cc417850303a64c640a38b590dd63eb485890ab0a922aba040c79727e605fc9fe8829106620bc2bd850301b61394359855708ae074c98c814716b20204375c41f074f2d6c1858b9c810320cc2dd80810076054c45189d9118e2324465898925ee22d444f884903ba198c1268d3315560e9c55f86eb11112d6617e93a326e2498492e80e1006658c245acf7b2bda3efa451d15922824594028826509924f5205bc8b511724bdc45180b706162fea519d0e920760b0c866438da2fe41fc8d68261071914768d6851d23390c46857913f1f02453482a831101ca0e3245fc261158d0c464b3834b146501be5ac806f06221bd49b646a7a8c61a9a27ecdb31bb638ec72188bf1cc50b6650d82d8884b13f45c78c6b084a30f25c7c4fd17612d069d19637246e519a4f8c9f116812e266618b890cba196c6514b899956197c6784b85a5064a1c01b49f793ee402a5c0d1a3235e453a46cc8d921192dfe7ca879d1f41143e2878f910a123e5a287c50f0a2246da5bdc73d0e8a0bfa5bcc34b27420eaa50cca1921712dce6dd8dcb0f3a37525a2d00d0f3a40b206fc0ed01be3f5257bd14723321e748c7438d871a2b1a46cd08b0f3a424a455c15320311c56417886c82d72d143cb88ab15ee236438a88410d1e26bc0b58c2496a327cc99d8a18820324bc03f923f13e6040485c903b219a0e345a84101807648fc497807f150228640808b71152a1e741c690e3098a) (ReplayFast.packedGroup 6 0x1f443ec859d0b36023c0b2883b006a0b5c0e5846704120a4c17a80f0865734f4032848f03950b160d7803110ce21140d885e31a7a0f941f0841105720b1419543e59616123c0e59531042e0f94418882b2ea5123e211843b2f1221444f3894b13c620f42bd8cf919aa32cc69b8c7f184a2f843fd8589160602142ac8f1f0b8a37c216bc43b0ad20b5a0afc675086e14d40d881af0992028c27d850100ca5b2c28a81ca8147211421b81b1035e19043ec859d0b361ccc08983cb0ed646ac233826703d603dc01a80bf014621b40af848e899310dc0d881af089616f418d82b92a620fbc264444b90ce125a1d7cb5b18b634f469b8c251a5e112c3bd89e7075e311a2e9c3cb041e1daa2e8c3cb29ce1daa2e1c92b08cd15c621385708b7b119c1eb886c8b672d6c62d828318b634f469b8c250ef627422bbcd3d18b62f845ce8333085215c668c828919f115a65f08b5b0816316a2a4c2b908cd14e61f080308a6b060433a452da4be4a8a295c0870b05147601781328a2b119c288c3cb24bd042684891d120fa04248e343ad8faa1f7c1d641098212521a27ec42924f113e626f853689c71c042bd44c9a4be072a260c9011095057e03296cb039614040af81130126104438b962a897b01940e54209aa62072c233810d02be03dc1048277065a0ae4208813284132114919820888ab201c22a44a7848a046a24ac10b28f50e660d880c323e61f643e8886d126220ea149c7d90fca138c96c829d073224aa078c4fb108a1dbc078875902660a4c495448f88ca48cc436444f82ba22b2225c901109d028e3d480a288230df4a3387e50cfa1902195c1b1017a4edc1f68411006a166c32040a38656028a208d3b70b850fee00e8c3287ab1fb46ad43d387aa0f4c04943dd9886325c0698c0a878f1fc48ee882287830bcc98443bb8ef65e9a1d3c77b2ee618c21cfc68f10820cccb5891e6872721043d2438d8aee15c4049438b84be1c0a1b5c28d0069082692f810b16160e7c10440a38f5e028a1aec4f312f63b5a1a7c4f312f628f218fc78f1a7907be0f78c5a86232ecc97e8c6c861f115c23083ac83df07bc69e430386ba0a9c59d42fb8866073a17cc0010a2214246bf42f3800211f40628b1085b313a427287ba85af2d6c69e838918b60b4e6238c2484a734943158d28849b138459a42398002133c2618f1a846f142c25e41f3828e08e408d41ef81a630920eec8172f3107665538ae5090e29e20ebc63705e5064e93796028313162c95341798c920eb20b5c83d0ff24e04962414b98b62e748e28c24827347b43b3401590ce005469b410398ca109c61b40b798ca10a45d54083800211f4aa08e611e5a362caef8e02804b1d74a4f401b8a6a13e4b7c401588c6006c0d08015004a1e5c3e786990e7e006ca5880b7288e041caa08461000200fc3eb874f0fc21f8c04185db0bae544c547841d00be4f5205bc833167d020e32180818fd6195200ac797010221b400a84e92c7202341dd8726810320cc00a406fa46e10841c24015802a0b4c037801500361e5c436865508ae0684426406f802a1e5c4368457101e01bc2ed816310b61cf43a597850fd501be3cb801510da19cc00a879710da203c22b885b0b7a1e52021c3510445005642e8014803f062431c40158036105420f8457083a06840d481a7004a20bc41b88090c1210245c880150ca2165466b928b0cde094c0c4874309da1d5c3a584ff10ae073cb1f8495006a017c2ef95ab03e61b5c17f8adb02d6007a00ac01b08ae068403a8b91082a107c20e8025035227fc0d3882f106e182c40486090c8a16ec32a8503002a1d043a487530eaa1f7c5b9876d0a6621ec9dd88c7119a24d44598957138e010c0e285df0dae01bc44f844f05fe024c1a592992c62229c2348f2f1e8a129c78e406f97023bb4ad48ee4808738146fa879d1bc500562818415083e27fc4048609103200540e7963f0baa051c2ef81790fce56ac52180430a72017c1a781f305fe007c0c9806f143227cc4c58b5102aa4af4490890b152a1e74126838b21e101be50d81d727aa2324028804f00064bdc05a8f78803f290c4ff806f100a0b5c16c81d71192233497b83c1134a0c2c0ec87132579005603a841513fe202430488190b7607142e885d72482052c041852b002a0e1c545963100be02040c9801f1396075c028804d000623247ad906925ee56f2040c9ff072627d407f8080802b052c4ff80b7247e040c58f80148107052c20f8819069629444b38a1301fe08dc04181d727aa231c46588cd116604e40ee84d3098a07bc8ad40258036068401242d79ed22ca485642d38f2e4ff2161c6ab2611094e3378410849f20fcbaf424d82aa0b4a11bc8190da508be3b0871a842f107c17c420584a651ca0ecc4d3159d070627c9390837f1a2410241b78e32085a0c2c0530d8105063b19038827b1d7c28a4129807604a209dc9870f1503c63b8818480e7039403940ed82161892067c7570b6502de2a480b68037118400d409f8f2e1aca00dc0cf0346033c3cb813b0282006c0df886d10aa27b200dc0cf0282293c0db80cf028203c4029860b0c12024c419882f0276006c22b81cf028e17542ef814508ae2024a988449083a107c20a813d013e05e45b9876d02a603b204fca91013e08dc17f40ed84a214b40bc875516e60bfc01d92991a5e)) (q (ReplayFast.packedGroup 6 0x38ac71e8d6911a23982369c1130da3526c2ab8474891f4bc424793068d93149c4c6415d82ba056c71c46c1ab723a5a0a8ce5702a2376235fc04f009a377a359d52f04c6096cb47956d1cfd095612d82551cc91a9e30880048d4b49143b5811b102a5e72330c3cb0ed5192669d8ae50dca2ba230cc7470e7e186231fc07d00f64952102ce2f1bb20044000803f2a26221c47196d10409053e31f8e39029e376231fc14d02b2379231cc25d21f118ae391811a8c4b042c3ed833d0231112e2258c508c33176c16c86188c1b46b48d3881f22e5131626284a9275a15aa1f3c08f01220f9a045c08b2751178e29394fc8bbb17748a245e190b2119a2efc4c3099a3c4a1eec3dd1931177656c918c8bb31fc4a4a88248baf278471945d584ca097c87f45c58da257820aac15502b222aa0aad0bb02aa3fc2218cbb308622df22b3c5e900b2159a2d9cbbd0bcd16660008dcf1c4654ac7994539828e10dc0e94179828e205c0bc421d80a2012c29c8fd11f723f3c5808fd28113087436880888a2f205c28b458f8c1618240494517828e50cc43d41098212145c402457792923fe41ac90108ae30af4104454f988a33a229cc05100963f1a29ac4d10bfd011e3b980468a031404bd141778ffe05da297cab5156620b21d2c6e129d5064e2148193074914b641e878904fe2602052c7e90e2e0294270883a8a571d7435343a78b1a0e9a28ad287251111fe3fd87fd08fd13263bd84c88a0321fc4f48b0685671d84185827f056513ee3798adc82d71a440b544d7a70a5c8a264c7fb0cb64d8a260cd0f1822333224acacb2d7d123e9798310822b074c08a81d08907058408c447f8fe23072195d1d70656505a05dc7c50f7a1f1c05d862e88ab2edc0698bfc889733ac0698c1688632dd40698bae88232a6466043f586661a921f2c58907250f0e2158b84875f1a4c2c789c4873302ec318432b826a509a0eac19503aa1982054c7930ebe02a205dc841017504f6277813c864310a4bac83f4863f162424142f5900e1fa4a4242d781c65a62163c433082d0b164018337138904e62148139139109e63b391ed09f9092e32c8cb08297052c69e41799a4e05e2116ca8d045a288201dc03b279210c210ec4dd2b1a1afa104c00108fa263a0dcc271043904b6047852a82271f3c3eb883a8223039c1308110813b027463041118556224c1514109a34a44448c08f8b11a2466a082c80b092903c619e837e81cb0aacaa240c7ae2e0444a6540a3820e2e94a7c8da704f2361a002c0a3000a000423e86b1003206bc0d880e5018e2c5c93383e30a3615bc09780110ad23b5471e8ecf1bce06e470840e5800200fc34c869d01820f0405e8e5b1e66388c28d856f020e056c266812d1bf60b1cac295a50b8a0e1c1288f170496135c03640c780ca19d407640a38d56001600280f1014618540d78b0b05f5028e0bf8005818e04144408005035e04bc078863f0bba039405140ed83a2073421b8b0a818f001407881af036203b40639195232643140ad810506a204c40ed88cb1212028c98480c3092e20641f0886722da55c41e4838704a209845858093228e044c45840a3836206bc07896432546028c585410581e200140d7852d0361031e0768005035e03c42b48351092e20641f080c721da47448be815b03b6231c46588b3121255c41e4838704ae0994585913b23a6488408440c781e200140d880ed0ad2125c1f08867018e4d2c0d7812f26122d6c62d80bf050633e469e8d191a6e1fec3bd810507d6188c42989e7240a167c3488d2f1a661c1c30040c78c7e18f4b2184110a02240c91980c7246e1154a5040ed800a06c40d780f1017a03044388b0b086e074406c821704120e8ca5e40e581da174c29c4005830222040b682c5000a0394225818102fa041624b83e107da316c69e810502620b5c612843728025d3c2de83b1246e07ac2cc866485af0cdc2b84105a6c216ca072c00506a20b140c080f1261243b48e8849702b620641f0917d03b6232c48483c92ae2095c130826504ba0e1c89d916323a644a490a946d0a9e0c843888a0c800b060444082c50ad203c48ca9193218a05ec0ed88cb12e615a466a84970b5216ac8c3901f0266497c0cb8165000a418c7c4916d020a00e40729315231249948cc42c585ae0b140c08c5b27ba2e742d38cd52756219c142934b19f234f468c8d37196634bc214878909e6237436d42d7858a0604078930911020d4487691d102b6076c24b88cb10320f84484821722fa0f0c1e4838704ae097489d946d22510b160c0816d058a4f742bb42c5830205b467c831f19f234f43fd8c7f1a321634278863110fe27a476b8cb285271bcc3bd92b51d62279c1da89a928e2119a104c31b086a16f2051c1b100ca06bc21b80a30396140492f96cb0796119a0afc43707a6119a078c0f10b4619d2078c0f10ce9044e21d88fa81e314d40d7815f161606c432b803110ce0b14078812f07c204c4208811309f647cc16e80bf0732161c3ec859b24664dac01a86e108fe07ac10996ad0a5e1b7c3ad820908ce0c241498cfb18ba34e46138d3515c21ffc4208adb0f420cdcbdc4293994e13044f389a9006e34da104c423075d044e69e80650396108c21d8ca710a234dc4f389a916b632cc63f927b173903c616281af161600c443381b1065613ec8f980bf0226) (q (ReplayFast.packedGroup 6 0x1f843ee86970d3a1f3ca5c8a3883ff044c9ea40b98fc60b6c05c41d988c6000423e874f0e7e1fac0d480ef00d21a6434d800b0f9e003c34280151b0a1a5c34e8ea5083e017c1118a9d03b2014478d94b32cfe29ea0ecc1130347000423e95411445061675c8e970f3a3b1a0bac6990d363614000803f02cb1c4c9ea411382a605646de40699066002a007c8370017000423e86970d3a1a6c434800b02260574034800f021e2e940b2818508ea05d458b81d9032e063c28d89fb2612025472d8f251b0e4934ade41858fc60234139837d2dad05d6007819b00d10596034800b10d2068408986d1000211f434b8b1703b20062034c06910d2002c369406980d24b0c005811310d2000423e86970d3a1c4458b817507b2137417c816503624c24a158e5b1d8639f4083894082eb21a4000869700d211f458b81d92586002c0ae881901de05949848f331cb63c9442e81e1000a232c2dd89730a6905960b2841d00d221a4000847d162e06b4961818482cb21a4034800108fa2c5c961881903461af2034c00b02ba044c000803f0fc6003c0b2806908ea0e84364808d04a209b413980e706fa497c09981750d7e03fc1f185df257a22e41ac8dd903fe395a1acca2300010be63898a150cd501a63a887e302ca1014007800b02ba044c43486970d3a06940348f0906fa15a43a4406990d2002c007816505f2069408987b515d60574ab2812f0a8e28541ac80690d82285414f87510fc610140f088c910ba117418d92f728a2227c3b48d7886b3002c08982f907b213743da8aeb001e05940d29565025e151c50a866b053e1c440ae800106b239446b480e92a790d66005811305f20f6426e87b515d6003c0b281a52aca04bc2a38a150cd600040ae803f020e289a17cc00b02ca03bc388800f02ba044c434800108fa1d443f186970e7e1a7402281a5059e3c241be822b0e9627f453b8a312b8259641ac962e82cb069c007c00f0016044c3f1837f2a1e55244348be0801f002c43486d30016044c1838463001d02e67288f371785003e005822b01de1c444348af30e29002e00581650eb2003c05c87b684bf38acb38964516b902e6007800b03461d443f1840510d220d412f83730172000434b8ed51db239b476f85a92ae5097e3a881a306e61cfc91e400f8016003c0d28373034e0b4441a8465085a0f5c086815105f10436086825e85f305d435f83e30bbe0be212fc7d70fc201545858547057a16ca0b0cd6b090235b205cc3e10ad1003e005837302ca21a4000847d0d2e1a6434e869b001e066408796d706a20f44a6b8161162e065c0ec86ab006a4c2404a8f251cfa361c76c8e910a1602e20b0c00b0336003e0058869000211f43a7873f001e14cc0b092c303620dc40c2d25f02a24c240008e5b1e4a388c6c3850b2bc505860058373001e20d443481a701ba041c16887510fc6101438883e1085a219c232856915ce1c9c39e40dd85a2000434b86e4801f21a4000847d01ba395c728800f162e53ec72d40dd8e22002c1b98869000200fc23e8697020e20d40078b1725864c247998e7d1e7e056c12f86a315c64f52007c1a500170004381800b02c2114c41a85851cae36c437f8e5b1cc213342cc80a10a4a06146b48e2f1b2654cc12c80dd001d16660008e57099a20640ba8dd907c617f4725458588a611840da845310d2058441a858504e20bcc39145858016058438180a102ea0f8c2ef883512a6041c000803f085a4c949ea445388ca20d42298161033e000423e87510d2e1cfc0d082cf04e22a7222cc0010d2e35d473688cf1dbd114e23287030016058408381a1106a067c000803f0ea21a5c39f82cf04e22a5c359842d0b0a05d435f83e30bbe4f52073c1071c66039c6b442f9a64a000401f847d0d2e2a7413ec10727a90586005870310d2206422c82f90b3206b407c92c3020e000423e8699261234cc57a9267023a0584292827d00da0af4000803f12a6177ca1c85a925d10be643482f9035610b41eb841508a65b6442e889f0dd5116640c871b00010be643488190ea21f8c39f81a9080a1c641f08d31247a15a2005c869000211f4388800b162e1164391870105f231cc3adc5a90b5e3732391c0010d2e0764355881916de03fc98487231e651af69848598801721a4005845888bf28ac0cf820880170f84000847d0e9e1a5c39f81a1033e14cc005956503b21af42b44081800211f43a7873f0101116643488190ea21f8c3ad83e108be0f5c22c840510ba1bac38c889f063615a23b4c0012a9a551470d475b8e2248a40778835085a54bc4348ae70e2909c6000847d0e7e1a74138962481df041c72880ef1c651d661f096d68ea7000434b8a75153e121c56245df8bbe00023a5c001007e22149ea92f71ca2381caeb8d688e93000423e8e3d2c5e35d4af18e108e8319a4585473d800200fc0f093d51192095497b8d6f1d4607e470647279c7a056c76a400b8e2220640008ed51da235d40058dbe8e47488c6e7471b9cae36c4a958e068e33000476a8dbf2a56384238ac7031032000401f92bd27aa25d472b86ff26251b0671782571c7108ae36095b904b639aa0a8c22b02a105760ae88011cad1c4e028804b1b411c4600084cb099a3c82381d5592ac11c0640c80011e663c946e7800b1b0d1bfe000847d2a191bae40c80011de2370ca958e128dcb) (ReplayFast.packedGroup 6 0x8e40b2814f1c720814715414580b208e4000803f0092015400893d48147000473686a31dbd02860058833001e008c0218001007e11f43a787e30d2e1cfc34e88690142059c0a2815506fa50ac137965f0a6e12fc14f95410d5606c49848ba51cb63cfc7618da7014627ec0ac82651411055600588690046055401181450142002c355954b10d220cc007800108fa2c5caa0803f24be4c240088e5b1bf6283cad24145801602840b388691066003c01180431032000423e87510fc6066c20281a5028a0df41f6826f2cbe151c25f8a1501e655042c78679033a0be497a885d08ba0c6c44f85c8830b4f540b2c16504ca096474141659d8e095c74a41458142002c92f802310d206940a2815581f61ee49f9407380023b7c6ba8e11099e01ca0a2c023001e4bd451786bf2a96002c4199325029e004402181a301b903e60008ed11aea07e470840a180860724011800b008602840df8527017300640d540a1801e008c5bb80432a921f8c434800b1066000423e87d70ea21cfc34c869d2a8202e458b86ab035e17e40da83c101420a7c9188e7d02aa3a4400884aa8173000423e874f0e7e02e4299800f00462ddc02195490fc60b6c434885d017e194403d851b01fe051417382ad0cea397c6e8810703bd02e60058833000211f4aa0800f00462ddc021954910d220643eb87e10fc61a7434d87cf0caa063c321950905f2219c3f182db000200fc5e180b91d7239dc083825d15f101ee05f819f0239008e02187e30046061400780f906fe0df4000847d0d2e1a741799267025e087c03d851a81f3008c0c286970d3a065c0c2800108fa008c0058b170d12010c39f875105962d6c161800f02ca0614011800108fa2c5c58880f90016010c933856f10661f3c02f86890d325a4c69995e504f6089c233885d08460b9c97f84cf04cd05960c280230d2e1a740b2819785e6088a0b2c00108fa003c3e7800b1066017c0218185103205940cb8db11c7238f42d789b2832f010c0118185001e000423e87cf001620cc02f885d05ce119c211954902ca2c5c3448b110a06206401f86990d3a1a6c083811324ce06bc0508197044e015c01a80ff1a664a6c3fc878125fe279c26789a3111e1b2c57c85791b79065e083800108fa1f3c02f86bf032d061601180430016000423e87510fc61cfc34e81850d06149c167800f106607641be962510ce155a0ecc00b1066010c00787510e7e008c0c28527059e000423e86970d3a1f3c111805f01ba076492f81ff04cf01a415e951283ff0af411c41d980460614293804301ce003c0058833000211f43e7805f0d3a1d4439f82cf0d2e088caa480dd02261a0c51d819683af1f5c3f0865713424cb400c4197800200fc34b8bc925722f720c2c0230086000423e87e3030a065c022837e832f06140118209001620e40cb80c504e1065e021800108fa1f8c0228382830b008c10486970d3a06140628222830b003c0218023032e55240c24197800211f40224185800211f400787cf001620cc02f873f0e8e1eec342881914762f7c000847d2a8203bc01f944715f206120b2c7510e7e0b2c000847d0d2e3b647548f3f1cfa510c512402390d2075c021873f02ca002c41b886910662064000803f08fa1f8c34e80ef2a820764011835106fa065c48e96252a5e01ec0ff86ab03624c245d28e5b1d8654cc57c41ff800200fc03286ab2a664c2472d8af91d85065e077829f15e2065c96193091cb63aa47618d0712460c640ac93f4804707640058833000211f4aa080ef02ca20dc434803f0f9e017c92f80230d564c2472d95a51bf5076600588330086059441b88690fc61a5c34e837f03b2088c110934504ce0a7c578800108fa1f3c3f1837f00be5504077803f035e1aac0509309029e1afc7548d072509076602187e3001620dc1bf88692a920dc20b2c86902ca075e433857a82cb002c419800108fa010c41b88690e9e1d4439f869d02ca066c0d28655059e075cb12928b10bd075e3f187cf0fc21f5c3219509000211f4aa080ef007e0df411580dd24be053ca8993d482eb000401f81fe82cb010c3f1800b106e0dfc43487d70fc21a5c34e869b0f9e19540b2822304424d1457880bd10be063c08e85db0c8505960058043106e21a4000847d10661f3c3f1837f00be550439f87470f7603bc3a882cb02ea18240eb80b9022605920ebc655008607640eb81aa82cb03bc000803f0d321a6c03284b902c90dc6000869717925e945df4175a6e6076403280b9022605d2161d6451c55098e15282ab1ad5076634e869b0caa063c0d541c9803206ba0ced25f1616070c1d8404388c621a4021800b002a0722034c107029e0d62021c0690016010c272886903b200549b9861302c6067416141c98392010a0cec00108fa2c440ce9267023901a60ec86990d36002c00a8d85000200fc72d8f17020e0144261883710663b0c67a8f3e8087010c0ec88690016000423e8b17002a4dcc161404380d2000423e954101de076434c869b001600546c28819007e1a5c34e8e5b1e2e3aa46838f3f00a2098c41b8ec302b24af41c58cc9121639f414f8043079107660d381d8802b181400a41d988c606a407386990d36002c0ec8683002a3614419823909ca003c000847d0d2e1a743e78ea5083e017c1118a9d0226184c0b1951306b109ce000847d0fae))))) (q (q (q (ReplayFast.packedGroup 6 0x41c445403180161a5c34c8b5d07fe2ab45af40198032000c005800108fa1d1c3a7873f033600c461a86111a16011416c86552f5a21b2018c019034a039c01887510e7e0b3c0cd86b10006002c000803f0d2e1a7434d804901960af42ef80f902ba02843cb80ff0446087c91b8351025e0244128866b006a151c44280950afa4bdc28180b51b06362c2278d7281ff1d4439f82cf000200fc23e8697152e08ac22c826316ba4a14028940481f3000c00c8031034a1ac40cd80490196039c34b837300f62a5c49182bd12a6177c0cd81a506b20544288810c8197002c000847d0e8e1cfc02287bb01421cfc3a387bb0ea20b3c005869706e601ec54b80cb1246098c4368859141603e40ad8e1f1e4226ac778404980161a5c34c871f0f661d4439f81a5059e1a7434b8f0900161a6438f86e103361f8c024815d06fa08ac07c804f08ce218421182e725fe28ec6318a0124da2bea024c00b0d321a5c39f8751034a0b3c0cd874f06ea13744a980ad01f201240a840ad8d3a1a5c78480ad0dce0f2c07f825b0ad23a6207fc5691cd903e638880e70e9501ee3a8873f0596000423e869704bd00c60d38018804f1f8c34b869d02b2088a00cc019000601ec39f8747004e1eec16c80310bc602e203dc019004e00c4001800b014203e40058003003200c4050816901fe01ec22f81aa81ff139430d407b8ea21cfc01882cb0032002c001886d10b23bdc0cf807b097903e61388af1017a067c77b811c80631a5c34e8031083e2d92018c0270006006423081a92a1208e4005800108fa1d1c3a886970e7e08ac1668a9d00621eec30c82668063115c005800108fa1d3c39f886d00624ff43f5409daa3605d424d89ac8063002c3a3861129761952013c0030016006427493d324a9006600c873f0e8e00c40058003004e027405087bb057a177c000847d0f9e1f8c1bf805f0d2e1a740d5852701f20194111821d2a9203fc72b8db11cc2082c71540ff820e05d207cc0030016009c04e80a103561cfc3a380310f761f8c1bf86970d3a49d411080910bc502862f0886c813b00640188703004e000c0d5845b01420af429385df12a615ec04e82711a620a7c05e83512aae54bc07c8e3d1b62068c703409d8f2e1d4439f82cb00ca4b7446080f91c66381c720809d1b2503e638181448143000c013803100161d1c3a887e30e7e1eec43680a1070609c4955879a8143000c005873f0e8e00c43dd886d004e1ac40d5845b0ea234c4165879b00f628b417f9531014100c6013800300161f8c286845f00620dfca87806baa921a32018c00b0d321a5c38f8003004e1ac4430806b079600c2035c0270356002c34c869700061ac41ba87510e7e543c1f382cb01f20194035814300f503e63a8873f059602862b48154804f000c000847d0d2e1a7401381a901ce028415e841f083a11841118a9d000211f43e7805f01f2544c0e2871281f3177c0ba40a180161d1c39f87bb0102020e338886c804f000c005850d0e22020431b81a9060e27fc38184610456002c9d58aa50e95000e34386850ca61c4400580010d2e1a640138003034e066c04180e508ca02847288d6901ba381c730850b2cbe02644f8829f282902860ae80e50e221f8c08381e11192117497b891b0e9203e4b2f837d24be072c50a816501421d2a07cc29f2aca1da41a88d651af20fac20640e5801622da051c5110e8101ce06e800108fa1a5cb178727014629ec03940838006069c358819b004e002c34b830101ca020c6b48e3d1c0e2aa471981111c71020e0ae87510e7e0b3c077871103c2232497b80f9010624744b3874b009e35b474082a31c15020e39f87470f76002c000847d0d2e1a643e7925f00be125404140e58e7e1d1c18087bb0ea20b3c000847d0d2e0dcc54b8a9d019619ec431845b039e149492f82ff06a2198408481db11924bdc46a80e502c102b612a85631cd1000e01380b908c6000a050c00b00021a5c0278e951d0639945808e8e8007068438180270e22000423e86970d3a03bc20e841f04461184180886b04562a740a280a103c2000ca55967d11924bdc05a80b3054e5962050c00100da3cb46e98d8b046e389a036c00b0d2e1a6466e80ac804f002c00087e30d2e1a6434e81a9034a01b4aad942b070621ac2329549072a3ce47308dd3020e16b4013406d8ca606a40d2819f0cf6002c3f186970d3a0c04435806d00ca02841bf82232a920e54a458bc48143116c0e8406d81de0694381819f03521c443a8873f053e02f4165851b023a555c07f806d0142065c0e18466832f06940d4845b1a620d440cb819d2a4e36c40d1c1e91c810676000803f27aa077c0278db6832f38f40ef8dbe814303bc3818711000200fc050953327a90566138837e82ab000471e8ed51b7e38446ce85ad04910516000803f04f9032e104800b000211f434b86992c5e028c76f89f1190902b600586970d32339a050c5d70e061c44005869715521bfc2978e3280d31d3c3a880498ade0714056404381961d4a011c7e306fe5594104800108fa3a646df8e6d1aea58bc1818eae801f1d6c000400b8016008c0508077001e1ee434493f2801f008c00787e3008605141be965f053e1a5c34e942b001620cc050805702ca016411c804900aa014c034892c828b008c007800b1066028402b816500b201540a7954b028a) (ReplayFast.packedGroup 6 0x4262ae823f0765041e3f487070ee24f0a082c17f05f61054219920b058e5d7207fcb0b06fd03e637096fe81e3060c0c840ef8fee26c2075c68f0ec61692073cb8b27190006000862481cb000424140dd80020412063c001018d034600081188197000458e40b980021dd2056c0010da9028e0008cd6814300041b4409d8002045a04ac0012491024600087e681070a149ae40818cba140203dc65d0b024b5a034c49f00d101ce3bd87811a9d01be4b6856a80db153c6ab406b89ae01a63f9805f8ef25dda027c6910dd20fd2024d49d1aad01161e580f08087356cb648cec807f137496d403b8cb60e9a018c7890325007e3f2801e804f11340f94023828e077200cc41b0ba5003e3e8847280171fdc38540098ffe1bc2003c0eb117d000e32c893c8003000400584968003001c34480070d321a6c095800906020064000886b001d0006001800108fa2c5c7968f1b1e86142429f8c70803319fc00340098006001c34c869b1cb6041c004867f0256000c79e8f3f00023c9426587470e7e3c5c235853f00321e5c3dd856b098a2544362889d1d22573450a82d501a2369a00cc003001e3cfa004c00100063c94265800b007e1a5c34c966509d23aa41ba92551d8609b4748804f0625001e4358009057a0024340800700161a6434b871f0002003c79c85a900450026003800b0d321a5c38f8003000211f458b800f1e723cb42d48008801f002c34b86990929001e0038681057a000c79e800b0d321a5c38f8f3f1e661f5c3f085e71e2e16fc25140078006002c34c86970e3e3cfc43182e71cb63ccc0ad8001099a001c23e8b170d160c5432b80191bf6003c026849f028a1bb412c85931a7d0066001925f06a2041c0518ec31a5a235a007c00300161a6434b871f1e7e1f5c3f085ed08ee332a003c00b0d321a5c38f8007001e01b400c8681057a008e7a187e11e721f5c2f38f1b0b7e333200cc00b0d321a5c38f8003000e003c036800108fa2c5c79680098a1231d2003c00b0d321a5c38f800300023ccc79f8dcf0b5a01b2001c003000e002c03c807d0c360022008c07700fa160a004c003000e002c31f805900aa1a5c34c81c71586192446140078006016402a800b0fae1f84329867b265a2034021400380221f5c00c800300161d1c0048007034a008a004c7b90011006600c80070022000c0058001007e11f43eb87e10ea21a5c39f869d01ce069c0cd82cf004630d4013803106e65894111923708ce0574128812f0a8e0af411c85e70cd6070c444945b119607841c840318ea21cfc167800b0d2e2a5c22c82631a76460c5a740278032008c005850c80471f8c3e787e100221f5c003819b0c86000c104865480330694003c0190172118c00340198006001c34b869d285606a400c95490fc60e0c034401988ca001a004d3cb10d9001e000803f0ea21a5c39f80190012008c16780e7004e01ec54b845904c62d7400384cf0a4200c435187971ad636d418c815311ee1adc664400784c6000473f8dd31b1650a412d800702a624cc24285e48047002400c801100061f5c3f087510fc61f3c0118027033e4aac3218654804700643e780230fc6002400880030fae1d1c3f0873f033e190c02295490ea21cfc16587e306fe002c000847d0d6a0e547568edf1cfe00ec15289f880471f8c3e787e100221f5c0cf86430032000c3a3873f004601163dd85270ca9008e00887d70006002c3a3845b10b621b2004c01100060114230822b03520064011800108fa1a5c54e80e703421d3c3f097af00161954281857104724eac089800115fe0c5c04e8a8900123d82022c69d00461a5c1118351003201bca97827308c206a407381a10e9e00443f097af0006002c32a93d30a0605742b882390cd601147038db11cae1bfc094404580164eac5028afe804711840d481a10e9e00443f097af0e7e0064001800108fa1f5c3a887dd0d2e1f3c14f8421059a28e41c2805f01ce002c000847d0caa4f4c281815d0ae208e4335921d2cfa012200cc0110006002c34e869b0a1a0064358806b0356063c3f1869d0d2e1d4439f82cf1e120e0c0d5800b0d321c7c3cb8001007e01140119549045621840eb8e5f1d563cac0f88a3b0226132c664406b8032004400187d70fc21d443f186970d3a1f3c0cf864300d63c24955865480d700643f1838300221ac4005850d00060114aa4800300d3002c34640458ea21cfc16580ef0016000401f847d0d2e1a643e7852906ea1c0c05684dd27562a945138c9a8033002c286801100061d3c3f097af0101004600c804507420af411c82f90006002c04a806b186a06940cd815d0f7201ccb2f829f063615ecae680690a060594008921d06b235a2039c0190006011404a806b034a0e840d380dd020e1f8c1be800b186a057415e823905f2000401f925f25ea0282035c095003201141d082bd04720be40058ea516ee118c3dc9549072a39847638e7f020e09740ba404581220064001800b000211f404a806b008a01ccb2f832901061952039c00108fa000c00c80910d620254035804503360694072800b094200fc06e810700e6542430882f90bb64bd40a780a1945e0612039c2d10fc60df42b48edf0baa01ca01dcedf1cc23b1c73f8dd31c4e041c089825d007501ae00587e316ee0dfc035409588ca0062048c463003101266b48d651ac2)) (q (ReplayFast.packedGroup 6 0x4401a40578022024a02ac13501dd014e3af80f88023015400880e10ff601e402e855500ae014c02c843b05fa0c2418d89bf00ef1dec5a3405980aa10ec06f8b1a80ab00445148389022e01f402e80770afe038454d8011032e1b6c4f192971536038403c805900ba014c02a96ed15be13cca61816d0d02073208bc0e1153600440cb86db13ce252c03c805900ba15542b98a8509de152c43281a1033a06940d340e180b201743408155034a298403c801122e2349c0b68437087629240c18a1c80f30554008865700f2196c8b8816d02fe349c5308437087629248e28a1c80f3195c008805300aa068c0d281cd1a4e05b421b843b01c1016602c81a514c9016603c8a4d02aa2b0c0088059159a21240298055084e0cdc144816d046101e624b83d7086e23d202cc05d092e016457481551586004403c8117149a10ec116415580ba055402a81a90022014c0d28539039a349c5378a4d02da10ec8e28a20835319a457a41a794b229bc0698b2682ab1a2434081548347195c9c741278f5653ca02cc07700b201f409341a183422a6a008c0111661049e09385828023218c430801083131d8c0c44011802201720cbc429034a29ba08bc181172103865318a4b238a287a06fc05700a6532203cc181032d017657a805d10d62c6a02ec07900ba21a45938abd15364e243348ac880bb2a6c587807900ba21a4593405d8f2219fc32b80df1662015c02c97010dc2205402a80e110261f94764805c81c32c1c4f289971592498c55e40df8f22016402b80df0dc21b7452c80e101a6010453740e18082038453940df8cd21e4432b805900ae045c36f877703461fdc06f81a5886605fc5c841a39032296c524847f0345045e32b87ef0082045c52d8a490f0e068e42589e5132e498c52341178fde037e06f80e181a6007456040df94e629843c3884b13ca265c9318a5e80f301e421f8d2680f3068c54d84f300a60154598865d157a162c57a80df159201e44328b1b022e073206fc05300b2015432e80e109e616ecb0f8b2705da2c1c06f90bf12f5068e9c78ade83431294587407995922af403c805900a601f459386170bea3f5a0cfc75d0525067602c80570f1a58f20cbc4371721064e20e8660832331945fc840b16cd06262c584f1272d0616357829d09be03142ab94f5073a011a0c1c3370ffa09e20bac0030d15059616081aa802b005442f40a7814e583c9299399037a05ec84b861c81e34b8468f40e185de3eaa067c0cf083205fc7f440cfa55a1064062877301e20a3ca2a80cf01c2482c4138327030e00d4248853302ca1f4490f81c082cb12443b984e30a6503c61a6818326ed038620c80cf10fa031432980e10362124407840a98cee02a20b0c133035d0476134811c82bb315c5ab840b17b50566054868a82ab01549a440a39012028a0a9c6690ce634f20a8c75f2dfd04263028108829f165433e928a828b205431541438e0a193c2ce87330266504a095c6910ffe0c7c4ee404f8fe6013a094c33d26c902261a08088823b51b426341198ff64cc432d858d233d045e0b6803a82232e8c5d58baf25a22eca086c29106d5040e20e804481e71f4c1d540ed8f06525a073cc211a4a007462b40a990d6000a045c451039d000e431864f269604340018d291a46315c045877b0c9e194c63d8ccf0c8a03b467980e7172e32b465288691a4a4ad49c489e71a42205405440ed886e19a45cc853907b6051c40b970710d22f6c05385870fca15742f483b31a4a0ccc24f822704861fc4ad18d2081cf10a421b85890ff621a469294f30bea279c4f290cf1dde250c4d4895f096e0d4c4e296db0676077a045c64f10d2094a001c08b000633a42c58653192613c40868c651ab2191421b80e717320424b83886917f202dc0b68d57066618bc3f896d481cf022c0018ce90b160434632865319263564686865b10421fec4be887f12d227a43b38bab10d2012465f81770b965e846a7408b800619146ac810d020633a42c58c370ffa4cca044c20f06f9000e32786530c8a000c3bd8089011621a4084811101ce31e468d8c7081cf32944d3887f13d24ad4bb68d0e8117022421b80e70cd214e41ed8147102e5c1c05387e50aba17a41d9808b01b1039e04484370006043432786530c8a21a407380ed18862e0c63c8c970852196c2fa867b235103b63bd84f101da132468787f1194a4d8a076c77b271a31542148b9281cf31d466684f101cd0226001810d0ca61914044886907ba1044bd1865d10fe27a407692b51d8103b632e83ba811321a42254003821a193c9a586530c8a31b4676858b0226022468980ed01e630044348d5b00861fd40278d5523ae331424f800281e7344c3298c9909e233b4322841d10d20114021811f25f60622044c437193233b4334853907b6051c40b970710d2029c3e887e50aba17a41d9816d1ab656fc04481eb2d4e5ae2076cbb3050a1dfc21b865319321d7c2788ced0b16193c9a58d1301da3004199867b0d0e21a46ad80430fea013ca4b86931dde395479a8f1f03b619642af88c7126a12a478895bf1dfe142c6c0819f035238741f58ed281db10dc3298c9919da10741e5866110d2011433d8e451ab6066c076826f076e03cc19694af1a99044e43483d4822331d43678ccc821319a41ed87e5102e051c226964102110436329867b0209) (q (ReplayFast.packedGroup 6 0x88e75e8d58844310dc8e541df8842077c10fd1750ee603140aa81f90351066e1f68182833306640cd420181a630b207fc24f13ce4b12000c00101fd07ee13a8728804b1bcc01241e98cba0f1a0f0c9130c4e0fda096c797025907661a3957a8337066c0024189a18e43020bdc0b50c8e05d622583d482e70174a27415b8dc62e120abc59b08f505362478310828316e49fb40e7818a039a058c41b016104ee42082c4824f1d7409d4123a7c611ba05dc7350175048621c81d880031f7c00040cb908e032a01ccd4d007234a2079cb431812102c5db40e980321a92073c77300b213e49d740cf8aee1f2a066c7cd01e502d60738cce81670314164851f181a137c02e40b18cc20f2c2a4409b81c655e2001c79700050266690864719c901be08781b080cf1dec377400d92aa2544470889d0466003406640638f9210a43e287bd0f8e2faa02fc7f30ebe1ba402f89912dfd0186214830b024d00f69ea815b029a4ada01cc03910d634f201cd3ff00c2300401e80391ab231b40678d5b17661eb45b54061807a31b414a8c011ab24a54676858b0d1e20fc61f93ff09b2356a01ecc011ab200f469e803907d233b42578b6b06660fa42c585030d1e20fc1418061121e24a4a3c83f7084605b40318d130fea01ba031d7070225018614182030eba0ccc4c988e711fa0f142ad82a106ce2cbc37a86f70246018a01ec0391ab21d749ee841f1a7a2ecc1428c01066600e40628ced0b161a7c34796e52d8633140b6817b24be13cc23c8133122a25fc04683f90c62011c2118657061900e601c8de918da326404c895b127e018403386a318020804350803d066600e414f84f119da162c323941b2552055c2d8851301d20d7c26a8b2f110a4bdcaa680b30136246204ccced1802018401c8067193213c44bc86a303f61a8401e8333053e1a3c41f858b0c8e269c8bd892902de05c404c85c70b8222340c485b112c2250ca0d80e92a9a2cbc44840999802018401c8067193225e48bd817102de0ccc347883f0b1624a44d3864709e21a8c0fd86a1007a0a7c04c81890b62134c4b08943283603a4aa68b2f112a249c439888d0a7e1b0c256409998020184199868f107e162c494881b1a7a01be4348d5a80cf326403780670e721cb4600833300720a7c0308ced0d1e20fc2c584870c8e10f49fb84431b2224a40f4899b0b82206c4a289630a26055c07481e10a69019e033858b19d9019e60083330d1e20fc0378067125101be4c98c9927ee33b2033cc9900c21a3c41f84f10ec6220c67684870c8e4fdc2218d910f62266c26a85c1128a144c07487990a8601ba01cc0391931018e141840b0666080c3b2858b111222540338063056a23a447388ff0726243c1b09479103a0e3c5a5406380c602d2033c28308160ccc101876508821b340b880b480c7102c04c84f7043d00e60338ced0b16018460084870c8e2dac1018063088636443d8899b007202c44b18157095e31b45978333073e234c2e0893880cf2dac64c8415180233b4101864700c610f44cd816d128a258c0a0406199320184600868f107e13c4676858b0a32121c323844705d249f49ad8993133625e44b1917b2552026409080670b7e1704236892906660cd4597897680cf33b432384f100ce155403087970b164d6c2f982e90cae05cc0ba918282e7162c174864726b613c403384d124fa266c4b181570ab217fc4b789890cc50186676817300c221ac64a417399020186600927d1336258c9548121088e264c4bc917b0132121c323858b02ae0ba49ad84f100ce134407480390ec61a3c41f806102e62cbc11192e7118a08820b9d27d1336258c223899312f245ec323858b02ae4d6c278806709a203a401c954d112a2cbc4444061980249f44cd896325520484223899312f245ec04c84870c8e162c174935b09e2019c26880e900721d8c347883f00c2088c462822b2a9a225444d89590ad6150c29f8173110611b41438872845720fc347858b09e2121c3b1844705d23004323806724fa264c4cd935b09a2258c4bc917b01324aa4090806104462314662822192f245ec278883f0441088e074803912ae225c2b580b30a8614fc441846d050221d2110c54302e60a0c44141578b16191c24392a902ae16c210fc58b05060ccc22083f7122a245c98e887f23ce16bc317421d8c46479209dc7f1107a1bcc09d88bc841f0c2c1e141878536061c201420b88fa0e920a7c809029d08262c6865b02d508162fa85890d221ffc48341ff8f9a57e20fcc28d2d8907ce1ab8961255107c64ef91f883d34c8c2d841e1962625c20efc3cd042a1daa04ac0950265041e4038106829f06040a741dd90d6071a0ecc8112355075e06a81bc8393102c09c41c78cf61a1c3428174830b55fc9ec87a2802300440c24175802205d2054c0110151056600881588387004414b410980220422067c011019d053e008814e821b004408640038022000a0e0c0110d4d00160088004837f00441c641bd80220f4a0afc01102bd007e008801e83530044b4041a780222b4a0d2c0110bf5068e00882ba83430044332419d802219320cbc0110c75063e0088632830700443004155802217da08bc0110b9903e600885a681df00441a140e18022168a06fc011031d024e008856c80fb00442ae40798022153202ec011064901660088522806b) (ReplayFast.packedGroup 6 0x6946ac87fb0092089c0048bab00da30dc21b8223255e319405b87670b42278c18491eb01da05b4041825d17f103b66868d3700da30dc21b81a51ab21fec11180091756012411392af18ca276c06480a31a4616343b389e323d627944b485a10612279c05b81d1039604d41d18339197e173c5518e4508f215045b3834b0d020aa488840a38cce0a02024c28f1a1a088c0518d0d0ff600245d5806d186e03b419f8c6519d2094c3b3804913ca25a40bb40ed97f2028c0048bab00da30dc68680ed255e3192076c7fb107a1d9c199826d13c9028e68687fb109200245d5806d186e353c40a843723562fe49578c650ece0ccc09c89e504f210240c8816d01461f4c06080ed1a8e0e4c2c48ce881db1c24b80939929d5030607683d7037a030412781b081db10dc08d813f034d028e68687fb00122eac0368c371a9e205421b92af18ca1d9c4f2896907664c7c09a8d5727d233a2039c69526b100260368c371a1a03b41e582311a9e0a346ab8ce90bea00246ac886d00e60dbc6918119094a32fa004cd0d01da01b461b8ce90b1208c46a78811085e218c7918121197e028c09a8227001103b66868bf9034a356465f878700da30dc9578c6501da0f5c10b8b6705061fec1998841040a348c2c684f3046a351cb028208846b1a3cbc9420580da30dc076880b086a0f5c0ec81171a6d03b66868bf9034a35640368c37255e319419988411aae34dc1118cbf01da348c0c0864f2cde33a41028d4e81db34340368c37255e2fe40d28d591aae088c632833301da13ac10440ed997e13cc686858d0f0e2fe43fd8c65066621040368b6703220a0c1cc817102de03b439589c513ca2c1a076c2d5186e2c5458c949701da1a4c34a8d4f10ee21cc12288e3119608d40ed8e2c80db01b4147cd59034b218c69b406d80da4aec036817f1a1a0694691865b0b1a20f4401838717561e24215885313ca10cc20a8561065e501c6a3812304da353a0d2c06d034a01b4424818d886610540c68467011621b209dc13b13c9088e32f8cbe80db0e1c03682231aae0a364348d3682ef05dc65f406d870e21740364009894a1e0c004419590c6217424b418d88ba0634143920d2e8e065417582950c2a072c495814882bb315c5cb815d04762f6a144c7c303610a1e433886b092d0a060c081d084df300422a8bba828b05145b4416782ce19e2135c7970db105160a28bfc845b09bc11640518dc634ba011c33d0046051c40b85ef00a209ac1e781d30be217ac06a867884fb043448f427b8f2e21b211bc033005600bc18295c7046e036213ac797049d09ce1ef80d884e34894a0c8d56841308246a7426da78e33a2133c73b18b5099662a8b5508162f52131cc6317e6102c5b14261902a1b5a12fc64f2dda5baa0f5c1eb10ce1c1c38b86ad2d1201e42de425d8796391212dc669039d005600a93d2820356fc40b85e909c2040212cc2f727b103ce25780d301e5095e501822d06f509560c9923704a70cf498f4251ab4a0e5a09dc68f027509260a388170a721c942f8423f8f8a1efc4c0421d96d205860b0830b175d058612490c30f2e058422d821d049e02860c6884702fe15840d787db0fca028210ec24902c21194861823f084a43243bd8baf04fe1e5c12487611d3621b412792a5229a30ec63482530ffa08744e84249847e102420a90c90ef630ec6238c6882c31e5c861829f049e09242198467125610cc0c6817f067e0582124c23f187643243bd883d218608fc2128797049e1d84a6087fd13ce2e1447588f113521b843d18baf18d209fc4de973125a6274420582271aa205b45fe81b1021602bc15881f728ce1b74660969704923522127c1dd10d908fe14f90c3175e4abc864883d0efe0c2c3b0879701f62ff40a28251056609542148333047e51e4a2c8031136e245412787a311e24c34a184255a55e31a2128c14511ce08fc6344145881631a207dc43707960cf45cc841d0326101c23381fb10da077445886d900ae185c0d880fb0d1606ec0a28f3a8497105416f423f850a10a43c487c0841b022c41d40458ede01142038661025e084c10c815503ab51340d04163ac7e590411b400196160dfc00081632e8106661a28400818f14740c740a39a2e092c67b409d896a204a049c70f0331012e02582d681170f84230808b10d221741eb845b10ce21144158831106e19bc0728005018e18dc04e92b12a62024a04ec8450cde039400280c70192195c3288cf92f7a34f463f8cb3184a316c3fd84ef084e1542045c46508b620ac418818103aa0f5c42281cf03a2027407280a325164344ad5820d00ca022a063c91103a5024e0ce8093108a031c0d5417d9aa20fec631407d9616072a028c44d0bde08fc03e817d01ae47f2026c051009a173a068c16301a104ee2c4813a84830904936415b8ff2056a127c27f11d6141c159424984fe23c44b2853d05c5078642086910ff20e6c0b589c503c1090610187650506102c199891512264c7447588ff23ce4d3415093f906ce133c1308b4a847320f44ef93cf125103b634887f301d904ae371812a8313062485a40778ff6197c03b423789ea1124120861c8457070c00940ff8cba03fa00bc64b124a005a0f2c22b03ca43642d58fea8023107c00842338c06181c02b423187960cf440a84352ded08b615c86d8845707942d485af1fdd)))) (q (q (ReplayFast.packedGroup 6 0x17c0428d55128e0de44db80528097031c694875f009645ec676404b886a012a068c49f094a475c6aa404b930649bc6368c0100962dac25793be809725f44cb897f135213ac20f88691ab611c46aa400b98fe002c4318c98804310dcb834017883a2e640e082750011002e63f802118f21fec0058c0b018e31ec32d858d002e06942268869192e012c95a81b913ca2f044b48997067a0cac63a821324c5012e434800b18160694226801705160b540108c79018e31ec32d804b1092048c0ab8c71210a089c0688593191d06e64348c970096310c199800b1816069422680170516008463c80c718f6163432d87fb107a1dec95a823902d627944db8c8f26421cac96541a59706008463c87fb018e31ec32d804b18861d9c4f191eb13ca10a400b800b18162a0c53f883d086e107c4348c9701062f04a578105033e3222041c58d06664c8404183af26cd005e0108c79018e31ec32d804b18861fec0058c0b10922d3400b8b8303922f0443480fb0209005e638886905aa031c63d804b004221243c384f301a2041464b804b18862d34141802118f22a0c53f81f50076480c688811902e205bc34986950bea005a025c00b255e302a010c00b18164abc6218021170610a40258bc1020a002c605814710d210dc64b825b2dfa05b40c7c9e323d6020a010c10526fa31ec010800b1816042401381c3192e0ed46478c710dd207a2025c00b1732302a005c387001500863c38c70801731fc4348c7f181606943fe8a8314fe212464b83dd082a37a401092bb169a31ec5c1878904fe0734a7981f50616063c4f389e511e226a44828997240e1e8c0dc86fd0df60cc41dc800b04b2012c90b8e3706ed07360828c7e83730cfc5e041a58082109c621418f8ffa083a0a4c1fb03c5027e273809e82432d6c5ce8be1264e34ba020d2af082a0024211829902fe47ec20b8041022f06e478a4041884605fc201874508021f4c0a486b92576010420b807d0532048408b8039085630920a4c041257605fc21191fb082e045c09c8467106a09ea09cc17702b623e413b81cb04d6114208bc0550209034624f8c7917060f7425291d7191d031e333802a80db31d46668c9d0a2a054201fd6ab2b261902017d5b1007e48ca015d37d005e063c015806d018e583c1f940c780da063c015864f005e1a2c0c081cf039a54c406c81b1035a021c52280c702721084006406d805e0604390402f908a5dec32787050fa21f64017806d0d1500be017811680db01b4068402f805e01b408281a50291084e37090cb159501460288d328423191c692420984220682102cd25192e191c67541ed99be31441c98bd083bf077c0e8415582620552006c423087e117421d8433086e07b4102821304122d0c6048c2505061d8452b8a530ef620f443481dd187653cc3f8806113ce27945c2855509a623c44cb86e10dd21bf44de920704b2038c7188a11135e141429e800d0ac90826211843f08ba10ec219843703da081422d82130ef620f43fe94c113ce279447889a9132e0b941048b4914d21d8413f89bd240e08bc3d1822901921b842aa84d3287a316c43481dd18d2096471890a5142226bc1de85050a7a5a62104c42303da10fc22e843b086610dc102821306a2034c10e88690ef653044f388f12862032493f8229066e034c17289e5120a26a43fe8b5b15de1d8411787a309a650f465982090a8a14f4718852c840b10dc219843b087e0814109c43110d22e72104caf904a10816219830b169207b421b830b168610ec069821d10d22d6a0f6c43f27fe10dc21983d483bf0874218830b03ab2d0c0698b4883a3558c5b5413b827647e20e3c09503590496092976c82431e5c09040118f2e004202ac79700a903063cb80c0831b1e5c0c641bf8f2e08b2004c287001103ee3cb80fa837b1e5c12b41a58f2e1642088c797022106660df8008832f1e5cbde41918f2e16f20c3c79727e502e63cb80b882ef1e5c495415b8f2e22c20abd4bd001100a63cb80288287219c004413990ca0022091c31d00110416435800880832184020407d88664afc219817f255e158420a818708062e7409181050ca60b741fe80d900f9041620a84030ac24abc8fd810501520ff40d88b0b0979048e9578415086605fc5ce81870cd221a413981d08243010408b819703190106bb3824b008103ce1f480f281eb1d740ad40ed8cba0d3a072c65303bd02ce20f80b281ab066409140cb81ea08da04ec597013902de27f8156809f210402740b18ede084c0ea4041808210fc42e8843255e05fc6f492bb0ac2105420187d30fca0a6c139976f019603942e140a3886e47c2050c43703a2073c0d881af00ca02c492f406d886e028c3338181039e01b40a192a507960dba036c181083e07b412f4027886e19a429c80270a2e035411940558866211c19f85611bd24aec0bf84150fa61f6c20181c70142119c1fe892b012901263fd83e4801334dc4318d5910d2355c02a8ebd086e32fc4318d5910d2355c02a8ebd0fe201b40248d2300121e1c2798ed713ce278c4a592970cd25c1c05b824880ab218c6ac806d10d203b413889e5120a10546ab81c7067e4abc95d843302fe0a245fc8055186d03b64318d59255e4aec61b842b175502de2c391fe804719a4226802280db34dc0248d2310c6356432e8cbe809334dc9be80099a1a) (q (ReplayFast.packedGroup 6 0x5434f8120805b1b8c9fd8995129900460ca80a3000a335400a865100160f5c00088450d3e34f43bd8181086e56b418496b30dc2496c0ff80cd02ca09a407b80b905e209aa000c845002a107c00880670eba125c66a83e101160fb4044800101ba1dac08185870b3607dc08f80df006a1aa405e899b12c658542db4001883e0044033849707c2022400a8cd50116028c03a869f0302014c10b800b014a1b8400080ab093a482442f88290052091c02885f30dee1bd437086dd2b6212c40b3802d2cda06ac1bd80d90c8a06f40fb848900fe050456a8b04815701d4033801119aa014c0058497014a1b84085820d100e005434f8050814b065400a927d132634f40f88c248023019c24b8195083e028c03a8841002a1a3c66a808b0022191469e8cf917c216243fd83331252504c002895b023e07f2045c47d090e0a7400540118022022c66a800b032a01d44208015042e32cc209855901d60a145ce40a3832a01d400a8595030218a4bdb928b001619143a184ed0eae125c66a80a3029e050c052841f2d6e279c69e91f9184902960ca8d3d0ef60fa40524077802a2bcc1208b5a80eb125c62d8143032a062c20a819d01c218d4950818c80630f8420e821b219606dc1bd87170262015c02e9200802b065469e8d2f002a00c407c90cb295e1e9c24b81070dc230945ce893b1a6500c60ca8b5b0062005424b81430ec2064c20e8407067a0f2c0858d3d001a2e64ad6931f19f20c240f5925b0c2632ccb0d819700ed00c60ca8b5b002a10740858d3d184a1ff419f8c5b04ce07bc1418d3b02860f843bd8761250627444f3816d11e226a4006846706122e143d186e1006200040e580c9240e2e7406b819b032d00c64a780750c1618240648079240e2e7200ac497032a34f400a8c250ffa019c3bd803116b6029402092bb25062e744f388f12e6234cc20a843302fe0352052c1951a7a316c2b48112806306543f48015184a34f4033877b0ee232cc6f480a518b605b48fc814b13ce00c420f93da814b065400a8c2500ce34f46f48c5b23f2279c20f87fd0ef632cc01881b10c8a02940298d1900f63352052c9a91286002c0cb875f02a213bc1058512806326a44a18771015e03140058197027900560ca8031086a4abc62d8d3d00ce1dec24b83d7101658140ec8d330d221fe404b884b13ce268c4d4844516b61d841419205014a1b8400a876f001606cc65940158fd2496c40583d72c46045c00a8b78814b065469e87f90ef61b1c3cf853b1965025e0ca8d3d268e028c3074031973a10dc0ca8d3d255e316c5f08333114a34ec1eb80970ff61fe467c8d3305ea32cc30586090062028c68c40318cba00c40d38568812f06549578c5b114a34ec40583d71a7a10a45f0833300ce1dec941823b13ce278c204856911e247ac05284fd02da56b433680c080cf050c24b406596da0c2c59e402b85060a1459b4025804a0414abe4025961a009441b8274804b20dc03281692b860ed42f986112c5a538c30b84e1049a0314033841d07964fc408a8097107a1dec23f81290156034c6168b4325a2518437994b5004a0a0c32b81f713aa0c24152859f00562b5c2ee918b0c3e14ec31640ab8982317c05584108253045463481692c5a019c08a80970796184458695c30cfe116c232802b17122e042138c3a822b019c20e806502d258b430b84e11522116c923409787962c341ea406782d258b4032861709c25ab4a718b0d2b8617cc1f392af04c2019c6898d5b180231b46768d550b12013a033c16929c6570cb1680650c2e1384b5683e704c24abc12680c50c220ed43bd8067005611942308ca515ee051413186e9078d019e33f861080cb2c340b495c3106e1844b16861709c219fc232802b00ca0f9c08a8097255e019a08ac1690c2e0f9c957812900cf3294010406587960d44015846108ca116c0058067022a05ec50885dd03b6232448d8065056e2dfc155840e80cb0d44032829f081d04a61da85f3004208143f893df2569048e2108c170252337a089c2d316b504263f887f923ee04246a84085810a3082080cd2f018e347a068cc572662315200ecb43003a2da205dcd3319f204ac69740858cba303a033d65d00cd01ce03e8b7c80cf003495f40538d5e0a7426f80c50ca221140c080c70c521f443ec8499025a03e40e34023a40a1a4c0394021832a019c0ca80211a7a065408940218016065469e80c7004602143348147020233b497c802119da31b45d98285018e34a43af816d070245ec05d868f0f7a25fc4be8b9910d210dc6a689a9132e12bc6ad81e729d6014c6624085832a31b40118bb3050a34f4689808502da03446008ced0666031c694800b25f245ec48c897d12be265c4348d5b2d0a5b6a068c0c71a52344c2c6800b10d203ec6768d5b008652bc97c92ef1a9902160ca8d13004631b40058bb3050a34f40258c0110d20ccc69e80c71a521634278884116562cbc3af8d5b0fea525c0ee805f010a33142ac86591c321a0471240858d2a1a4c69e80c71a522cac597817102de188443788c703b6397434083651989017e34a86931c424e4c72c404b886e21a41e5841d032603ec0ee8aa3037e06c2011c1951a7a002c02580231a26331406888690462356c02f8d548097065469e844d032a031c694800b10d2356c025816d2e0e344c66280d10cb2) (ReplayFast.packedGroup 6 0x57a00fc0150002107c00f802100365b0c09780e48043001c3f8804b0ef6596a00fc015086e0004003877b08525bf414283550bb2279c37085f30006005c005800500360f2c30640178ebe1c343238ef2802b10dc00387f10002012c063877b18ae10a4b7e832306aa17644f281010dc217cc2fa899719e62e640f38147277219a4b83815d29d6074c18680a702b100462148b96801f001c3708acb0de6317c4c280d306f230b2003c0070096014a003c017000e43249578021003e0ccc0178011028e2704007858b0052005402796e70be6460c4cf8069277100a695780210022051c01c8437038600040a98653274a15d4b1f8c4b018614c40d084910486068a008c017255e008400893dd00360002008c017000e00bc0148589255e007c8648043009e005440a87f5004200e43b78333108210dc024803f002201443b0828300821b8437d86fd06f200b404f877f00be089c11e834b0d761ae423e84930fa61cc402b861701b6030c03788ed1372273c17087a32d2a4b240648555076a4f5407e8463031101be4ae89c30b6a2b5472a405f902a1dbc36e93990d765ca40fb80cd076a4ce2020c0110ec2005c003802f00521624957801f2192010c0278015004200e43b78333108210dcb0492630e5e27544d4822f0f4200b41848379048a08ac17e870903ae3cc201cc017000e4abc00f83331082008486480410de60104347802f007258244e08028802f432420e833f0042014c00b8b990326194c014804303ee01143fa84fb0081017604b805e80b308c40454055800a002a025c0550129011e1008c5e806b10741f6810b0ede00d437082070aaa02c4a26837d29a203ba01ac76f0216060c35c80bf289a08640aa81b48037107c32980c52d8606c408796d7011e021c00d978b0d022672018c02d175e2e345cb8035001600140184035975e00b4323803181022e1a012c005261221a410284370016085c08284eb076a008404c86e92d0601ac7588227093e0afc6524019831e53ca002c0c5083e1914002806f03690016062841f0c8a06d40048019000a04cc047812d00371dcc062801a80334f743b980c5083e001432296c30362497c08796d7011e023400c845d061a1a0400dc01b0a3e513410440198ee60314002864515da09f476d8046800b19142108025000a45d401880b3025e085410f4005804a21a46f48005001601d41f794af03ee03c408280210ef600642aa852b0de608447274019804a21a46f48421000a002c03a83cb020a0084a57801907de101c19e95ad042e5a2c21b81bf02e6012c07481bb02b21384652850e804b0014322802526121084062877303f200c4098812f016606a410a8095033100c60628b32804b00143229309018a2ccc21083e101120fb407380310ee6031402c85370932042c09880b300ba0db49558755012206c4404807e800b031c210864501465edc0c08005025e04c4210870f0c2600940d884db011202f405b8034814719142109412809706540254017832a005a04fc19503a102760ca81de812f065413a4095832a09ea049c19504dd022e0ca80fa80ff0654049407d832a03ca03bc19502e901d60ca817a8073065401c4071832a0442021c1950085019e0ca814c80a706541ea4005832a0012028c195095d01260ca8b2e808306546a6403f832a2caa017c19519d900b60ca8bb280530654689401f832a31b200ac1951aa900460ca8b6a801f06546944007832a3002000c0670002316c0ca8433082a05fc201874d067e005434f8de90ac222a414c92bb00fa01049578d3d184a2f845ad82032c920c2caba8d3b21ee34cc09c88af2d4100060008d1919aa06540038d3d0ffa0e1c1f4826700024d2c2c58337002a1a3c4e289e5147a32ca003cc25032a000468c8d3d19aa4eac0a180150d3e10dc0038be1083a2e641d8819119f2095411383090ff6196c18d85a11739001e0ca8cd527560f5c0008d190b1634f45778af3028600548c18333000e2e7404b821702d62d6c69982af03865db467c4007832a0d4421b8cd527560f5c0a18d3d0ef6000468c880b002a1a7c2148285000e107c551830900e203d40678d33023e497c0f98221075a07fc08d800b069202b411389b5021a49fc04e88ef009233e2003c195050a34f4214833306a233548c183e90ad201dc1f84001832a125c0a18cd50002028c03a80151a7a33e409d8c248003019c24b8001014601d442080150d3e0f5c12a800719aa482442f82251066004432886290b3600bc00781872d5a5d0c5f08cb3066602ea008c0150d3e028c0008255000e217c1129209093a00a466a8015001600045ad8be1032e23ca003c00100ea0fa400a869f04aa15a41eb801108c633540038181086e4c7c08d9741003e0714370961700a1001e00a869f000209541c2801108c6202c1eb8819070e21140c0802d08fa121c00586510c5259ac3e887e524661ccc04a830f202e07940d681c5000e027c03f9161158e16a431c402d832a34f400a869f00020954113807507d215a401680530c8a00fc02882451a6500fe0c08437002a1a7c00082550022118c1eb8819070e1b8437b925b246607fc314863d24be576401f81c5202e079403f8ac680a70054113802d0ef61a7c000825500ea0fa42b483d7108234cc12280510dc248cc314800b1966156401580ea80a3))) (q (ReplayFast.packedGroup 6 0x1c0698a5714a6003498280010096031c05a858b01261fc43bd883d0916005c32d976d0df61bf41df823913ca26dc9908015830a3972008c003000e034c52b8a530002012c00780130506003498280c7016a162c04987f10ef620f432b8669256a08e4260841113ce26dc4e6848b0bea13cc4d792c90df61bf433f81851ca9003600780010096031c00180b5000e1fc43bd841d001a01dc00987610022195c05486692f4e067c260800b0916005ca5b86e1076a066c0234013803a2d22008c0030002012c03b800f001a1074003877b00221b84374817d0026279c4f289a9132e005404e87a30aaa05642f98137076a119c1f6817702b60474186861729d258a200ac0110026278c94b89e512d2279c4d480030002012c03b86e902fa1b8406380b50b16003c006841d000e1fc40b184c10bea005c32d88210b960ed4005849f0ca600d45a040138006000402580770dd205f4370800f001a031c05a800729e65db403381631821004600180010096031c05a80070fe200444db89df1dae1042008c0030002012c007800d018e02d40038037061239141da8010801f000c003804b001e112a008ceb10cba1042007c0030002012c06380b5000e1fc43bd84110cba01ecbd380548007001c3f880010096031c3bd843700060ed4008800f18ae004c10b8aa3172e0c2421496fd27ce279c4f28d1f11e252bc3b8927f17b6089c11d805b019a0d6cb468cf28027003c0088001018e004c5cc805919e632b49c48d208027000402580c7001e315c0088003076a10dc00387f1107a2f6c0ae8333004e33cc2fa8589091a013c68f8d2106f23cc412284a7004a004a007c01100060ed421b80070fe20004025877b002a006424585f50cb65db437086f32f4e2794005896927d204d408d81ff044e007c1a595eb18be003c56585a106f201c200fc2170035006600a801100060ed400387f10002012c063877b0032107c10b80310036002c04b875f0c8e13c4bd380810cae02840b680631891006600c80150022162c00183b5086e00040258007003e00840138c5516aa099419987610506078425d8d091a060de47988245094e08ac012c709027e01e45bd4021886e00040038b9300e62cdc0a388170cd205e4199802b0ec2102c2cb81e10be212d45d3401f802a004400183b5086e0004025800705aa007c62a8b49028e205c334805b02f25a2c18581ff069600cc2cb832f024e17c462f85c52d2d007e16a8019002a00440018437000e1fc4000804b066610a4b7e802d13ca10241ad8265096600a4b8396d71b81006600a80110b16000c1da8437000e1fc4000804b177600645ea9707004e05b45b6842901da2f1200cc001009600545dd8011000e1fc43bd848b0bea196c37086e902325e9c5f9849f00160de4b80801b16da089c03285a0802b004400183b5086e001c3f88001018e1dec20e83ed17320cf404b8ca502924ad4bd3819f13ca002c4b48045043e1744681813527d1004600183b5086e0e1c003801f0042004400a865b19ca2f4420e8059033e048a00ac001018e333a008c0210032000402580c7000e1dec00a802513ca53ccbb6801101a1009600a8021003210dc00380010096031c65292b513c647ac3f8883d18a22aec55b8ccf171a10a4041401586a2008400f801900060ed421b80070fe2000402580c7042e00544f28ce5288a07b479883792c9e1b84472806c802b006400080c7002a001a010c0191999007e3748019000e333437c8c9c8033000c1da80010032009c5c64003803e000c0178ce48007000c00080c70072001a00fc021003e000c00387f10002012c063802f004a00e61bc81c30dc232947584025886e031c6318d091a422fcc19997070b162ce465d816d0cba01ec1cc802504c500be21b8001018e001c374968300d63ac4113849f0cae0ea46524021803e000c00080c7000e08c45cc8d09194a1ba4758401f8b76000c00080c7000e007c1188ca5256a3ac44f286e9132e5a54672401f8002031ca2280030096001c00f8c51199e2f44199865b02d63ac4b9c8ce4803f000406385bb000e5a544e689df002b329495a40038002031c00180150032008400f8cce803310dc000804b000e2e64b838bd118a205b421480188043000c666401f802a000c21b80070fe220f432d976d0b1a27944f1896923d6013400f841f033e00842148ab719be020ca578bd08043012c628401f802a000c21b804b01163144003976d13ca278c8f5801f085216343f8865b12d201344f389a911e21dec51b8b3d00ca1d84030822f240e1bec37e80e3007a485c85b401f885216343f8865b12d2013441e81c9140e020a00acb8d000710dc00387f10002031c0018073172e005c5c98b992e0e2db40188333166e00ac2058014802f0494003401582da0fdc9378b8713d63b5a001c4370002012c003877b002a007c045802108525bf414283550bb2279c37085f30bea000c00b800b005a102413294b7028e205c33493b90ace074c0658158805b001cb7e89e323d610a421b800113920c84b998bd48043007c04580150b16001c3f8804b169200845dd8761005a102462487f10cba13cc03d8ed70a5a27943e388ff132e0d8c2d58136805b0004329808b086e012c0038029005a06bc0b68c490cba0d72016c653296e497cb6b82dd0e3900a6047808702ee) (q (ReplayFast.packedGroup 4 0x21a40004003800e1dec00080c70096000c6348b2516423494002800d187610dc0058baf08520a14660883d0cba13cc91c823f13ce278c4d792970d261a5471f93930c61002e001800f16d2003461d8001018e3494003877b27ba13ac660800b02121974bd38cea801f000c0b082d50002012c6348283001a30ec00280c71a4a2c8459280070ef6330432e84f301fe35440e191d72c9e343c24f84692eda480c01d89e70d2a05bc0b8894b10e6154c2a588a10135003600080c7000634945908b25009631a4003877b084e47e419b89e713c647ac006821d16d210ec46d816f02e233042798022801b000c675841f000e0004025800318d247e44f283370ffa031c6928b21164a1dec259873713a205b4b72820500b9001600080c700063494003877b0ebe1d743b0800b1a922da400293dd01f233ac660801b17fa162c32e88df1875000e02580070006003c006876103a90036001804b000e112c00180010096003404980c7016a001c3f8877b107a162c0088a6914da30241dc8331002e304433484110cba3b5c11c8eb113ca26dc4e686fb0dfa502c9648014802300040258003001e004c06380b50b16003404980070fe21dec069807d260a0a0c4eb81e10846019c0be8011003230440b18411010a1b8403d82390c8a392200cc0110006) (ReplayFast.packedGroup 0 0x90006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37279 : (runProg 6 (evenMask 217) (s37279,get4 s37279 0) p37279).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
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
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3931 := (m.poolC true [38] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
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
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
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
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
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
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6209 := (m.poolC false [10, 39] [48] 0 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 39] [48] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [48] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [48] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 30] [48] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6609 := (m.poolC false [33, 43] [48] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6613 := (m.poolC false [33, 45] [48] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6617 := (m.poolC false [33, 46] [48] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 43] [48] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6637 := (m.poolC false [34, 45] [48] 0 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h48 h58 h62 h64 h78 h79 h96 h103 h106 h126 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37279 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u57 Z3014 57),Z7092,(R u1 Z4 1)⟩,⟨Z879,Z4171,Z879,Z879⟩,⟨Z1496,(R (R Z5417 u62 62) u126 126),Z1496,Z1496⟩,⟨(R Z2268 u48 48),Z6224,(R Z2268 u48 48),(R Z2268 u48 48)⟩⟩,⟨⟨(R u68 Z165 68),Z3339,Z7290,(R u68 Z165 68)⟩,⟨(R u53 Z1030 53),(R (R Z4506 u62 62) u126 126),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1720,(R Z5692 u48 48),Z1720,Z1720⟩,⟨(R u128 Z2488 128),Z6402,(R u128 Z2488 128),(R u128 Z2488 128)⟩⟩,⟨⟨(R u1 Z389 1),Z3568,Z7513,(R u1 Z389 1)⟩,⟨Z1178,Z4683,Z1178,Z1178⟩,⟨(R u117 Z1917 117),Z5804,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2691,Z6610,Z2691,Z2691⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z3739,Z7735,(R u79 (R u78 Z629 78) 79)⟩,⟨Z1338,(R Z5251 u48 48),Z1338,Z1338⟩,⟨(R Z2080 u103 103),Z6009,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u53 Z2817 53),Z6825,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z3073 u58 58) u64 64),Z7139,(R u65 Z24 65)⟩,⟨Z914,(R Z4228 u48 48),Z914,Z914⟩,⟨(R u78 Z1543 78),(R (R Z5486 u62 62) u126 126),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2299,Z6277,Z2299,Z2299⟩⟩,⟨⟨(R u65 Z206 65),Z3385,(R Z7417 u80 80),(R u65 Z206 65)⟩,⟨Z1077,(R Z4558 u106 106),Z1077,Z1077⟩,⟨Z1770,(R Z5719 u103 103),Z1770,Z1770⟩,⟨Z2573,Z6466,Z2573,Z2573⟩⟩,⟨⟨Z450,Z3603,Z7554,Z450⟩,⟨(R u96 Z1216 96),(R (R Z4721 u62 62) u126 126),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z1961,(R (R Z5830 u62 62) u126 126),Z1961,Z1961⟩,⟨Z2714,Z6654,Z2714,Z2714⟩⟩,⟨⟨(R u78 Z688 78),Z3787,Z7783,(R u78 Z688 78)⟩,⟨Z1372,Z5298,Z1372,Z1372⟩,⟨Z2138,Z6074,Z2138,Z2138⟩,⟨(R Z2881 u64 64),Z6879,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u57 (R u53 Z3123 53) 57),Z7204,(R u68 (R u65 Z62 65) 68)⟩,⟨Z956,Z4311,Z956,Z956⟩,⟨Z1590,(R Z5525 u48 48),Z1590,Z1590⟩,⟨Z2346,(R Z6314 u80 80),Z2346,Z2346⟩⟩,⟨⟨(R u78 Z268 78),Z3443,(R Z7448 u80 80),(R u78 Z268 78)⟩,⟨Z1118,(R Z4588 u106 106),Z1118,Z1118⟩,⟨Z1818,(R (R (R Z5750 u62 62) u103 103) u126 126),Z1818,Z1818⟩,⟨Z2613,Z6517,Z2613,Z2613⟩⟩,⟨⟨(R u79 Z526 79),Z3674,Z7640,(R u79 Z526 79)⟩,⟨(R u121 Z1270 121),Z5088,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1984,Z5854,Z1984,Z1984⟩,⟨(R u117 Z2739 117),Z6696,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u79 Z747 79),Z3833,Z7819,(R u79 Z747 79)⟩,⟨(R Z1415 u32 32),(R (R Z5361 u62 62) u126 126),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2195,Z6133,Z2195,Z2195⟩,⟨(R u57 Z2922 57),Z6976,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R u128 (R u96 Z3299 96) 128),Z7246,(R u4 Z146 4)⟩,⟨(R u4 Z987 4),Z4388,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u128 (R u96 Z1645 96) 128),Z5576,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R (R Z2425 u15 15) u48 48),(R Z6342 u80 80),(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩⟩,⟨⟨(R u4 Z340 4),Z3501,(R Z7471 u80 80),(R u4 Z340 4)⟩,⟨Z1152,Z4646,Z1152,Z1152⟩,⟨(R u68 Z1859 68),(R Z5779 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2666,Z6570,Z2666,Z2666⟩⟩,⟨⟨(R u68 Z580 68),Z3712,Z7678,(R u68 Z580 68)⟩,⟨(R Z1310 u58 58),Z5184,(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2046,Z5958,Z2046,Z2046⟩,⟨(R u53 Z2757 53),Z6772,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z3881,(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R u96 Z1433 96),(R (R (R Z5401 u48 48) u62 62) u126 126),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2225,Z6186,Z2225,Z2225⟩,⟨(R u121 Z2942 121),Z7050,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u121 Z3028 121),Z7111,(R u1 Z11 1)⟩,⟨Z888,(R (R Z4182 u62 62) u126 126),Z888,Z888⟩,⟨Z1500,(R (R Z5429 u62 62) u126 126),Z1500,Z1500⟩,⟨Z2276,Z6238,Z2276,Z2276⟩⟩,⟨⟨(R u68 Z169 68),Z3353,(R Z7305 u80 80),(R u68 Z169 68)⟩,⟨(R u53 Z1043 53),(R (R Z4514 u103 103) u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1734,(R (R Z5696 u62 62) u126 126),Z1734,Z1734⟩,⟨(R u128 Z2497 128),Z6418,(R u128 Z2497 128),(R u128 Z2497 128)⟩⟩,⟨⟨(R u1 Z398 1),Z3583,Z7518,(R u1 Z398 1)⟩,⟨Z1182,Z4690,Z1182,Z1182⟩,⟨Z1935,(R (R Z5809 u62 62) u126 126),Z1935,Z1935⟩,⟨Z2695,Z6617,Z2695,Z2695⟩⟩,⟨⟨(R u78 Z634 78),Z3750,Z7751,(R u78 Z634 78)⟩,⟨Z1344,(R Z5267 u103 103),Z1344,Z1344⟩,⟨(R u57 Z2086 57),Z6018,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2821 53),Z6845,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u128 Z3084 128),Z7161,(R u65 Z28 65)⟩,⟨Z922,(R (R Z4248 u62 62) u126 126),Z922,Z922⟩,⟨Z1568,Z5494,Z1568,Z1568⟩,⟨Z2313,(R Z6293 u80 80),Z2313,Z2313⟩⟩,⟨⟨(R u65 Z213 65),Z3413,(R Z7426 u80 80),(R u65 Z213 65)⟩,⟨Z1089,(R Z4565 u106 106),Z1089,Z1089⟩,⟨Z1788,(R Z5727 u103 103),Z1788,Z1788⟩,⟨(R Z2585 u58 58),Z6478,(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨Z464,Z3621,Z7561,Z464⟩,⟨(R u96 Z1223 96),Z4726,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z1966,(R (R Z5837 u62 62) u126 126),Z1966,Z1966⟩,⟨Z2718,Z6661,Z2718,Z2718⟩⟩,⟨⟨(R u78 Z698 78),Z3799,Z7788,(R u78 Z698 78)⟩,⟨Z1388,Z5306,Z1388,Z1388⟩,⟨Z2147,Z6090,Z2147,Z2147⟩,⟨(R u128 Z2894 128),Z6911,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩⟩,⟨⟨⟨Z88,Z3211,Z7220,Z88⟩,⟨Z966,Z4336,Z966,Z966⟩,⟨Z1594,(R (R (R Z5540 u62 62) u103 103) u126 126),Z1594,Z1594⟩,⟨(R (R (R Z2371 u14 14) u48 48) u62 62),(R Z6321 u80 80),(R (R (R Z2371 u14 14) u48 48) u62 62),(R (R (R Z2371 u14 14) u48 48) u62 62)⟩⟩,⟨⟨Z281,Z3470,(R Z7453 u80 80),Z281⟩,⟨Z1123,(R (R Z4616 u62 62) u126 126),Z1123,Z1123⟩,⟨(R u4 Z1828 4),(R Z5756 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2635,Z6533,Z2635,Z2635⟩⟩,⟨⟨Z543,Z3683,Z7653,Z543⟩,⟨(R u121 Z1277 121),(R (R Z5113 u62 62) u126 126),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1995,(R (R Z5860 u62 62) u126 126),Z1995,Z1995⟩,⟨(R u117 Z2743 117),Z6719,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u79 Z751 79),Z3841,Z7833,(R u79 Z751 79)⟩,⟨(R Z1420 u32 32),(R (R Z5375 u48 48) u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2207,Z6146,Z2207,Z2207⟩,⟨(R u57 Z2928 57),Z6986,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R u128 (R u96 Z3309 96) 128),Z7265,(R u4 Z153 4)⟩,⟨(R u68 Z1002 68),(R (R Z4413 u62 62) u126 126),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1659,(R (R Z5584 u62 62) u126 126),Z1659,Z1659⟩,⟨(R u79 Z2434 79),Z6354,(R u79 Z2434 79),(R u79 Z2434 79)⟩⟩,⟨⟨(R u4 Z347 4),Z3530,(R Z7477 u80 80),(R u4 Z347 4)⟩,⟨Z1156,(R Z4656 u48 48),Z1156,Z1156⟩,⟨(R u68 Z1864 68),(R (R (R Z5784 u62 62) u106 106) u126 126),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2671,Z6578,Z2671,Z2671⟩⟩,⟨⟨(R u68 Z592 68),Z3719,Z7689,(R u68 Z592 68)⟩,⟨Z1317,(R (R Z5190 u62 62) u126 126),Z1317,Z1317⟩,⟨(R Z2054 u48 48),(R Z5970 u80 80),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u117 Z2780 117),(R Z6787 u80 80),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u1 Z819 1),Z3885,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1447,Z5405,Z1447,Z1447⟩,⟨Z2237,Z6197,Z2237,Z2237⟩,⟨(R u121 Z2974 121),(R Z7073 u80 80),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u121 Z3038 121),Z7119,(R u1 Z15 1)⟩,⟨Z897,Z4187,Z897,Z897⟩,⟨(R u96 Z1527 96),(R (R Z5466 u48 48) u106 106),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R Z2289 u106 106),Z6254,(R Z2289 u106 106),(R Z2289 u106 106)⟩⟩,⟨⟨(R u68 Z173 68),Z3372,Z7392,(R u68 Z173 68)⟩,⟨(R u117 Z1059 117),(R Z4534 u103 103),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1744,Z5702,Z1744,Z1744⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6434,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z421 65),Z3591,Z7533,(R u65 Z421 65)⟩,⟨(R Z1203 u32 32),Z4706,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z1942,Z5815,Z1942,Z1942⟩,⟨Z2700,Z6633,Z2700,Z2700⟩⟩,⟨⟨(R u79 Z639 79),Z3763,Z7757,(R u79 Z639 79)⟩,⟨Z1349,(R Z5278 u48 48),Z1349,Z1349⟩,⟨(R u57 Z2100 57),(R Z6041 u80 80),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2843 117),Z6860,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u128 Z3091 128),Z7185,(R u65 Z32 65)⟩,⟨Z940,(R Z4287 u48 48),Z940,Z940⟩,⟨(R u96 Z1581 96),Z5500,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2321,(R Z6301 u80 80),Z2321,Z2321⟩⟩,⟨⟨Z244,Z3420,(R Z7431 u80 80),Z244⟩,⟨Z1099,(R Z4571 u106 106),Z1099,Z1099⟩,⟨Z1794,(R (R Z5734 u48 48) u103 103),Z1794,Z1794⟩,⟨Z2601,Z6497,Z2601,Z2601⟩⟩,⟨⟨(R u78 Z478 78),Z3639,Z7576,(R u78 Z478 78)⟩,⟨(R u57 Z1239 57),(R (R Z4732 u62 62) u126 126),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1972,(R Z5843 u48 48),Z1972,Z1972⟩,⟨(R u53 Z2728 53),Z6673,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),Z3806,Z7797,(R (R u78 Z702 78) u80 80)⟩,⟨Z1392,Z5311,Z1392,Z1392⟩,⟨(R Z2157 u58 58),(R Z6110 u80 80),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z2901,(R Z6937 u80 80),Z2901,Z2901⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z3235 u64 64),Z7231,(R u4 (R u1 Z92 1) 4)⟩,⟨Z970,Z4359,Z970,Z970⟩,⟨(R u79 Z1598 79),(R (R (R Z5549 u62 62) u106 106) u126 126),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u78 Z2383 78),(R Z6326 u80 80),(R u78 Z2383 78),(R u78 Z2383 78)⟩⟩,⟨⟨(R Z306 u15 15),Z3475,(R Z7457 u80 80),(R Z306 u15 15)⟩,⟨Z1127,Z4630,Z1127,Z1127⟩,⟨(R u4 Z1836 4),(R (R Z5768 u48 48) u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2649,Z6546,Z2649,Z2649⟩⟩,⟨⟨(R u4 Z555 4),Z3689,Z7658,(R u4 Z555 4)⟩,⟨Z1288,(R Z5152 u106 106),Z1288,Z1288⟩,⟨Z2001,(R (R Z5866 u62 62) u126 126),Z2001,Z2001⟩,⟨(R u117 Z2748 117),Z6736,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R (R u79 Z755 79) u80 80),Z3860,Z7843,(R (R u79 Z755 79) u80 80)⟩,⟨Z1424,(R (R (R Z5380 u62 62) u106 106) u126 126),Z1424,Z1424⟩,⟨Z2216,Z6158,Z2216,Z2216⟩,⟨(R u121 Z2933 121),Z7017,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3319,Z7275,(R u4 Z157 4)⟩,⟨(R u68 Z1010 68),Z4418,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u65 Z1692 65),(R (R (R Z5661 u62 62) u103 103) u126 126),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u79 Z2443 79),Z6366,(R u79 Z2443 79),(R u79 Z2443 79)⟩⟩,⟨⟨(R u68 Z361 68),Z3540,Z7499,(R u68 Z361 68)⟩,⟨Z1162,(R (R (R Z4666 u48 48) u62 62) u126 126),Z1162,Z1162⟩,⟨(R u53 Z1879 53),Z5793,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2675,Z6582,Z2675,Z2675⟩⟩,⟨⟨Z619,Z3726,Z7700,Z619⟩,⟨Z1326,(R Z5215 u48 48),Z1326,Z1326⟩,⟨Z2068,Z5985,Z2068,Z2068⟩,⟨(R u117 Z2786 117),Z6800,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z849 65),Z3954,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1469,Z5409,Z1469,Z1469⟩,⟨Z2241,Z6209,Z2241,Z2241⟩,⟨(R u57 Z3000 57),(R Z7078 u80 80),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3052,Z7124,(R u65 Z20 65)⟩,⟨Z905,Z4196,Z905,Z905⟩,⟨(R u78 Z1534 78),(R Z5474 u48 48),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2293,Z6269,Z2293,Z2293⟩⟩,⟨⟨(R u1 Z180 1),Z3378,(R Z7405 u80 80),(R u1 Z180 1)⟩,⟨(R u117 Z1067 117),(R (R (R Z4547 u62 62) u103 103) u126 126),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1762 u106 106),(R (R Z5707 u62 62) u126 126),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6454,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z428 65),Z3596,Z7542,(R u65 Z428 65)⟩,⟨(R Z1208 u32 32),(R (R Z4715 u62 62) u126 126),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z1949,(R (R (R Z5821 u48 48) u62 62) u126 126),Z1949,Z1949⟩,⟨Z2707,Z6642,Z2707,Z2707⟩⟩,⟨⟨(R u78 Z684 78),Z3780,Z7766,(R u78 Z684 78)⟩,⟨Z1365,(R Z5293 u48 48),Z1365,Z1365⟩,⟨(R u121 Z2125 121),Z6054,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2865,Z6872,Z2865,Z2865⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3098,(R Z7193 u80 80),(R u4 (R u1 Z36 1) 4)⟩,⟨Z948,(R (R Z4306 u62 62) u126 126),Z948,Z948⟩,⟨(R u96 Z1586 96),Z5505,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2334,(R Z6306 u80 80),Z2334,Z2334⟩⟩,⟨⟨(R Z253 u14 14),Z3427,(R Z7438 u80 80),(R Z253 u14 14)⟩,⟨Z1114,(R (R (R Z4582 u62 62) u106 106) u126 126),Z1114,Z1114⟩,⟨(R Z1814 u103 103),(R Z5740 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2608,Z6510,Z2608,Z2608⟩⟩,⟨⟨(R Z515 u15 15),Z3645,Z7601,(R Z515 u15 15)⟩,⟨(R u57 Z1250 57),Z5072,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z1976,(R Z5849 u48 48),Z1976,Z1976⟩,⟨(R u53 Z2735 53),Z6682,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u79 Z743 79),Z3827,Z7806,(R u79 Z743 79)⟩,⟨Z1398,(R Z5330 u106 106),Z1398,Z1398⟩,⟨(R Z2162 u58 58),Z6122,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u128 Z2905 128),Z6952,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R u128 Z3247 128),Z7236,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z980 4),(R (R Z4364 u62 62) u126 126),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u96 Z1637 96),(R Z5568 u48 48),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2412,(R Z6333 u80 80),Z2412,Z2412⟩⟩,⟨⟨(R Z330 u103 103),Z3493,(R Z7463 u80 80),(R Z330 u103 103)⟩,⟨Z1135,(R (R Z4641 u62 62) u126 126),Z1135,Z1135⟩,⟨(R u68 Z1851 68),(R Z5774 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2661,Z6554,Z2661,Z2661⟩⟩,⟨⟨(R u4 Z563 4),Z3696,Z7670,(R u4 Z563 4)⟩,⟨Z1299,(R Z5172 u48 48),Z1299,Z1299⟩,⟨Z2033,(R (R Z5871 u62 62) u126 126),Z2033,Z2033⟩,⟨(R u117 Z2752 117),(R Z6749 u80 80),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),Z3866,(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨Z1429,(R Z5390 u48 48),Z1429,Z1429⟩,⟨Z2221,(R Z6174 u80 80),Z2221,Z2221⟩,⟨(R u121 Z2937 121),(R Z7038 u80 80),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3327,Z7281,(R u68 Z161 68)⟩,⟨(R u68 Z1016 68),(R Z4488 u48 48),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u65 Z1703 65),(R (R Z5678 u62 62) u126 126),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2482,Z6380,Z2482,Z2482⟩⟩,⟨⟨(R u68 Z373 68),Z3547,Z7507,(R u68 Z373 68)⟩,⟨Z1172,Z4674,Z1172,Z1172⟩,⟨(R u117 Z1903 117),(R (R (R Z5800 u48 48) u62 62) u126 126),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2680,Z6594,Z2680,Z2680⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z3733,Z7719,(R (R Z623 u14 14) u15 15)⟩,⟨Z1334,(R Z5228 u48 48),Z1334,Z1334⟩,⟨Z2076,Z5994,Z2076,Z2076⟩,⟨(R u53 Z2807 53),Z6811,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z869,Z4127,Z869,Z869⟩,⟨Z1473,(R (R Z5413 u62 62) u126 126),Z1473,Z1473⟩,⟨Z2258,Z6217,Z2258,Z2258⟩,⟨(R u57 Z3010 57),Z7086,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u57 Z3015 57),Z7105,(R u1 Z8 1)⟩,⟨Z882,Z4175,Z882,Z882⟩,⟨Z1497,Z5422,Z1497,Z1497⟩,⟨Z2273,Z6226,Z2273,Z2273⟩⟩,⟨⟨(R u68 Z166 68),Z3341,(R Z7295 u80 80),(R u68 Z166 68)⟩,⟨(R u53 Z1032 53),(R (R Z4507 u62 62) u126 126),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1724,Z5693,Z1724,Z1724⟩,⟨Z2491,Z6406,Z2491,Z2491⟩⟩,⟨⟨(R u1 Z392 1),Z3574,Z7514,(R u1 Z392 1)⟩,⟨Z1179,(R (R Z4685 u62 62) u126 126),Z1179,Z1179⟩,⟨Z1924,(R (R Z5805 u62 62) u126 126),Z1924,Z1924⟩,⟨Z2692,Z6613,Z2692,Z2692⟩⟩,⟨⟨(R u78 Z631 78),Z3741,Z7737,(R u78 Z631 78)⟩,⟨Z1339,(R (R Z5256 u62 62) u126 126),Z1339,Z1339⟩,⟨(R Z2081 u103 103),Z6010,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u53 Z2818 53),Z6826,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z3074 u58 58) u64 64),Z7141,(R u65 Z25 65)⟩,⟨Z915,Z4239,Z915,Z915⟩,⟨Z1553,(R Z5489 u48 48),Z1553,Z1553⟩,⟨Z2304,Z6278,Z2304,Z2304⟩⟩,⟨⟨(R u65 Z207 65),Z3386,(R Z7421 u80 80),(R u65 Z207 65)⟩,⟨Z1082,(R (R Z4562 u48 48) u106 106),Z1082,Z1082⟩,⟨Z1773,(R Z5722 u103 103),Z1773,Z1773⟩,⟨Z2576,Z6470,Z2576,Z2576⟩⟩,⟨⟨Z456,Z3606,Z7555,Z456⟩,⟨(R u96 Z1217 96),(R (R Z4722 u62 62) u126 126),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z1962,(R (R Z5833 u62 62) u126 126),Z1962,Z1962⟩,⟨Z2715,Z6657,Z2715,Z2715⟩⟩,⟨⟨(R u78 Z695 78),Z3789,Z7784,(R u78 Z695 78)⟩,⟨Z1375,(R (R Z5301 u62 62) u126 126),Z1375,Z1375⟩,⟨Z2140,Z6078,Z2140,Z2140⟩,⟨(R Z2883 u64 64),Z6889,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u121 (R u117 Z3142 117) 121),Z7209,(R u68 (R u65 Z63 65) 68)⟩,⟨Z958,Z4312,Z958,Z958⟩,⟨(R u79 Z1591 79),(R (R Z5530 u62 62) u126 126),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2347,(R Z6316 u80 80),Z2347,Z2347⟩⟩,⟨⟨(R u78 Z269 78),Z3445,(R Z7449 u80 80),(R u78 Z269 78)⟩,⟨Z1119,(R Z4596 u48 48),Z1119,Z1119⟩,⟨(R u4 Z1822 4),(R Z5751 u103 103),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2621,Z6518,Z2621,Z2621⟩⟩,⟨⟨(R u79 Z531 79),Z3675,Z7641,(R u79 Z531 79)⟩,⟨(R u121 Z1271 121),(R (R Z5100 u62 62) u126 126),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1985,(R (R Z5855 u62 62) u126 126),Z1985,Z1985⟩,⟨(R u117 Z2740 117),Z6702,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u79 Z748 79),Z3835,Z7821,(R u79 Z748 79)⟩,⟨(R Z1417 u32 32),(R (R Z5366 u48 48) u103 103),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2196,Z6134,Z2196,Z2196⟩,⟨(R u57 Z2925 57),Z6978,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R u128 (R u96 Z3300 96) 128),Z7254,(R u4 Z147 4)⟩,⟨(R u4 Z989 4),Z4392,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R (R Z5579 u62 62) u126 126),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R (R Z2426 u15 15) u48 48),(R Z6344 u80 80),(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩⟩,⟨⟨(R u4 Z341 4),Z3505,(R Z7472 u80 80),(R u4 Z341 4)⟩,⟨Z1153,(R Z4651 u48 48),Z1153,Z1153⟩,⟨(R u68 Z1860 68),(R Z5780 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2667,Z6574,Z2667,Z2667⟩⟩,⟨⟨(R u68 Z581 68),Z3713,Z7682,(R u68 Z581 68)⟩,⟨(R Z1311 u58 58),(R (R Z5185 u62 62) u126 126),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R Z2051 u48 48),Z5962,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u53 Z2759 53),(R Z6781 u80 80),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z811,Z3882,Z811,Z811⟩,⟨Z1435,(R Z5402 u48 48),Z1435,Z1435⟩,⟨Z2232,Z6188,Z2232,Z2232⟩,⟨(R u121 Z2943 121),Z7051,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u121 Z3029 121),Z7112,(R u1 Z12 1)⟩,⟨Z889,(R (R Z4183 u62 62) u126 126),Z889,Z889⟩,⟨Z1505,(R (R Z5452 u62 62) u126 126),Z1505,Z1505⟩,⟨Z2278,Z6242,Z2278,Z2278⟩⟩,⟨⟨(R u68 Z170 68),Z3355,Z7339,(R u68 Z170 68)⟩,⟨(R u117 Z1053 117),(R (R Z4526 u48 48) u103 103),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1735,Z5698,Z1735,Z1735⟩,⟨(R Z2502 u80 80),Z6422,(R Z2502 u80 80),(R Z2502 u80 80)⟩⟩,⟨⟨(R u1 Z404 1),Z3585,Z7520,(R u1 Z404 1)⟩,⟨Z1186,Z4695,Z1186,Z1186⟩,⟨Z1937,Z5811,Z1937,Z1937⟩,⟨Z2696,Z6618,Z2696,Z2696⟩⟩,⟨⟨(R u78 Z635 78),Z3753,Z7752,(R u78 Z635 78)⟩,⟨Z1346,(R Z5273 u106 106),Z1346,Z1346⟩,⟨(R u57 Z2089 57),Z6022,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u53 Z2822 53),Z6850,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u128 Z3085 128),Z7167,(R u65 Z29 65)⟩,⟨Z928,Z4250,Z928,Z928⟩,⟨Z1571,Z5496,Z1571,Z1571⟩,⟨Z2316,(R Z6294 u80 80),Z2316,Z2316⟩⟩,⟨⟨(R u65 Z214 65),Z3415,(R Z7427 u80 80),(R u65 Z214 65)⟩,⟨Z1090,(R Z4567 u106 106),Z1090,Z1090⟩,⟨Z1789,(R Z5729 u103 103),Z1789,Z1789⟩,⟨Z2598,Z6482,Z2598,Z2598⟩⟩,⟨⟨(R Z466 u14 14),Z3629,Z7562,(R Z466 u14 14)⟩,⟨(R u96 Z1228 96),(R (R Z4729 u62 62) u126 126),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z1968,(R Z5838 u48 48),Z1968,Z1968⟩,⟨(R u53 Z2722 53),Z6662,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z3801,Z7789,(R (R u78 Z699 78) u80 80)⟩,⟨Z1389,(R (R Z5308 u62 62) u126 126),Z1389,Z1389⟩,⟨Z2149,Z6094,Z2149,Z2149⟩,⟨Z2897,Z6914,Z2897,Z2897⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z3232 u64 64),Z7221,(R u4 (R u1 Z89 1) 4)⟩,⟨Z967,Z4340,Z967,Z967⟩,⟨(R u79 Z1595 79),(R (R Z5544 u48 48) u106 106),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R (R (R Z2374 u14 14) u48 48) u62 62),(R Z6322 u80 80),(R (R (R Z2374 u14 14) u48 48) u62 62),(R (R (R Z2374 u14 14) u48 48) u62 62)⟩⟩,⟨⟨(R Z302 u15 15),Z3471,(R Z7454 u80 80),(R Z302 u15 15)⟩,⟨Z1124,(R Z4622 u48 48),Z1124,Z1124⟩,⟨(R u4 Z1831 4),(R Z5758 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2639,Z6534,Z2639,Z2639⟩⟩,⟨⟨(R u4 Z548 4),Z3684,Z7654,(R u4 Z548 4)⟩,⟨(R u121 Z1279 121),Z5114,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1998,Z5861,Z1998,Z1998⟩,⟨(R u117 Z2744 117),Z6725,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R (R u79 Z752 79) u80 80),Z3854,Z7834,(R (R u79 Z752 79) u80 80)⟩,⟨(R u96 Z1421 96),(R Z5376 u106 106),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2210,Z6148,Z2210,Z2210⟩,⟨(R (R u57 Z2929 57) u58 58),Z7003,(R (R u57 Z2929 57) u58 58),(R (R u57 Z2929 57) u58 58)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R u128 (R u96 Z3310 96) 128),Z7269,(R u4 Z154 4)⟩,⟨(R u68 Z1004 68),(R (R Z4414 u62 62) u126 126),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u1 Z1663 1),Z5585,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u79 Z2437 79),Z6358,(R u79 Z2437 79),(R u79 Z2437 79)⟩⟩,⟨⟨(R u4 Z351 4),Z3531,(R Z7479 u80 80),(R u4 Z351 4)⟩,⟨Z1158,(R Z4659 u48 48),Z1158,Z1158⟩,⟨Z1865,(R (R (R Z5786 u62 62) u106 106) u126 126),Z1865,Z1865⟩,⟨Z2672,Z6579,Z2672,Z2672⟩⟩,⟨⟨(R Z595 u80 80),Z3721,Z7692,(R Z595 u80 80)⟩,⟨Z1319,(R (R Z5192 u62 62) u126 126),Z1319,Z1319⟩,⟨(R Z2055 u48 48),Z5974,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u117 Z2782 117),(R Z6791 u80 80),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z840 65),Z3886,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1450,(R (R Z5406 u62 62) u126 126),Z1450,Z1450⟩,⟨Z2238,Z6198,Z2238,Z2238⟩,⟨(R u121 Z2976 121),(R Z7074 u80 80),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u121 Z3039 121),Z7120,(R u1 Z16 1)⟩,⟨Z899,Z4188,Z899,Z899⟩,⟨(R u96 Z1528 96),(R Z5468 u106 106),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R Z2290 u106 106),Z6258,(R Z2290 u106 106),(R Z2290 u106 106)⟩⟩,⟨⟨(R u68 Z174 68),Z3373,Z7393,(R u68 Z174 68)⟩,⟨(R u117 Z1062 117),(R Z4539 u103 103),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1750,(R (R Z5703 u62 62) u126 126),Z1750,Z1750⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6438,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u65 Z422 65),Z3593,Z7535,(R u65 Z422 65)⟩,⟨Z1205,Z4708,Z1205,Z1205⟩,⟨Z1945,(R (R Z5816 u62 62) u126 126),Z1945,Z1945⟩,⟨Z2701,Z6634,Z2701,Z2701⟩⟩,⟨⟨(R u79 Z640 79),Z3775,Z7760,(R u79 Z640 79)⟩,⟨Z1358,(R (R Z5283 u62 62) u126 126),Z1358,Z1358⟩,⟨(R u57 Z2102 57),(R Z6042 u80 80),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2845 117),Z6861,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u128 Z3095 128),(R Z7188 u80 80),(R u65 Z33 65)⟩,⟨Z941,Z4295,Z941,Z941⟩,⟨(R u96 (R u79 Z1582 79) 96),(R (R Z5501 u62 62) u126 126),(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨Z2322,(R Z6302 u80 80),Z2322,Z2322⟩⟩,⟨⟨(R Z249 u14 14),Z3422,(R Z7432 u80 80),(R Z249 u14 14)⟩,⟨Z1100,(R Z4573 u106 106),Z1100,Z1100⟩,⟨Z1799,(R (R (R (R Z5736 u48 48) u62 62) u103 103) u126 126),Z1799,Z1799⟩,⟨Z2602,Z6498,Z2602,Z2602⟩⟩,⟨⟨(R Z490 u106 106),Z3641,Z7582,(R Z490 u106 106)⟩,⟨(R u57 Z1242 57),Z5058,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1973,(R (R (R Z5845 u48 48) u62 62) u126 126),Z1973,Z1973⟩,⟨(R u53 Z2729 53),Z6674,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u78 Z703 78),Z3808,Z7801,(R u78 Z703 78)⟩,⟨Z1393,(R (R Z5312 u62 62) u126 126),Z1393,Z1393⟩,⟨(R Z2159 u58 58),(R Z6112 u80 80),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u128 Z2902 128),(R Z6940 u80 80),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3237,Z7232,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z973 4),(R (R Z4361 u62 62) u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u96 Z1633 96),Z5551,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u78 Z2389 78),(R Z6328 u80 80),(R u78 Z2389 78),(R u78 Z2389 78)⟩⟩,⟨⟨(R Z307 u15 15),Z3488,(R Z7458 u80 80),(R Z307 u15 15)⟩,⟨Z1128,Z4634,Z1128,Z1128⟩,⟨(R u4 Z1837 4),(R (R Z5769 u48 48) u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2658,Z6549,Z2658,Z2658⟩⟩,⟨⟨(R u4 Z557 4),Z3690,Z7661,(R u4 Z557 4)⟩,⟨Z1291,(R (R (R Z5155 u62 62) u106 106) u126 126),Z1291,Z1291⟩,⟨Z2003,Z5867,Z2003,Z2003⟩,⟨(R u117 Z2749 117),Z6737,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R (R u79 Z756 79) u80 80),Z3861,Z7849,(R (R u79 Z756 79) u80 80)⟩,⟨(R u96 Z1425 96),(R Z5383 u48 48),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2217,Z6162,Z2217,Z2217⟩,⟨(R u121 Z2934 121),Z7020,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3321,Z7276,(R u4 Z158 4)⟩,⟨(R u68 Z1012 68),Z4420,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u65 Z1694 65),(R (R Z5665 u48 48) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u79 Z2446 79),Z6370,(R u79 Z2446 79),(R u79 Z2446 79)⟩⟩,⟨⟨(R u68 Z366 68),Z3543,Z7501,(R u68 Z366 68)⟩,⟨Z1163,(R (R (R Z4667 u48 48) u62 62) u126 126),Z1163,Z1163⟩,⟨(R u53 Z1885 53),(R (R Z5794 u62 62) u126 126),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2677,Z6585,Z2677,Z2677⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z3727,Z7701,(R (R Z620 u14 14) u15 15)⟩,⟨Z1328,Z5219,Z1328,Z1328⟩,⟨Z2070,Z5986,Z2070,Z2070⟩,⟨(R u117 Z2789 117),Z6801,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z851 65),Z3959,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1470,(R (R Z5410 u62 62) u126 126),Z1470,Z1470⟩,⟨Z2242,Z6210,Z2242,Z2242⟩,⟨(R u57 Z3001 57),(R Z7080 u80 80),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3060,Z7126,(R u65 Z21 65)⟩,⟨Z908,Z4199,Z908,Z908⟩,⟨(R u96 Z1537 96),Z5476,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R Z2294 u106 106),Z6270,(R Z2294 u106 106),(R Z2294 u106 106)⟩⟩,⟨⟨(R u1 Z181 1),Z3380,(R Z7409 u80 80),(R u1 Z181 1)⟩,⟨(R u117 Z1069 117),(R (R (R Z4548 u62 62) u103 103) u126 126),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1763 u106 106),(R (R Z5708 u103 103) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6457,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z430 65),Z3599,Z7543,(R u65 Z430 65)⟩,⟨(R u96 Z1210 96),(R (R Z4716 u62 62) u126 126),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z1951,(R Z5822 u48 48),Z1951,Z1951⟩,⟨Z2709,Z6646,Z2709,Z2709⟩⟩,⟨⟨(R u78 Z685 78),Z3782,Z7770,(R u78 Z685 78)⟩,⟨Z1366,(R Z5294 u48 48),Z1366,Z1366⟩,⟨(R u121 Z2126 121),Z6058,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2866,Z6874,Z2866,Z2866⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3102,(R Z7196 u80 80),(R u4 (R u1 Z37 1) 4)⟩,⟨Z950,(R (R Z4307 u62 62) u126 126),Z950,Z950⟩,⟨(R u96 (R u79 Z1587 79) 96),(R (R Z5506 u62 62) u126 126),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨Z2342,(R Z6308 u80 80),Z2342,Z2342⟩⟩,⟨⟨(R Z254 u14 14),Z3428,(R Z7440 u80 80),(R Z254 u14 14)⟩,⟨Z1115,(R (R (R Z4583 u62 62) u106 106) u126 126),Z1115,Z1115⟩,⟨Z1815,(R (R (R Z5745 u62 62) u103 103) u126 126),Z1815,Z1815⟩,⟨Z2609,Z6512,Z2609,Z2609⟩⟩,⟨⟨Z517,Z3649,Z7627,Z517⟩,⟨(R u57 Z1254 57),Z5076,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z1978,(R (R (R Z5850 u48 48) u62 62) u126 126),Z1978,Z1978⟩,⟨(R u53 Z2736 53),Z6689,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u79 Z744 79),Z3828,Z7808,(R u79 Z744 79)⟩,⟨Z1403,(R (R Z5338 u62 62) u126 126),Z1403,Z1403⟩,⟨Z2189,Z6124,Z2189,Z2189⟩,⟨Z2908,Z6964,Z2908,Z2908⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3263,Z7241,(R u4 Z143 4)⟩,⟨(R u4 Z982 4),Z4368,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R (R (R Z5570 u48 48) u62 62) u126 126),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2413,(R Z6334 u80 80),Z2413,Z2413⟩⟩,⟨⟨Z334,Z3495,(R Z7464 u80 80),Z334⟩,⟨Z1137,(R (R Z4642 u62 62) u126 126),Z1137,Z1137⟩,⟨(R u68 Z1853 68),(R Z5775 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2662,Z6557,Z2662,Z2662⟩⟩,⟨⟨(R u4 Z564 4),Z3707,Z7671,(R u4 Z564 4)⟩,⟨Z1300,(R (R (R Z5176 u48 48) u62 62) u126 126),Z1300,Z1300⟩,⟨Z2036,(R (R Z5872 u62 62) u126 126),Z2036,Z2036⟩,⟨Z2753,Z6757,Z2753,Z2753⟩⟩,⟨⟨(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),Z3868,(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48)⟩,⟨Z1430,(R (R Z5395 u62 62) u126 126),Z1430,Z1430⟩,⟨Z2222,(R Z6176 u80 80),Z2222,Z2222⟩,⟨(R u121 Z2938 121),Z7041,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3331,Z7284,(R u68 Z162 68)⟩,⟨Z1018,Z4491,Z1018,Z1018⟩,⟨Z1706,(R (R Z5685 u62 62) u126 126),Z1706,Z1706⟩,⟨(R u128 Z2483 128),Z6382,(R u128 Z2483 128),(R u128 Z2483 128)⟩⟩,⟨⟨(R u68 Z379 68),Z3550,Z7509,(R u68 Z379 68)⟩,⟨Z1174,Z4675,Z1174,Z1174⟩,⟨(R u117 Z1905 117),(R Z5801 u48 48),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2683,Z6602,Z2683,Z2683⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z3735,Z7723,(R u79 (R u78 Z626 78) 79)⟩,⟨Z1335,Z5232,Z1335,Z1335⟩,⟨(R Z2077 u103 103),Z5998,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u53 Z2808 53),Z6820,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z873,Z4143,Z873,Z873⟩,⟨Z1479,Z5414,Z1479,Z1479⟩,⟨(R Z2264 u48 48),Z6218,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u57 Z3011 57),Z7087,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u121 Z3026 121),Z7107,(R u1 Z9 1)⟩,⟨Z885,Z4179,Z885,Z885⟩,⟨Z1498,(R Z5424 u48 48),Z1498,Z1498⟩,⟨Z2274,Z6228,Z2274,Z2274⟩⟩,⟨⟨(R u68 Z167 68),Z3351,(R Z7298 u80 80),(R u68 Z167 68)⟩,⟨(R u53 Z1038 53),(R (R Z4508 u62 62) u126 126),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1726,Z5694,Z1726,Z1726⟩,⟨(R u128 Z2492 128),Z6410,(R u128 Z2492 128),(R u128 Z2492 128)⟩⟩,⟨⟨(R u1 Z395 1),Z3575,Z7516,(R u1 Z395 1)⟩,⟨Z1180,(R (R Z4686 u62 62) u126 126),Z1180,Z1180⟩,⟨Z1926,Z5807,Z1926,Z1926⟩,⟨Z2693,Z6614,Z2693,Z2693⟩⟩,⟨⟨(R u78 Z632 78),Z3746,Z7742,(R u78 Z632 78)⟩,⟨Z1340,(R (R Z5261 u48 48) u103 103),Z1340,Z1340⟩,⟨Z2082,Z6013,Z2082,Z2082⟩,⟨(R u53 Z2819 53),Z6831,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3075 u58 58) u64 64),Z7143,(R u65 Z26 65)⟩,⟨Z916,(R (R Z4245 u62 62) u126 126),Z916,Z916⟩,⟨Z1564,(R (R (R Z5492 u48 48) u62 62) u126 126),Z1564,Z1564⟩,⟨Z2306,Z6281,Z2306,Z2306⟩⟩,⟨⟨(R u65 Z208 65),Z3388,(R Z7423 u80 80),(R u65 Z208 65)⟩,⟨Z1087,(R (R Z4563 u48 48) u106 106),Z1087,Z1087⟩,⟨Z1782,(R (R (R Z5723 u62 62) u103 103) u126 126),Z1782,Z1782⟩,⟨(R Z2581 u58 58),Z6473,(R Z2581 u58 58),(R Z2581 u58 58)⟩⟩,⟨⟨(R Z461 u14 14),Z3613,Z7557,(R Z461 u14 14)⟩,⟨(R u96 Z1219 96),(R (R Z4723 u62 62) u126 126),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z1963,(R (R Z5835 u62 62) u126 126),Z1963,Z1963⟩,⟨Z2716,Z6658,Z2716,Z2716⟩⟩,⟨⟨(R u78 Z696 78),Z3792,Z7785,(R u78 Z696 78)⟩,⟨Z1377,Z5302,Z1377,Z1377⟩,⟨Z2141,Z6082,Z2141,Z2141⟩,⟨(R Z2884 u64 64),Z6904,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u121 (R u117 Z3148 117) 121),Z7212,(R u68 (R u65 Z64 65) 68)⟩,⟨Z961,(R Z4327 u103 103),Z961,Z961⟩,⟨Z1592,(R Z5534 u103 103),Z1592,Z1592⟩,⟨Z2348,(R Z6317 u80 80),Z2348,Z2348⟩⟩,⟨⟨(R u78 Z274 78),Z3446,(R Z7450 u80 80),(R u78 Z274 78)⟩,⟨Z1121,Z4600,Z1121,Z1121⟩,⟨(R u4 Z1825 4),(R (R (R Z5752 u62 62) u103 103) u126 126),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2623,Z6520,Z2623,Z2623⟩⟩,⟨⟨(R u79 Z532 79),Z3677,Z7648,(R u79 Z532 79)⟩,⟨(R u121 Z1274 121),Z5101,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1986,Z5856,Z1986,Z1986⟩,⟨(R u117 Z2741 117),Z6704,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u79 Z749 79),Z3837,Z7824,(R u79 Z749 79)⟩,⟨Z1418,(R (R (R Z5371 u62 62) u103 103) u126 126),Z1418,Z1418⟩,⟨Z2198,Z6138,Z2198,Z2198⟩,⟨(R u57 Z2926 57),Z6980,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R u128 Z3307 128),Z7259,(R u4 Z151 4)⟩,⟨(R u4 Z990 4),(R Z4396 u48 48),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R Z5582 u62 62) u126 126),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2428,Z6350,Z2428,Z2428⟩⟩,⟨⟨(R u4 Z345 4),Z3506,(R Z7475 u80 80),(R u4 Z345 4)⟩,⟨Z1154,(R Z4652 u48 48),Z1154,Z1154⟩,⟨(R u68 Z1862 68),(R (R (R Z5781 u62 62) u106 106) u126 126),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2668,Z6576,Z2668,Z2668⟩⟩,⟨⟨(R u68 Z586 68),Z3716,Z7685,(R u68 Z586 68)⟩,⟨(R Z1312 u58 58),Z5186,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R Z2052 u48 48),Z5966,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u53 Z2760 53),(R Z6782 u80 80),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z814 1),Z3883,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1439 96),Z5403,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2233,Z6190,Z2233,Z2233⟩,⟨(R u121 Z2944 121),(R Z7070 u80 80),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u121 Z3036 121),Z7114,(R u1 Z13 1)⟩,⟨Z890,(R (R Z4184 u62 62) u126 126),Z890,Z890⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5456 u103 103),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2285,Z6246,Z2285,Z2285⟩⟩,⟨⟨(R u68 Z171 68),Z3357,Z7384,(R u68 Z171 68)⟩,⟨(R u117 Z1056 117),(R (R Z4528 u48 48) u103 103),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1736,Z5699,Z1736,Z1736⟩,⟨Z2507,Z6426,Z2507,Z2507⟩⟩,⟨⟨(R u65 Z415 65),Z3586,Z7522,(R u65 Z415 65)⟩,⟨Z1195,(R (R Z4702 u62 62) u126 126),Z1195,Z1195⟩,⟨Z1938,(R (R Z5812 u62 62) u126 126),Z1938,Z1938⟩,⟨Z2697,Z6622,Z2697,Z2697⟩⟩,⟨⟨(R u79 Z637 79),Z3754,Z7755,(R u79 Z637 79)⟩,⟨Z1347,(R (R (R Z5275 u62 62) u106 106) u126 126),Z1347,Z1347⟩,⟨(R u57 Z2095 57),Z6030,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2833 117),Z6857,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3086,Z7168,(R u65 Z30 65)⟩,⟨Z935,Z4251,Z935,Z935⟩,⟨(R (R Z1577 u15 15) u32 32),(R (R Z5497 u62 62) u126 126),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2318,(R Z6297 u80 80),Z2318,Z2318⟩⟩,⟨⟨Z225,Z3417,(R Z7428 u80 80),Z225⟩,⟨Z1093,(R Z4568 u106 106),Z1093,Z1093⟩,⟨Z1790,(R (R (R Z5730 u62 62) u103 103) u126 126),Z1790,Z1790⟩,⟨Z2599,Z6486,Z2599,Z2599⟩⟩,⟨⟨(R u78 Z467 78),Z3633,Z7567,(R u78 Z467 78)⟩,⟨Z1231,(R (R Z4730 u62 62) u126 126),Z1231,Z1231⟩,⟨Z1969,(R Z5839 u48 48),Z1969,Z1969⟩,⟨(R u53 Z2725 53),Z6666,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z3803,Z7792,(R (R u78 Z700 78) u80 80)⟩,⟨Z1390,Z5309,Z1390,Z1390⟩,⟨Z2151,Z6106,Z2151,Z2151⟩,⟨Z2898,(R Z6934 u80 80),Z2898,Z2898⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z3233 u64 64),Z7224,(R u4 (R u1 Z90 1) 4)⟩,⟨Z968,(R Z4344 u48 48),Z968,Z968⟩,⟨(R u79 Z1596 79),(R Z5545 u106 106),(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨Z2376,(R Z6324 u80 80),Z2376,Z2376⟩⟩,⟨⟨(R Z303 u15 15),Z3472,(R Z7455 u80 80),(R Z303 u15 15)⟩,⟨Z1125,(R Z4624 u48 48),Z1125,Z1125⟩,⟨(R u4 Z1833 4),(R (R (R Z5759 u62 62) u106 106) u126 126),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2645,Z6538,Z2645,Z2645⟩⟩,⟨⟨(R u4 Z551 4),Z3686,Z7656,(R u4 Z551 4)⟩,⟨(R u121 Z1280 121),(R (R Z5136 u62 62) u126 126),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1999,(R (R Z5862 u62 62) u126 126),Z1999,Z1999⟩,⟨(R u117 Z2745 117),(R Z6733 u80 80),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R u79 Z753 79) u80 80),Z3858,Z7837,(R (R u79 Z753 79) u80 80)⟩,⟨Z1422,(R Z5378 u106 106),Z1422,Z1422⟩,⟨Z2212,Z6150,Z2212,Z2212⟩,⟨(R u121 Z2930 121),Z7005,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R u128 (R Z3311 u126 126) 128),Z7272,(R u4 Z155 4)⟩,⟨(R u68 Z1006 68),(R (R Z4415 u62 62) u126 126),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1680,(R (R Z5586 u62 62) u126 126),Z1680,Z1680⟩,⟨Z2439,Z6362,Z2439,Z2439⟩⟩,⟨⟨(R u4 Z352 4),Z3538,(R Z7483 u80 80),(R u4 Z352 4)⟩,⟨Z1160,(R Z4662 u48 48),Z1160,Z1160⟩,⟨Z1871,(R (R (R Z5788 u62 62) u106 106) u126 126),Z1871,Z1871⟩,⟨Z2673,Z6580,Z2673,Z2673⟩⟩,⟨⟨Z599,Z3722,Z7694,Z599⟩,⟨Z1322,(R (R Z5206 u62 62) u126 126),Z1322,Z1322⟩,⟨(R Z2056 u48 48),Z5978,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u117 Z2783 117),Z6795,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z843 65),Z3915,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1455,Z5407,Z1455,Z1455⟩,⟨Z2239,Z6202,Z2239,Z2239⟩,⟨(R u121 Z2981 121),(R Z7076 u80 80),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u121 Z3040 121),Z7122,(R u1 Z17 1)⟩,⟨Z901,Z4194,Z901,Z901⟩,⟨(R u96 (R u78 Z1529 78) 96),(R Z5469 u106 106),(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨(R Z2291 u106 106),Z6262,(R Z2291 u106 106),(R Z2291 u106 106)⟩⟩,⟨⟨Z175,Z3375,(R Z7399 u80 80),Z175⟩,⟨(R u117 Z1064 117),(R Z4542 u103 103),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1760 u106 106),Z5704,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6442,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u65 Z424 65),Z3594,Z7540,(R u65 Z424 65)⟩,⟨(R Z1206 u32 32),(R (R Z4713 u62 62) u126 126),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z1947,(R Z5817 u48 48),Z1947,Z1947⟩,⟨Z2704,Z6637,Z2704,Z2704⟩⟩,⟨⟨(R u79 Z641 79),Z3776,Z7763,(R u79 Z641 79)⟩,⟨Z1363,(R Z5285 u48 48),Z1363,Z1363⟩,⟨(R u121 Z2121 121),Z6046,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2847 117),Z6870,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u128 Z3096 128),(R Z7190 u80 80),(R u65 Z34 65)⟩,⟨Z943,Z4299,Z943,Z943⟩,⟨(R u96 Z1584 96),Z5502,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2323,(R Z6304 u80 80),Z2323,Z2323⟩⟩,⟨⟨(R Z250 u14 14),Z3424,(R Z7434 u80 80),(R Z250 u14 14)⟩,⟨Z1101,(R Z4575 u106 106),Z1101,Z1101⟩,⟨Z1805,(R (R Z5737 u48 48) u103 103),Z1805,Z1805⟩,⟨Z2606,Z6502,Z2606,Z2606⟩⟩,⟨⟨Z493,Z3642,Z7586,Z493⟩,⟨(R u57 Z1244 57),Z5059,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z1974,(R Z5846 u48 48),Z1974,Z1974⟩,⟨(R u53 Z2731 53),Z6677,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),Z3823,Z7803,(R (R u78 Z704 78) u80 80)⟩,⟨Z1394,Z5322,Z1394,Z1394⟩,⟨(R Z2160 u58 58),Z6114,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u128 Z2903 128),(R Z6943 u80 80),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R u128 Z3242 128),Z7234,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z976 4),(R (R Z4362 u62 62) u126 126),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u96 Z1634 96),(R (R Z5557 u62 62) u126 126),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R (R Z2395 u106 106) u126 126),(R Z6329 u80 80),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩⟩,⟨⟨(R u79 Z315 79),Z3489,(R Z7459 u80 80),(R u79 Z315 79)⟩,⟨Z1129,Z4635,Z1129,Z1129⟩,⟨(R u4 Z1838 4),(R (R (R (R Z5772 u48 48) u62 62) u106 106) u126 126),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2659,Z6550,Z2659,Z2659⟩⟩,⟨⟨(R u4 Z560 4),Z3691,Z7663,(R u4 Z560 4)⟩,⟨Z1294,(R (R Z5163 u62 62) u126 126),Z1294,Z1294⟩,⟨Z2030,(R (R Z5868 u62 62) u126 126),Z2030,Z2030⟩,⟨(R u117 Z2750 117),Z6743,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u79 Z757 79),Z3862,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u96 Z1426 96),(R (R Z5388 u62 62) u126 126),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2219,Z6164,Z2219,Z2219⟩,⟨(R u121 Z2935 121),Z7024,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3323,Z7279,(R u68 Z159 68)⟩,⟨(R u68 Z1013 68),Z4480,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u65 Z1698 65),(R (R (R Z5670 u62 62) u106 106) u126 126),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2448 u103 103),Z6374,(R Z2448 u103 103),(R Z2448 u103 103)⟩⟩,⟨⟨(R u68 Z367 68),Z3545,Z7502,(R u68 Z367 68)⟩,⟨Z1165,(R (R (R Z4668 u48 48) u62 62) u126 126),Z1165,Z1165⟩,⟨(R u53 Z1887 53),Z5795,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2678,Z6588,Z2678,Z2678⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z3729,Z7707,(R (R Z621 u14 14) u15 15)⟩,⟨Z1330,(R (R Z5220 u62 62) u126 126),Z1330,Z1330⟩,⟨Z2071,Z5990,Z2071,Z2071⟩,⟨(R Z2805 u126 126),Z6802,(R Z2805 u126 126),(R Z2805 u126 126)⟩⟩,⟨⟨Z859,(R (R Z3967 u62 62) u126 126),Z859,Z859⟩,⟨Z1471,Z5411,Z1471,Z1471⟩,⟨Z2245,Z6212,Z2245,Z2245⟩,⟨(R u57 Z3002 57),Z7083,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3061,Z7128,(R u65 Z22 65)⟩,⟨Z911,Z4220,Z911,Z911⟩,⟨(R u96 (R u78 Z1538 78) 96),Z5478,(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨Z2295,Z6273,Z2295,Z2295⟩⟩,⟨⟨(R u1 Z186 1),Z3382,(R Z7414 u80 80),(R u1 Z186 1)⟩,⟨Z1070,(R Z4550 u103 103),Z1070,Z1070⟩,⟨(R Z1764 u106 106),(R (R (R (R Z5715 u62 62) u103 103) u106 106) u126 126),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6458,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z436,Z3601,Z7552,Z436⟩,⟨Z1212,Z4718,Z1212,Z1212⟩,⟨Z1954,Z5823,Z1954,Z1954⟩,⟨Z2710,Z6648,Z2710,Z2710⟩⟩,⟨⟨(R u78 Z686 78),Z3784,Z7778,(R u78 Z686 78)⟩,⟨Z1367,(R (R (R Z5296 u48 48) u62 62) u126 126),Z1367,Z1367⟩,⟨(R u121 Z2128 121),Z6062,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2878,Z6875,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u57 (R u53 Z3116 53) 57),(R Z7199 u80 80),(R u4 (R u1 Z38 1) 4)⟩,⟨Z952,(R (R Z4308 u62 62) u126 126),Z952,Z952⟩,⟨(R u96 Z1588 96),Z5507,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2344,(R Z6310 u80 80),Z2344,Z2344⟩⟩,⟨⟨(R u78 Z262 78),Z3430,(R Z7442 u80 80),(R u78 Z262 78)⟩,⟨Z1116,(R (R (R Z4584 u62 62) u106 106) u126 126),Z1116,Z1116⟩,⟨(R Z1816 u103 103),(R Z5746 u103 103),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2610,Z6513,Z2610,Z2610⟩⟩,⟨⟨(R Z518 u15 15),Z3651,Z7637,(R Z518 u15 15)⟩,⟨(R u121 Z1265 121),(R (R Z5086 u62 62) u126 126),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1981,(R (R (R Z5852 u48 48) u62 62) u126 126),Z1981,Z1981⟩,⟨(R u117 Z2737 117),Z6690,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u79 Z745 79),Z3829,Z7809,(R u79 Z745 79)⟩,⟨Z1404,Z5339,Z1404,Z1404⟩,⟨Z2193,Z6126,Z2193,Z2193⟩,⟨(R u57 Z2920 57),Z6967,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R u128 (R u96 Z3297 96) 128),Z7242,(R u4 Z144 4)⟩,⟨(R u4 Z984 4),(R Z4379 u103 103),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5571 u48 48),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2415,(R Z6337 u80 80),Z2415,Z2415⟩⟩,⟨⟨(R u4 Z335 4),Z3498,(R Z7466 u80 80),(R u4 Z335 4)⟩,⟨Z1146,(R (R Z4643 u62 62) u126 126),Z1146,Z1146⟩,⟨(R u68 Z1854 68),(R Z5776 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2663,Z6558,Z2663,Z2663⟩⟩,⟨⟨(R u4 Z566 4),Z3708,Z7674,(R u4 Z566 4)⟩,⟨Z1302,(R (R Z5181 u62 62) u126 126),Z1302,Z1302⟩,⟨Z2040,Z5923,Z2040,Z2040⟩,⟨(R u53 Z2754 53),Z6758,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),Z3875,(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48)⟩,⟨(R u96 Z1431 96),(R Z5397 u48 48),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2223,Z6178,Z2223,Z2223⟩,⟨(R u121 Z2939 121),Z7042,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3335,Z7287,(R u68 Z163 68)⟩,⟨Z1023,Z4499,Z1023,Z1023⟩,⟨Z1712,(R Z5687 u48 48),Z1712,Z1712⟩,⟨Z2485,Z6386,Z2485,Z2485⟩⟩,⟨⟨(R Z384 u80 80),Z3563,Z7510,(R Z384 u80 80)⟩,⟨Z1176,Z4676,Z1176,Z1176⟩,⟨(R u117 Z1907 117),Z5802,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2684,Z6606,Z2684,Z2684⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z3737,Z7727,(R u79 (R u78 Z627 78) 79)⟩,⟨Z1336,(R (R Z5233 u62 62) u126 126),Z1336,Z1336⟩,⟨(R Z2078 u103 103),Z6002,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u53 Z2809 53),Z6821,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z875,(R Z4163 u48 48),Z875,Z875⟩,⟨Z1490,(R (R Z5415 u62 62) u126 126),Z1490,Z1490⟩,⟨Z2266,Z6220,Z2266,Z2266⟩,⟨(R u57 Z3012 57),Z7089,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u121 Z3027 121),Z7109,(R u1 Z10 1)⟩,⟨Z887,(R (R Z4181 u62 62) u126 126),Z887,Z887⟩,⟨Z1499,Z5428,Z1499,Z1499⟩,⟨Z2275,(R Z6234 u80 80),Z2275,Z2275⟩⟩,⟨⟨(R u68 Z168 68),Z3352,(R Z7301 u80 80),(R u68 Z168 68)⟩,⟨(R u53 Z1041 53),Z4510,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1729,Z5695,Z1729,Z1729⟩,⟨(R u128 Z2494 128),Z6414,(R u128 Z2494 128),(R u128 Z2494 128)⟩⟩,⟨⟨(R u1 Z396 1),Z3579,Z7517,(R u1 Z396 1)⟩,⟨Z1181,(R (R Z4687 u62 62) u126 126),Z1181,Z1181⟩,⟨Z1928,Z5808,Z1928,Z1928⟩,⟨Z2694,Z6616,Z2694,Z2694⟩⟩,⟨⟨(R u78 Z633 78),Z3749,Z7745,(R u78 Z633 78)⟩,⟨Z1341,(R (R (R Z5266 u62 62) u103 103) u126 126),Z1341,Z1341⟩,⟨Z2083,Z6014,Z2083,Z2083⟩,⟨(R u53 Z2820 53),Z6842,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z3078 u58 58) u64 64),Z7149,(R u65 Z27 65)⟩,⟨Z917,(R (R Z4246 u62 62) u126 126),Z917,Z917⟩,⟨Z1566,(R Z5493 u48 48),Z1566,Z1566⟩,⟨Z2310,Z6286,Z2310,Z2310⟩⟩,⟨⟨(R u65 Z212 65),Z3412,(R Z7425 u80 80),(R u65 Z212 65)⟩,⟨Z1088,(R (R Z4564 u48 48) u106 106),Z1088,Z1088⟩,⟨Z1787,(R (R Z5725 u48 48) u103 103),Z1787,Z1787⟩,⟨(R Z2582 u58 58),Z6474,(R Z2582 u58 58),(R Z2582 u58 58)⟩⟩,⟨⟨(R Z462 u14 14),Z3620,Z7558,(R Z462 u14 14)⟩,⟨(R u96 Z1222 96),(R (R Z4724 u62 62) u126 126),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z1965,Z5836,Z1965,Z1965⟩,⟨Z2717,Z6660,Z2717,Z2717⟩⟩,⟨⟨(R u78 Z697 78),Z3795,Z7787,(R u78 Z697 78)⟩,⟨Z1381,(R (R Z5305 u62 62) u126 126),Z1381,Z1381⟩,⟨Z2145,Z6086,Z2145,Z2145⟩,⟨Z2891,Z6910,Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R u121 (R u117 Z3149 117) 121),Z7215,(R u68 (R u65 Z65 65) 68)⟩,⟨Z964,(R Z4332 u106 106),Z964,Z964⟩,⟨(R u79 Z1593 79),(R (R Z5535 u48 48) u103 103),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2353,(R Z6318 u80 80),Z2353,Z2353⟩⟩,⟨⟨Z277,Z3469,(R Z7451 u80 80),Z277⟩,⟨Z1122,(R (R Z4614 u62 62) u126 126),Z1122,Z1122⟩,⟨(R u4 Z1827 4),(R Z5755 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2634,Z6526,Z2634,Z2634⟩⟩,⟨⟨(R u79 Z538 79),Z3680,Z7649,(R u79 Z538 79)⟩,⟨(R u121 Z1276 121),(R Z5105 u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1990,(R (R Z5858 u62 62) u126 126),Z1990,Z1990⟩,⟨(R u117 Z2742 117),(R Z6716 u80 80),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u79 Z750 79),Z3839,Z7827,(R u79 Z750 79)⟩,⟨(R Z1419 u32 32),(R Z5372 u103 103),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2206,Z6142,Z2206,Z2206⟩,⟨(R u57 Z2927 57),Z6985,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R u128 (R u96 Z3308 96) 128),Z7262,(R u4 Z152 4)⟩,⟨(R u68 Z999 68),Z4407,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u96 (R Z1653 u80 80) 96),Z5583,(R u96 (R Z1653 u80 80) 96),(R u96 (R Z1653 u80 80) 96)⟩,⟨(R u79 Z2431 79),Z6353,(R u79 Z2431 79),(R u79 Z2431 79)⟩⟩,⟨⟨(R u4 Z346 4),Z3527,(R Z7476 u80 80),(R u4 Z346 4)⟩,⟨Z1155,(R Z4655 u48 48),Z1155,Z1155⟩,⟨(R u68 Z1863 68),(R Z5783 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2669,Z6577,Z2669,Z2669⟩⟩,⟨⟨(R u68 Z587 68),Z3718,Z7688,(R u68 Z587 68)⟩,⟨(R Z1313 u58 58),(R (R Z5188 u62 62) u126 126),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2053,(R Z5969 u80 80),Z2053,Z2053⟩,⟨(R u53 Z2763 53),(R Z6784 u80 80),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z817 1),Z3884,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1444,Z5404,Z1444,Z1444⟩,⟨Z2236,Z6194,Z2236,Z2236⟩,⟨(R u121 Z2945 121),(R Z7071 u80 80),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u121 Z3037 121),Z7115,(R u1 Z14 1)⟩,⟨Z895,Z4186,Z895,Z895⟩,⟨(R (R (R Z1526 u14 14) u32 32) u62 62),(R (R (R Z5462 u62 62) u103 103) u126 126),(R (R (R Z1526 u14 14) u32 32) u62 62),(R (R (R Z1526 u14 14) u32 32) u62 62)⟩,⟨Z2287,Z6250,Z2287,Z2287⟩⟩,⟨⟨(R u68 Z172 68),Z3359,Z7386,(R u68 Z172 68)⟩,⟨(R u117 Z1058 117),(R Z4530 u103 103),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1738,(R (R Z5700 u62 62) u126 126),Z1738,Z1738⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6430,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z418 65),Z3589,Z7525,(R u65 Z418 65)⟩,⟨Z1198,(R (R Z4704 u62 62) u126 126),Z1198,Z1198⟩,⟨Z1939,(R (R Z5814 u62 62) u126 126),Z1939,Z1939⟩,⟨Z2699,Z6630,Z2699,Z2699⟩⟩,⟨⟨(R u79 Z638 79),Z3756,Z7756,(R u79 Z638 79)⟩,⟨Z1348,Z5277,Z1348,Z1348⟩,⟨(R u57 Z2097 57),Z6034,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u117 Z2836 117),Z6858,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u128 Z3090 128),Z7182,(R u65 Z31 65)⟩,⟨Z938,Z4252,Z938,Z938⟩,⟨(R u96 Z1580 96),Z5498,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2320,(R Z6298 u80 80),Z2320,Z2320⟩⟩,⟨⟨Z228,Z3418,(R Z7430 u80 80),Z228⟩,⟨Z1098,(R Z4569 u106 106),Z1098,Z1098⟩,⟨Z1791,(R (R Z5732 u48 48) u103 103),Z1791,Z1791⟩,⟨Z2600,Z6494,Z2600,Z2600⟩⟩,⟨⟨(R u78 Z472 78),Z3637,Z7574,(R u78 Z472 78)⟩,⟨Z1235,(R (R Z4731 u62 62) u126 126),Z1235,Z1235⟩,⟨Z1971,(R (R (R Z5841 u48 48) u62 62) u126 126),Z1971,Z1971⟩,⟨(R u53 Z2726 53),Z6668,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),Z3805,Z7794,(R (R u78 Z701 78) u80 80)⟩,⟨Z1391,(R (R Z5310 u62 62) u126 126),Z1391,Z1391⟩,⟨Z2154,(R Z6109 u80 80),Z2154,Z2154⟩,⟨(R u128 Z2900 128),(R Z6935 u80 80),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z3234 u64 64),Z7227,(R u4 (R u1 Z91 1) 4)⟩,⟨Z969,Z4355,Z969,Z969⟩,⟨Z1597,(R Z5547 u106 106),Z1597,Z1597⟩,⟨(R u78 Z2378 78),(R Z6325 u80 80),(R u78 Z2378 78),(R u78 Z2378 78)⟩⟩,⟨⟨Z304,Z3473,(R Z7456 u80 80),Z304⟩,⟨Z1126,Z4626,Z1126,Z1126⟩,⟨(R u4 Z1834 4),(R (R (R Z5766 u62 62) u106 106) u126 126),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2647,Z6542,Z2647,Z2647⟩⟩,⟨⟨(R u4 Z554 4),Z3688,Z7657,(R u4 Z554 4)⟩,⟨Z1282,(R (R Z5150 u48 48) u106 106),Z1282,Z1282⟩,⟨Z2000,(R (R Z5864 u62 62) u126 126),Z2000,Z2000⟩,⟨(R u117 Z2747 117),Z6734,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R (R u79 Z754 79) u80 80),Z3859,Z7838,(R (R u79 Z754 79) u80 80)⟩,⟨Z1423,(R Z5379 u106 106),Z1423,Z1423⟩,⟨Z2215,Z6154,Z2215,Z2215⟩,⟨(R u121 Z2932 121),Z7009,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3317,Z7274,(R u4 Z156 4)⟩,⟨(R u68 Z1008 68),(R (R Z4416 u62 62) u126 126),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u65 Z1689 65),(R Z5655 u103 103),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u79 Z2440 79),Z6365,(R u79 Z2440 79),(R u79 Z2440 79)⟩⟩,⟨⟨(R u4 Z353 4),Z3539,(R Z7484 u80 80),(R u4 Z353 4)⟩,⟨Z1161,(R (R (R Z4665 u48 48) u62 62) u126 126),Z1161,Z1161⟩,⟨(R u53 Z1874 53),(R Z5789 u48 48),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2674,Z6581,Z2674,Z2674⟩⟩,⟨⟨Z618,Z3725,Z7699,Z618⟩,⟨Z1325,Z5207,Z1325,Z1325⟩,⟨Z2067,Z5982,Z2067,Z2067⟩,⟨(R u117 Z2785 117),Z6798,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z845 65),(R Z3931 u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1461,Z5408,Z1461,Z1461⟩,⟨Z2240,Z6206,Z2240,Z2240⟩,⟨Z2999,(R Z7077 u80 80),Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u121 Z3041 121),Z7123,(R u1 Z18 1)⟩,⟨Z903,Z4195,Z903,Z903⟩,⟨(R u78 Z1532 78),(R (R (R Z5471 u62 62) u106 106) u126 126),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R Z2292 u106 106),Z6266,(R Z2292 u106 106),(R Z2292 u106 106)⟩⟩,⟨⟨(R u1 Z176 1),Z3376,(R Z7402 u80 80),(R u1 Z176 1)⟩,⟨(R u117 Z1065 117),(R (R (R Z4546 u62 62) u103 103) u126 126),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1761,(R (R Z5705 u62 62) u126 126),Z1761,Z1761⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6450,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z427 65),Z3595,Z7541,(R u65 Z427 65)⟩,⟨(R Z1207 u32 32),(R (R Z4714 u62 62) u126 126),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z1948,(R Z5819 u48 48),Z1948,Z1948⟩,⟨Z2706,Z6638,Z2706,Z2706⟩⟩,⟨⟨(R u78 Z683 78),Z3778,Z7764,(R u78 Z683 78)⟩,⟨Z1364,(R (R Z5290 u62 62) u126 126),Z1364,Z1364⟩,⟨(R u121 Z2123 121),Z6050,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2859,Z6871,Z2859,Z2859⟩⟩⟩,⟨⟨⟨Z35,(R u128 Z3097 128),(R Z7191 u80 80),Z35⟩,⟨Z944,(R (R Z4305 u62 62) u126 126),Z944,Z944⟩,⟨(R u96 (R u79 Z1585 79) 96),(R (R Z5504 u62 62) u126 126),(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩,⟨Z2325,(R Z6305 u80 80),Z2325,Z2325⟩⟩,⟨⟨Z251,Z3425,(R Z7435 u80 80),Z251⟩,⟨Z1113,(R (R (R Z4581 u62 62) u106 106) u126 126),Z1113,Z1113⟩,⟨(R Z1813 u103 103),(R Z5738 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2607,Z6506,Z2607,Z2607⟩⟩,⟨⟨(R Z514 u15 15),Z3644,Z7599,(R Z514 u15 15)⟩,⟨(R u57 Z1248 57),(R (R Z5071 u62 62) u126 126),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1975,(R (R (R Z5848 u48 48) u62 62) u126 126),Z1975,Z1975⟩,⟨(R u53 Z2732 53),Z6678,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u79 Z742 79),Z3826,Z7805,(R u79 Z742 79)⟩,⟨Z1397,(R (R Z5325 u62 62) u126 126),Z1397,Z1397⟩,⟨(R Z2161 u58 58),Z6118,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z2904,(R Z6944 u80 80),Z2904,Z2904⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R u128 Z3246 128),Z7235,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z978 4),(R (R Z4363 u62 62) u126 126),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u128 (R u96 Z1636 96) 128),(R (R Z5564 u62 62) u126 126),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨Z2401,(R Z6330 u80 80),Z2401,Z2401⟩⟩,⟨⟨(R u79 Z321 79),Z3491,(R Z7462 u80 80),(R u79 Z321 79)⟩,⟨Z1134,Z4638,Z1134,Z1134⟩,⟨(R u68 Z1848 68),(R (R Z5773 u48 48) u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2660,Z6553,Z2660,Z2660⟩⟩,⟨⟨(R u4 Z561 4),Z3692,Z7667,(R u4 Z561 4)⟩,⟨Z1296,(R (R Z5170 u62 62) u126 126),Z1296,Z1296⟩,⟨Z2031,(R (R Z5869 u62 62) u126 126),Z2031,Z2031⟩,⟨(R u117 Z2751 117),Z6745,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z3863,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u96 Z1427 96),Z5389,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2220,Z6170,Z2220,Z2220⟩,⟨(R u121 Z2936 121),Z7028,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3325,Z7280,(R u68 Z160 68)⟩,⟨(R u68 Z1015 68),(R Z4487 u48 48),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u65 Z1700 65),Z5675,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2481,Z6378,Z2481,Z2481⟩⟩,⟨⟨(R u68 Z372 68),Z3546,Z7503,(R u68 Z372 68)⟩,⟨Z1167,(R Z4670 u48 48),Z1167,Z1167⟩,⟨(R u53 Z1891 53),(R Z5798 u48 48),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2679,Z6589,Z2679,Z2679⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z3732,Z7708,(R (R Z622 u14 14) u15 15)⟩,⟨Z1331,Z5221,Z1331,Z1331⟩,⟨Z2072,Z5993,Z2072,Z2072⟩,⟨Z2806,Z6803,Z2806,Z2806⟩⟩,⟨⟨Z864,Z3971,Z864,Z864⟩,⟨Z1472,Z5412,Z1472,Z1472⟩,⟨Z2256,Z6214,Z2256,Z2256⟩,⟨(R u57 Z3003 57),Z7084,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3072,Z7134,(R u65 Z23 65)⟩,⟨Z913,Z4224,Z913,Z913⟩,⟨(R u96 (R u78 Z1540 78) 96),(R (R Z5479 u62 62) u126 126),(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨Z2297,Z6274,Z2297,Z2297⟩⟩,⟨⟨(R u65 Z202 65),Z3384,(R Z7416 u80 80),(R u65 Z202 65)⟩,⟨Z1076,(R Z4556 u106 106),Z1076,Z1076⟩,⟨Z1765,(R (R Z5718 u48 48) u103 103),Z1765,Z1765⟩,⟨Z2560,Z6462,Z2560,Z2560⟩⟩,⟨⟨Z440,Z3602,Z7553,Z440⟩,⟨(R u96 Z1213 96),Z4719,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z1957,(R (R Z5826 u62 62) u126 126),Z1957,Z1957⟩,⟨Z2713,Z6653,Z2713,Z2713⟩⟩,⟨⟨(R u78 Z687 78),Z3786,Z7782,(R u78 Z687 78)⟩,⟨Z1370,(R Z5297 u48 48),Z1370,Z1370⟩,⟨(R Z2131 u106 106),Z6070,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2880 u64 64),Z6878,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u57 (R u53 Z3122 53) 57),(R Z7200 u80 80),(R u4 (R u1 Z39 1) 4)⟩,⟨Z954,Z4309,Z954,Z954⟩,⟨(R u96 (R u79 Z1589 79) 96),(R (R Z5508 u62 62) u126 126),(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨Z2345,(R Z6313 u80 80),Z2345,Z2345⟩⟩,⟨⟨(R u78 Z263 78),Z3441,(R Z7444 u80 80),(R u78 Z263 78)⟩,⟨Z1117,(R Z4586 u106 106),Z1117,Z1117⟩,⟨(R Z1817 u103 103),(R (R (R Z5748 u62 62) u103 103) u126 126),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2611,Z6514,Z2611,Z2611⟩⟩,⟨⟨(R u79 Z525 79),Z3671,Z7639,(R u79 Z525 79)⟩,⟨(R u121 Z1268 121),Z5087,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1982,Z5853,Z1982,Z1982⟩,⟨(R u117 Z2738 117),Z6694,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u79 Z746 79),Z3830,Z7812,(R u79 Z746 79)⟩,⟨Z1410,(R Z5356 u48 48),Z1410,Z1410⟩,⟨Z2194,Z6130,Z2194,Z2194⟩,⟨(R u57 Z2921 57),Z6973,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R u128 Z3298 128),Z7245,(R u4 Z145 4)⟩,⟨(R u4 Z986 4),(R Z4384 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u96 Z1643 96),(R (R Z5575 u62 62) u126 126),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2418,(R Z6338 u80 80),Z2418,Z2418⟩⟩,⟨⟨(R u4 Z339 4),Z3500,(R Z7468 u80 80),(R u4 Z339 4)⟩,⟨Z1151,(R (R Z4644 u62 62) u126 126),Z1151,Z1151⟩,⟨(R u68 Z1857 68),(R (R (R Z5777 u62 62) u106 106) u126 126),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2665,Z6562,Z2665,Z2665⟩⟩,⟨⟨(R u68 Z574 68),Z3710,Z7676,(R u68 Z574 68)⟩,⟨Z1305,Z5183,Z1305,Z1305⟩,⟨Z2042,Z5954,Z2042,Z2042⟩,⟨(R u53 Z2756 53),Z6761,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R (R (R Z783 u15 15) u32 32) u48 48),Z3880,(R (R (R Z783 u15 15) u32 32) u48 48),(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨(R u96 Z1432 96),(R Z5399 u48 48),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2224,Z6182,Z2224,Z2224⟩,⟨(R u121 Z2941 121),Z7047,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3337,Z7288,(R u68 Z164 68)⟩,⟨(R u53 Z1027 53),(R (R Z4505 u62 62) u126 126),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1715,(R (R (R Z5691 u48 48) u62 62) u126 126),Z1715,Z1715⟩,⟨(R u128 Z2486 128),Z6394,(R u128 Z2486 128),(R u128 Z2486 128)⟩⟩,⟨⟨Z387,Z3566,Z7512,Z387⟩,⟨Z1177,Z4679,Z1177,Z1177⟩,⟨(R u117 Z1914 117),Z5803,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2690,Z6609,Z2690,Z2690⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z3738,Z7728,(R u79 (R u78 Z628 78) 79)⟩,⟨Z1337,Z5234,Z1337,Z1337⟩,⟨(R Z2079 u103 103),Z6006,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u53 Z2810 53),Z6823,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z877,Z4167,Z877,Z877⟩,⟨Z1495,Z5416,Z1495,Z1495⟩,⟨(R Z2267 u48 48),Z6222,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u57 Z3013 57),Z7091,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37279 ok37279)
