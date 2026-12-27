import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s22072 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1117024657037197319) (lf 90119) (lf 90119)) (node (lf 11068316686594672508964) (lf 963872581281824826) (lf 11068316686594672508964) (lf 11068316686594672508964)) (lf 121509793800333) (lf 8389533793)) (node (node (lf 10403045515) (lf 131948912312348) (lf 10403045515) (lf 10403045515)) (node (lf 101716973740181) (lf 1117018059967332448) (lf 101716973740181) (lf 101716973740181)) (lf 12618104419557713788998) (lf 3375413)) (node (node (lf 12147957909) (lf 1135043453861691422) (lf 12147957909) (lf 12147957909)) (node (lf 4094124077) (lf 8117504219226196017166) (lf 4094124077) (lf 4094124077)) (lf 6510288977) (lf 3391859)) (node (node (lf 10805772432) (lf 1135002771931267118) (lf 10805772432) (lf 10805772432)) (node (lf 13356277955) (lf 846768000148668454) (lf 13356277955) (lf 13356277955)) (lf 7584211025) (lf 1035923580733145134))) (node (node (node (lf 1335443) (lf 138546786844700) (lf 1335443) (lf 1335443)) (node (lf 105015240155303) (lf 8855464078357723643962) (lf 105015240155303) (lf 105015240155303)) (lf 53331750412365) (lf 3326217)) (node (node (lf 918828891648401540) (lf 94564442800158) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 31339772698647) (lf 9372081032898448162936) (lf 31339772698647) (lf 31339772698647)) (lf 66526963769431) (lf 3408193)) (node (node (lf 3825410071) (lf 837764095133827116) (lf 3825410071) (lf 3825410071)) (node (lf 103916399665325) (lf 8117360107336654782484) (lf 103916399665325) (lf 103916399665325)) (lf 108203214782563847118798886) (lf 3539327)) (node (node (lf 88255274414891845003001860) (lf 981883681256456244) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023044291) (lf 936849888300892216) (lf 127008023044291) (lf 127008023044291)) (lf 679987) (lf 837769595174993974))) (node (node (node (lf 581639) (lf 1080962874132037660) (lf 581639) (lf 581639)) (node (lf 132503030849709) (lf 981896875395989580) (lf 132503030849709) (lf 132503030849709)) (lf 941365585509941392) (lf 3227927)) (node (node (lf 3288473613) (lf 1144014369366392862) (lf 3288473613) (lf 3288473613)) (node (lf 1515577) (lf 855771899526365196) (lf 1515577) (lf 1515577)) (lf 14832853203) (lf 3424599)) (node (node (lf 32437673631771) (lf 9298140892434703007788) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228309023) (lf 7010609507207108591638) (lf 4228309023) (lf 4228309023)) (lf 136904835899561) (lf 139646903238684)) (node (node (lf 127005875364007) (lf 8855355989767643299894) (lf 127005875364007) (lf 127005875364007)) (node (lf 7047159881) (lf 891820489096872004) (lf 7047159881) (lf 7047159881)) (lf 136904835801273) (lf 1135009369739460666))) (node (node (node (lf 1253509) (lf 981896874993221660) (lf 1253509) (lf 1253509)) (node (lf 12148170915) (lf 1135020364117311566) (lf 12148170915) (lf 12148170915)) (lf 14832836819) (lf 3211559)) (node (node (lf 1812111379) (lf 119853210615838) (lf 1812111379) (lf 1812111379)) (node (lf 94905178124558541550665770) (lf 720658413281001486) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 14832853197) (lf 3424613)) (node (node (lf 51129237069837) (lf 8855256906177794457646) (lf 51129237069837) (lf 51129237069837)) (node (lf 140200551866543) (lf 8117360110635189665818) (lf 140200551866543) (lf 140200551866543)) (lf 2072805) (lf 819749699107340332)) (node (node (lf 12416524455) (lf 9298185933928534933558) (lf 12416524455) (lf 12416524455)) (node (lf 1679437) (lf 7674692301558441803812) (lf 1679437) (lf 1679437)) (lf 16980345020) (lf 126452897726560)))) (node (node (node (node (lf 548875) (lf 1135043454465704056) (lf 548875) (lf 548875)) (node (lf 103915728511117) (lf 981886979791339578) (lf 103915728511117) (lf 103915728511117)) (lf 1695823) (lf 991329)) (node (node (lf 42334217805837) (lf 1080989262411497500) (lf 42334217805837) (lf 42334217805837)) (node (lf 103916265447589) (lf 1117024657037197408) (lf 103916265447589) (lf 103916265447589)) (lf 14564384979) (lf 3408183)) (node (node (lf 47830836371475) (lf 8043564137036567134252) (lf 47830836371475) (lf 47830836371475)) (node (lf 33539064504349) (lf 7010456383720266088468) (lf 33539064504349) (lf 33539064504349)) (lf 1876069) (lf 3187075)) (node (node (lf 10805772432) (lf 9372026949020989390894) (lf 10805772432) (lf 10805772432)) (node (lf 55530236715075) (lf 1044926383753330726) (lf 55530236715075) (lf 55530236715075)) (lf 13577312605488242360368) (lf 1135002772669693998))) (node (node (node (lf 1089541) (lf 918828887084204060) (lf 1089541) (lf 1089541)) (node (lf 104465417232550) (lf 9298239979323086733370) (lf 104465417232550) (lf 104465417232550)) (lf 53331750412305) (lf 3260685)) (node (node (lf 81605370723237347941498886) (lf 95663954444318) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 93696104730988573316399126) (lf 936845487771353136) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 16711885015) (lf 3342661)) (node (node (lf 10268893333) (lf 7600977387255553949740) (lf 10268893333) (lf 10268893333)) (node (lf 103916332548268) (lf 792721505414152214) (lf 103916332548268) (lf 103916332548268)) (lf 15571148966) (lf 102263507337244)) (node (node (lf 8412490009117514285188) (lf 1116991671688233012) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486466154191170060422) (lf 882808891795603516) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 8389566565) (lf 1026920779524898870))) (node (node (node (lf 1630343) (lf 100062001020956) (lf 1630343) (lf 1630343)) (node (lf 8855234388183685070992) (lf 1080976068271931468) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1080978823225868432) (lf 3522845)) (node (node (lf 10805715087) (lf 1135009369000722462) (lf 10805715087) (lf 10805715087)) (node (lf 8120639513) (lf 972865489838211084) (lf 8120639513) (lf 8120639513)) (lf 120960977617050) (lf 3277145)) (node (node (lf 120409073868947) (lf 1116987273641721900) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638576148527) (lf 747685509408800794) (lf 34638576148527) (lf 34638576148527)) (lf 9150634525732254580904) (lf 102263507337246)) (node (node (lf 8486322024707362447494) (lf 8855401025763917086774) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 15638012103) (lf 990900780410830918) (lf 15638012103) (lf 15638012103)) (lf 136904768684216) (lf 1080976069681348684))) (node (node (node (lf 1384593) (lf 1144026463994478620) (lf 1384593) (lf 1384593)) (node (lf 12282388627) (lf 1080981565830070358) (lf 12282388627) (lf 12282388627)) (lf 14161584277) (lf 3391789)) (node (node (lf 12013707411) (lf 1144034160575987742) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124557991190806554) (lf 747685508603494414) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 138553297944780) (lf 3457383)) (node (node (lf 51131384569877) (lf 9297996778346138517550) (lf 51131384569877) (lf 51131384569877)) (node (lf 139650796044462) (lf 8117423161029972967450) (lf 139650796044462) (lf 139650796044462)) (lf 2072749) (lf 1035922481221517356)) (node (node (lf 15637749925) (lf 9298239977124063477814) (lf 15637749925) (lf 15637749925)) (node (lf 51132458639373) (lf 7231970450385677025328) (lf 51132458639373) (lf 51132458639373)) (lf 8523849849) (lf 138547391594592)))) (node (node (node (node (lf 1204357) (lf 94560953024540) (lf 1204357) (lf 1204357)) (node (lf 12684992677) (lf 9298140900131284402234) (lf 12684992677) (lf 12684992677)) (lf 12322920481182758518798) (lf 3416479)) (node (node (lf 81000834017453136398098436) (lf 1135039055815114780) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 846777897163571364) (lf 1144050653250650208) (lf 846777897163571364) (lf 846777897163571364)) (lf 14564384919) (lf 3359035)) (node (node (lf 118209782161559) (lf 9371729710346070769708) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094074925) (lf 828750302298963988) (lf 4094074925) (lf 4094074925)) (lf 15638241477) (lf 3416479)) (node (node (lf 11208532131) (lf 8855256909476329340980) (lf 11208532131) (lf 11208532131)) (node (lf 97926681079912863791333380) (lf 882802294725836848) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 132506789224625) (lf 837768495797583924))) (node (node (node (lf 565253) (lf 1116987273641295900) (lf 565253) (lf 565253)) (node (lf 104465350049934) (lf 7896134317226884448332) (lf 104465350049934) (lf 104465350049934)) (lf 101553310987325458780586000) (lf 3244303)) (node (node (lf 927820697673220230) (lf 98962489376798) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 105015777091735) (lf 720658413146783756) (lf 105015777091735) (lf 105015777091735)) (lf 16711884953) (lf 3359055)) (node (node (lf 10805780629) (lf 927836087681400876) (lf 10805780629) (lf 10805780629)) (node (lf 1135011022429913260) (lf 882793497961725974) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 57731273498697) (lf 8926265372)) (node (node (lf 1368103) (lf 9372026952319524274228) (lf 1368103) (lf 1368103)) (node (lf 5436416071) (lf 990895282852692028) (lf 5436416071) (lf 5436416071)) (lf 8523800663) (lf 1135007170716205110))) (node (node (node (lf 598041) (lf 918836583665713180) (lf 598041) (lf 598041)) (node (lf 1466419) (lf 8855464088253328293964) (lf 1466419) (lf 1466419)) (lf 1761491) (lf 3490079)) (node (node (lf 11879456909) (lf 1080976068271767582) (lf 11879456909) (lf 11879456909)) (node (lf 136901614280857) (lf 7674584201973245181964) (lf 136901614280857) (lf 136901614280857)) (lf 53332555816989) (lf 3473755)) (node (node (lf 119859250946194) (lf 9298185928430976794668) (lf 119859250946194) (lf 119859250946194)) (node (lf 69823216705583) (lf 855771900465889306) (lf 69823216705583) (lf 69823216705583)) (lf 811083) (lf 8926265374)) (node (node (lf 3825541159) (lf 9150566945342316298294) (lf 3825541159) (lf 3825541159)) (node (lf 15638077641) (lf 990910676015480920) (lf 15638077641) (lf 15638077641)) (lf 1007707) (lf 117656670437462))) (node (node (node (lf 1646761) (lf 1080981565829988380) (lf 1646761) (lf 1646761)) (node (lf 1482805) (lf 9298239994716249522262) (lf 1482805) (lf 1482805)) (lf 14832672917) (lf 3522861)) (node (node (lf 14161207443) (lf 136347495694366) (lf 14161207443) (lf 14161207443)) (node (lf 105015911276699) (lf 855771899660582926) (lf 105015911276699) (lf 105015911276699)) (lf 139652608213198) (lf 3391851)) (node (node (lf 10478164998020038606860) (lf 8855355985369596788782) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 516145) (lf 792723705108496420) (lf 516145) (lf 516145)) (lf 7584210991) (lf 1135001673023848492)) (node (node (lf 3154485291) (lf 7600977394952135344186) (lf 3154485291) (lf 3154485291)) (node (lf 12249052440094493409292) (lf 8117504237917893689392) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 8523817057) (lf 1035953267547095140)))) (node (node (node (node (lf 1204359) (lf 112155286552604) (lf 1204359) (lf 1204359)) (node (lf 26941189316623) (lf 1080966172667281466) (lf 26941189316623) (lf 26941189316623)) (lf 14027448463) (lf 3178761)) (node (node (lf 774698310208405636) (lf 783720896249823262) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 846777897163456660) (lf 9298240003512342544486) (lf 846777897163456660) (lf 846777897163456660)) (lf 118211661586583) (lf 3506491)) (node (node (lf 963870386017198214) (lf 819749696624312364) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 8389107757) (lf 936836693356052500) (lf 8389107757) (lf 8389107757)) (lf 127558718357668) (lf 3383707)) (node (node (lf 1351717) (lf 7600977391653600460852) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 990888685782925360) (lf 1630279) (lf 1630279)) (lf 958515) (lf 1116991672560844852))) (node (node (node (lf 1613957) (lf 1080959575597105180) (lf 1613957) (lf 1613957)) (node (lf 7583703087) (lf 9298086866831360507980) (lf 7583703087) (lf 7583703087)) (lf 132505178595473) (lf 3277077)) (node (node (lf 1187857) (lf 100062001020958) (lf 1187857) (lf 1187857)) (node (lf 855785096552530070) (lf 747685508469276684) (lf 855785096552530070) (lf 855785096552530070)) (lf 12765696388745191374874) (lf 3490127)) (node (node (lf 14563942553) (lf 8855401020266358947884) (lf 14563942553) (lf 14563942553)) (node (lf 4228341807) (lf 1044923084547358742) (lf 4228341807) (lf 4228341807)) (lf 136905372803303) (lf 131950455947292)) (node (node (lf 88858040197222780681601030) (lf 9297996782744185028662) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5973286981) (lf 936853186835775550) (lf 5973286981) (lf 5973286981)) (lf 2039929) (lf 102263641866298))) (node (node (node (lf 1253511) (lf 1116994970222805020) (lf 1253511) (lf 1253511)) (node (lf 3691405347) (lf 9372081008709192351820) (lf 3691405347) (lf 3691405347)) (lf 14698602707) (lf 3260709)) (node (node (lf 14027202705) (lf 1080977167783411742) (lf 14027202705) (lf 14027202705)) (node (lf 9150418326558640242840) (lf 7674638245168773726220) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 68725987057741) (lf 3375457)) (node (node (lf 15944730714125) (lf 9372026947921477763116) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823216672799) (lf 972865490777735194) (lf 69823216672799) (lf 69823216672799)) (lf 1974501) (lf 138547391594526)) (node (node (lf 7046766629) (lf 1116992771199860790) (lf 7046766629) (lf 7046766629)) (node (lf 5302214723) (lf 6936768495413189017636) (lf 5302214723) (lf 5302214723)) (lf 8389566525) (lf 1144034161046044762))) (node (node (node (lf 1812045835) (lf 1135026961187029020) (lf 1812045835) (lf 1812045835)) (node (lf 33538661720085) (lf 8855464095949909688410) (lf 33538661720085) (lf 33538661720085)) (lf 120960373522580) (lf 3457327)) (node (node (lf 83417800140907063963435012) (lf 1135033558256893982) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103366643826842) (lf 972865489972428814) (lf 103366643826842) (lf 103366643826842)) (lf 17047404750) (lf 3285391)) (node (node (lf 34636696838159) (lf 9298140893534214635566) (lf 34636696838159) (lf 34636696838159)) (node (lf 466993) (lf 936838893184614436) (lf 466993) (lf 466993)) (lf 8523735119) (lf 918829990421299246)) (node (node (lf 33538393350181) (lf 927843784262795322) (lf 33538393350181) (lf 33538393350181)) (node (lf 14832771277) (lf 7969930297422576746566) (lf 14832771277) (lf 14832771277)) (lf 1040481) (lf 1080990363332509798))))) (node (node (node (node (node (lf 548871) (lf 1135039056419192944) (lf 548871) (lf 548871)) (node (lf 11068316686594672508940) (lf 8855401027962940342330) (lf 11068316686594672508940) (lf 11068316686594672508940)) (lf 13758931085) (lf 1024113)) (node (node (lf 84671925944459) (lf 136347495694364) (lf 84671925944459) (lf 84671925944459)) (node (lf 103915996995749) (lf 1135032458745249888) (lf 103915996995749) (lf 103915996995749)) (lf 12618104419557713788950) (lf 3424565)) (node (node (lf 810731505810817156) (lf 1144052852273938462) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4094124061) (lf 720658413683654676) (lf 4094124061) (lf 4094124061)) (lf 1585320401323098192) (lf 3424627)) (node (node (lf 10805772432) (lf 1144009971320225838) (lf 10805772432) (lf 10805772432)) (node (lf 14161600707) (lf 855775199403425830) (lf 14161600707) (lf 14161600707)) (lf 7584161873) (lf 1080959577006932014))) (node (node (node (lf 1597587) (lf 139646432690204) (lf 1597587) (lf 1597587)) (node (lf 97318524477583) (lf 8855473085556978401338) (lf 97318524477583) (lf 97318524477583)) (lf 62127843434573) (lf 3178765)) (node (node (lf 1171471) (lf 1080958476085461022) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407855654) (lf 891790799799894030) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 53332287348761) (lf 3522881)) (node (node (lf 5972893719) (lf 8855274919476792344620) (lf 5972893719) (lf 5972893719)) (node (lf 139100906021045) (lf 720660612841160726) (lf 139100906021045) (lf 139100906021045)) (lf 108203214782563297027211302) (lf 94566925828124)) (node (node (lf 88255274414894044227608580) (lf 8855419039062914973748) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 127008023109831) (lf 972878685319921720) (lf 127008023109831) (lf 127008023109831)) (lf 111830139851395718072385586) (lf 981884783251111990))) (node (node (node (lf 1171591) (lf 1135006070465789980) (lf 1171591) (lf 1171591)) (node (lf 132503030833297) (lf 8855419052257054507084) (lf 132503030833297) (lf 132503030833297)) (lf 8855378520966094717072) (lf 3277079)) (node (node (lf 5435957261) (lf 102261024309278) (lf 5435957261) (lf 5435957261)) (node (lf 3825655861) (lf 882793497290637324) (lf 3825655861) (lf 3825655861)) (lf 14832853147) (lf 3473751)) (node (node (lf 50029859676187) (lf 1026915279752134700) (lf 50029859676187) (lf 50029859676187)) (node (lf 8523341879) (lf 7674737329858134196246) (lf 8523341879) (lf 8523341879)) (lf 136905372803273) (lf 94566925828126)) (node (node (lf 6715398561535624495238) (lf 9298077847537477845046) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13490512069) (lf 936856485370658884) (lf 13490512069) (lf 13490512069)) (lf 16712007896) (lf 1144016568860000314))) (node (node (node (lf 1384581) (lf 112156629106716) (lf 1384581) (lf 1384581)) (node (lf 12148170899) (lf 9150666037728258162766) (lf 12148170899) (lf 12148170899)) (lf 14564352197) (lf 3227943)) (node (node (lf 1812127763) (lf 1080983764853276702) (lf 1812127763) (lf 1812127763)) (node (lf 94905178124558541550665754) (lf 6124994650483552600078) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16980353243) (lf 3457381)) (node (node (lf 51131384569883) (lf 9297978763947629002798) (lf 51131384569883) (lf 51131384569883)) (node (lf 140200551833775) (lf 8560081968405024210970) (lf 140200551833775) (lf 140200551833775)) (lf 1876173) (lf 837764097616855084)) (node (node (lf 15637749927) (lf 8855473083357955145782) (lf 15637749927) (lf 15637749927)) (node (lf 51132727140421) (lf 8117360117232259432486) (lf 51132727140421) (lf 51132727140421)) (lf 2089087) (lf 131950321729632)))) (node (node (node (node (lf 286739) (lf 1144050653720461432) (lf 286739) (lf 286739)) (node (lf 12685025453) (lf 8412697184591615311930) (lf 12685025453) (lf 12685025453)) (lf 44535523106831) (lf 925793)) (node (node (lf 80999653353768227677749252) (lf 1135032458745249820) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103916265447573) (lf 1135039055815114848) (lf 103916265447573) (lf 103916265447573)) (lf 119311441748167) (lf 3424567)) (node (node (lf 47832447049751) (lf 783720899605282860) (lf 47832447049751) (lf 47832447049751)) (node (lf 33539064438813) (lf 738678309751390228) (lf 33539064438813) (lf 33539064438813)) (lf 57731139018789) (lf 3219847)) (node (node (lf 10805772432) (lf 9372080992216517935150) (lf 10805772432) (lf 10805772432)) (node (lf 55530505150531) (lf 828759099197292592) (lf 55530505150531) (lf 55530505150531)) (lf 16175145169) (lf 1144009971790233646))) (node (node (node (lf 106501) (lf 981879282806915100) (lf 106501) (lf 106501)) (node (lf 96768768655502) (lf 9372026955618059157562) (lf 96768768655502) (lf 96768768655502)) (lf 62127843418185) (lf 3293453)) (node (node (lf 113811198713999) (lf 1080959575597105182) (lf 113811198713999) (lf 113811198713999)) (node (lf 105015777091763) (lf 720654015100207116) (lf 105015777091763) (lf 105015777091763)) (lf 14564384921) (lf 3244363)) (node (node (lf 10805780631) (lf 918828888426643500) (lf 10805780631) (lf 10805780631)) (node (lf 1135011022429913260) (lf 828750302433181718) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 15503769766) (lf 112159112134684)) (node (node (lf 8412526037914533249156) (lf 1135006070466150452) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486466157489772093574) (lf 891816091050360892) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 8389566517) (lf 1080963975053443126))) (node (node (node (lf 598023) (lf 1080963973643681820) (lf 598023) (lf 598023)) (node (lf 1080961229026328720) (lf 1117004865827766348) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 1728595) (lf 3408159)) (node (node (lf 11879456911) (lf 1144016568389681182) (lf 11879456911) (lf 11879456911)) (node (lf 136901614297269) (lf 990879888347725836) (lf 136901614297269) (lf 136901614297269)) (lf 1810525) (lf 3359067)) (node (node (lf 120409073868939) (lf 1135001672419639340) (lf 120409073868939) (lf 120409073868939)) (node (lf 34638576148511) (lf 792721505682587674) (lf 34638576148511) (lf 34638576148511)) (lf 9150666052579047833768) (lf 112159112134686)) (node (node (lf 1384489) (lf 9298122883533751631926) (lf 1384489) (lf 1384489)) (node (lf 14027399365) (lf 972891879459455056) (lf 14027399365) (lf 14027399365)) (lf 136904768684216) (lf 1135019265209892940))) (node (node (node (lf 1646737) (lf 113256140750876) (lf 1646737) (lf 1646737)) (node (lf 12550824099) (lf 1117010363385905238) (lf 12550824099) (lf 12550824099)) (lf 14832836805) (lf 3440941)) (node (node (lf 14161191059) (lf 125351037239326) (lf 14161191059) (lf 14161191059)) (node (lf 105016045559987) (lf 792721504877281294) (lf 105016045559987) (lf 105016045559987)) (lf 17114554583) (lf 3506535)) (node (node (lf 51131384569869) (lf 9371783754641110941742) (lf 51131384569869) (lf 51131384569869)) (node (lf 516157) (lf 8560226083593100328986) (lf 516157) (lf 516157)) (lf 1679533) (lf 1080958477495304236)) (node (node (lf 12416589993) (lf 9372026953419035902006) (lf 12416589993) (lf 12416589993)) (node (lf 12249052440094493458500) (lf 7674692308155511570480) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 8523849825) (lf 138547525812320)))) (node (node (node (node (lf 1335429) (lf 98959536406556) (lf 1335429) (lf 1335429)) (node (lf 12684992653) (lf 9371927876426256826426) (lf 12684992653) (lf 12684992653)) (lf 12322920480632667160590) (lf 3514795)) (node (node (lf 112709673787531) (lf 1144046255204073500) (lf 112709673787531) (lf 112709673787531)) (node (lf 846777897163571348) (lf 1144052852273938528) (lf 846777897163571348) (lf 846777897163571348)) (lf 119311441649815) (lf 3391803)) (node (node (lf 819738705199775878) (lf 6862999537914772619308) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 4094074909) (lf 846764700808478740) (lf 4094074909) (lf 4094074909)) (lf 15638241445) (lf 3473789)) (node (node (lf 12013838499) (lf 9297978767246163886132) (lf 12013838499) (lf 12013838499)) (node (lf 13758931139) (lf 891809493980594224) (lf 13758931139) (lf 13758931139)) (lf 132506722107568) (lf 981883683739484212))) (node (node (node (lf 1155205) (lf 1135001672419213340) (lf 1155205) (lf 1155205)) (node (lf 1450033) (lf 8412643151291691417676) (lf 1450033) (lf 1450033)) (lf 132505178595533) (lf 3178773)) (node (node (lf 7600842263877932630150) (lf 1116991671687872542) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 105015642841255) (lf 7010438364923710062604) (lf 105015642841255) (lf 105015642841255)) (lf 1117012018962432152) (lf 3408207)) (node (node (lf 12416393365) (lf 8855364991469339918380) (lf 12416393365) (lf 12416393365)) (node (lf 138551150149804) (lf 936836693490270230) (lf 138551150149804) (lf 138551150149804)) (lf 132506789404901) (lf 9060483100)) (node (node (lf 56628003282983) (lf 9298276004821570879540) (lf 56628003282983) (lf 56628003282983)) (node (lf 5973286983) (lf 1044938478381236284) (lf 5973286983) (lf 5973286983)) (lf 7986798679) (lf 918836587491065914))) (node (node (node (lf 598057) (lf 102261024309276) (lf 598057) (lf 598057)) (node (lf 3691421747) (lf 9150666036628746534988) (lf 3691421747) (lf 3691421747)) (lf 1794259) (lf 3522847)) (node (node (lf 14026940557) (lf 1117004865827602462) (lf 14026940557) (lf 14026940557)) (node (lf 833265998702641304) (lf 6936768482219049484300) (lf 833265998702641304) (lf 833265998702641304)) (lf 68725718605901) (lf 3490139)) (node (node (lf 119859250946186) (lf 9298194935630231552044) (lf 119859250946186) (lf 119859250946186)) (node (lf 69823216705567) (lf 882793498230161434) (lf 69823216705567) (lf 69823216705567)) (lf 811051) (lf 131950321729566)) (node (node (lf 7046766631) (lf 9298140897932261146678) (lf 7046766631) (lf 7046766631)) (node (lf 15638143177) (lf 1044953871544025176) (lf 15638143177) (lf 15638143177)) (lf 1007675) (lf 1135024762768031830))) (node (node (node (lf 7379454317793767374980) (lf 1135024762163740700) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 33538930286629) (lf 1080983764853325914) (lf 33538930286629) (lf 33538930286629)) (lf 120960776290500) (lf 3359023)) (node (node (lf 12013756563) (lf 138546787385374) (lf 12013756563) (lf 12013756563)) (node (lf 104466222637234) (lf 882793497424855054) (lf 104466222637234) (lf 104466222637234)) (lf 14631485646) (lf 3457387)) (node (node (lf 17044242358287) (lf 927837187193028654) (lf 17044242358287) (lf 17044242358287)) (node (lf 4094107697) (lf 828752502127525924) (lf 4094107697) (lf 4094107697)) (lf 8523735143) (lf 1144008872278605868)) (node (node (lf 3959791659) (lf 918836585008037946) (lf 3959791659) (lf 3959791659)) (node (lf 121510062301381) (lf 8560280138883256778800) (lf 121510062301381) (lf 121510062301381)) (lf 1040505) (lf 1080989263820882020)))) (node (node (node (node (lf 1204363) (lf 6442696732) (lf 1204363) (lf 1204363)) (node (lf 91277957943850287122169894) (lf 1116994970223116346) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 13893165199) (lf 3211529)) (node (node (lf 918813498284261508) (lf 837764092583575582) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1499191) (lf 9298276037806919712880) (lf 1499191) (lf 1499191)) (lf 14430036119) (lf 3522875)) (node (node (lf 963870385950048390) (lf 8855256905078282829868) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8389107741) (lf 972865490375082004) (lf 8389107741) (lf 8389107741)) (lf 1892455) (lf 3408255)) (node (node (lf 55528894341157) (lf 918833286473154612) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630687948871) (lf 1044931881311469616) (lf 56630687948871) (lf 56630687948871)) (lf 974931) (lf 1135006071070359604))) (node (node (node (lf 122887) (lf 1135002771930857500) (lf 122887) (lf 122887)) (node (lf 7583703085) (lf 963882476886474828) (lf 7583703085) (lf 7583703085)) (lf 132505178579145) (lf 3293461)) (node (node (lf 1140973581) (lf 1080963973643681822) (lf 1140973581) (lf 1140973581)) (node (lf 828762948696850582) (lf 792721504743063564) (lf 828762948696850582) (lf 828762948696850582)) (lf 12765696388745191309338) (lf 3539279)) (node (node (lf 14564139161) (lf 9298122878036193493036) (lf 14564139161) (lf 14564139161)) (node (lf 4228341791) (lf 6494001593950499291158) (lf 4228341791) (lf 4228341791)) (lf 136904835915977) (lf 136348368306204)) (node (node (lf 88859811084653856798556166) (lf 9371783759039157452854) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047028805) (lf 972881983854805054) (lf 7047028805) (lf 7047028805)) (lf 8121032793) (lf 1080966174076698682))) (node (node (node (lf 1384583) (lf 1135009369000722460) (lf 1384583) (lf 1384583)) (node (lf 3691405331) (lf 1026933971449806926) (lf 3691405331) (lf 3691405331)) (lf 14430134467) (lf 3309861)) (node (node (lf 7674638256168252850316) (lf 1135020364117164062) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1116994424628641944) (lf 8117360102938608271372) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 53332555702301) (lf 3473761)) (node (node (lf 33537051025429) (lf 9372080991117006307372) (lf 33537051025429) (lf 33537051025429)) (node (lf 69823216607263) (lf 990879889287249946) (lf 69823216607263) (lf 69823216607263)) (lf 2072817) (lf 138547525812254)) (node (node (lf 3825606697) (lf 1135007169977778230) (lf 3825606697) (lf 3825606697)) (node (lf 6107553867) (lf 7674638258362913259556) (lf 6107553867) (lf 6107553867)) (lf 8389369917) (lf 125353251864672))) (node (node (node (lf 5033287691) (lf 1144034160575987740) (lf 5033287691) (lf 5033287691)) (node (lf 93091568025198314593337380) (lf 9150666044325327929434) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 120960776175764) (lf 3506479)) (node (node (lf 10182728842672787832836) (lf 1117024657037197342) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 104466155454618) (lf 990879888481943566) (lf 104466155454618) (lf 104466155454618)) (lf 53332555800657) (lf 3375473)) (node (node (lf 1288063580369010710) (lf 1026916379263762478) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 1441185969646010416) (lf 990882088713158692) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 8523735087) (lf 95666437881902)) (node (node (lf 26941055082509) (lf 8855364999165921312826) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301325) (lf 8560280156475442823248) (lf 121510062301325) (lf 121510062301325)) (lf 8389599345) (lf 1135033558861054054))))) (node (node (node (node (node (lf 155659) (lf 1135039056553410672) (lf 155659) (lf 155659)) (node (lf 103915728511141) (lf 9150548933142830039098) (lf 103915728511141) (lf 103915728511141)) (lf 14832738445) (lf 1024097)) (node (node (lf 1155085) (lf 138546787385372) (lf 1155085) (lf 1155085)) (node (lf 103915996995733) (lf 1080990361923141728) (lf 103915996995733) (lf 103915996995733)) (lf 12618104419557713690646) (lf 3473717)) (node (node (lf 1237015) (lf 6641611587432091074604) (lf 1237015) (lf 1237015)) (node (lf 8389107771) (lf 7010438369321756573716) (lf 8389107771) (lf 8389107771)) (lf 827491) (lf 3252619)) (node (node (lf 1319064) (lf 9150666020136072118318) (lf 1319064) (lf 1319064)) (node (lf 115462010077379) (lf 936839992696242214) (lf 115462010077379) (lf 115462010077379)) (lf 7584161841) (lf 1080959577141149742))) (node (node (node (lf 1597603) (lf 810742494416699420) (lf 1597603) (lf 1597603)) (node (lf 105015240155279) (lf 9298194943326812946490) (lf 105015240155279) (lf 105015240155279)) (lf 53331750412361) (lf 3195149)) (node (node (lf 43433863667727) (lf 1116987273641295902) (lf 43433863667727) (lf 43433863667727)) (node (lf 93696104730989123407855638) (lf 936826794463068174) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 103972048137830297584074776) (lf 3547567)) (node (node (lf 3825410069) (lf 9150422824656682041388) (lf 3825410069) (lf 3825410069)) (node (lf 139100906021037) (lf 6493947550754970746902) (lf 139100906021037) (lf 139100906021037)) (lf 128108608413863) (lf 95666437472284)) (node (node (lf 99517413499043) (lf 9150566944242804670516) (lf 99517413499043) (lf 99517413499043)) (node (lf 7896134315035445444742) (lf 990893083829436472) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1728691) (lf 100064484393014))) (node (node (node (lf 1237127) (lf 837769590141796380) (lf 1237127) (lf 1237127)) (node (lf 797232803100295312) (lf 9298140910026889052236) (lf 797232803100295312) (lf 797232803100295312)) (lf 1080978823360118928) (lf 3375389)) (node (node (lf 5436219409) (lf 1080966172666970142) (lf 5436219409) (lf 5436219409)) (node (lf 8120639543) (lf 891800696545394700) (lf 8120639543) (lf 8120639543)) (lf 121510733439131) (lf 3539287)) (node (node (lf 50031738724379) (lf 1035922479141093420) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228243487) (lf 8117504223624242528278) (lf 4228243487) (lf 4228243487)) (lf 136905372803241) (lf 95666437472286)) (node (node (lf 8486285992611741450374) (lf 8855364996966898057270) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027399367) (lf 990899680899203140) (lf 14027399367) (lf 14027399367)) (lf 16712007864) (lf 963882479369502796))) (node (node (node (lf 1646725) (lf 1080976068271767580) (lf 1646725) (lf 1646725)) (node (lf 12550856883) (lf 9298239990318203011150) (lf 12550856883) (lf 12550856883)) (lf 14564352149) (lf 3260711)) (node (node (lf 10134659219) (lf 1117012562409111582) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558541550600218) (lf 7305586271203111387150) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 139103053766861) (lf 3408231)) (node (node (lf 33537050976269) (lf 837765194645454894) (lf 33537050976269) (lf 33537050976269)) (node (lf 105015844192430) (lf 6936804518712649908250) (lf 105015844192430) (lf 105015844192430)) (lf 1876141) (lf 918828890909671468)) (node (node (lf 11879653541) (lf 9298194941127789690934) (lf 11879653541) (lf 11879653541)) (node (lf 44535388872717) (lf 8117504232420335550502) (lf 44535388872717) (lf 44535388872717)) (lf 14093884496544902529086) (lf 131950455947360)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144052852743716988) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879686285) (lf 8855419042361449857082) (lf 11879686285) (lf 11879686285)) (lf 12322920481182758551622) (lf 3162371)) (node (node (lf 81000833945388945089052676) (lf 1080990361923141660) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 101716973625493) (lf 1144046255204073568) (lf 101716973625493) (lf 101716973625493)) (lf 119311441748119) (lf 3473719)) (node (node (lf 84022336846697872777953286) (lf 8855220876281263800364) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 68723570860077) (lf 747685509006147604) (lf 68723570860077) (lf 68723570860077)) (lf 13134604255219359170628) (lf 3375485)) (node (node (lf 1335331) (lf 8043600170231632674868) (lf 1335331) (lf 1335331)) (node (lf 55530505183301) (lf 846773497706807344) (lf 55530505183301) (lf 55530505183301)) (lf 16175145137) (lf 819754097153851444))) (node (node (node (lf 172037) (lf 94564442800156) (lf 172037) (lf 172037)) (node (lf 104465417232526) (lf 9298276008120105762874) (lf 104465417232526) (lf 104465417232526)) (lf 62128917192781) (lf 3162383)) (node (node (lf 113811198697611) (lf 1135002771930857502) (lf 113811198697611) (lf 113811198697611)) (node (lf 101717107957911) (lf 720657313635139596) (lf 101717107957911) (lf 101717107957911)) (lf 136903762043081) (lf 3375437)) (node (node (lf 12416393367) (lf 8855355984270085161004) (lf 12416393367) (lf 12416393367)) (node (lf 138551150198964) (lf 846764700942696470) (lf 138551150198964) (lf 138551150198964)) (lf 1908841) (lf 117656670355484)) (node (node (lf 8412526040113556504708) (lf 1144013269855109172) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646665) (lf 936852087324147772) (lf 1646665) (lf 1646665)) (lf 7852564533) (lf 1116992772072472630))) (node (node (node (lf 598021) (lf 1135007169977434140) (lf 598021) (lf 598021)) (node (lf 1080961229026295952) (lf 1135019264605683788) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 6107619411) (lf 3440927)) (node (node (lf 14026940559) (lf 927853678659469342) (lf 14026940559) (lf 14026940559)) (node (lf 136901614297257) (lf 1044923083876270092) (lf 136901614297257) (lf 136901614297257)) (lf 53332555817037) (lf 3391835)) (node (node (lf 102264984453258) (lf 1144008871808598060) (lf 102264984453258) (lf 102264984453258)) (node (lf 69823216705591) (lf 828750302701617178) (lf 69823216705591) (lf 69823216705591)) (lf 9150666052578913616040) (lf 117656670355486)) (node (node (lf 2751782949) (lf 981884780768084022) (lf 2751782949) (lf 2751782949)) (node (lf 15638012101) (lf 990906277968969808) (lf 15638012101) (lf 15638012101)) (lf 1024123) (lf 1144026464464650316))) (node (node (node (lf 1384601) (lf 1080977167783411740) (lf 1384601) (lf 1384601)) (node (lf 12550824083) (lf 1135024762163822678) (lf 12550824083) (lf 12550824083)) (lf 14832836757) (lf 3457325)) (node (node (lf 10403111059) (lf 126450683084830) (lf 10403111059) (lf 10403111059)) (node (lf 105016045559963) (lf 828750301896310798) (lf 105016045559963) (lf 105016045559963)) (lf 17114554575) (lf 3539303)) (node (node (lf 10478164980977407000588) (lf 7600977388355065577518) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4228325425) (lf 8117540254620284813338) (lf 4228325425) (lf 4228325425)) (lf 1135039062795190444) (lf 1080958477629521964)) (node (node (lf 15637815465) (lf 9298276005921082507318) (lf 15637815465) (lf 15637815465)) (node (lf 12249052440094493458444) (lf 7674728336952530599984) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 1040509) (lf 139646903238752)))) (node (node (node (node (lf 1597573) (lf 100059182252060) (lf 1597573) (lf 1597573)) (node (lf 846773498580074636) (lf 1026922976333529146) (lf 846773498580074636) (lf 846773498580074636)) (lf 14027448519) (lf 3547567)) (node (node (lf 112711552835723) (lf 1135043453861691420) (lf 112711552835723) (lf 112711552835723)) (node (lf 828761849185206420) (lf 9150666049822886068324) (lf 828761849185206420) (lf 828761849185206420)) (lf 14430134471) (lf 3440955)) (node (node (lf 963853893275631750) (lf 8855247897879028072492) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8389107765) (lf 855771900063236116) (lf 8389107765) (lf 8389107765)) (lf 128108474179749) (lf 3506557)) (node (node (lf 12013854883) (lf 837768493180338228) (lf 12013854883) (lf 12013854883)) (node (lf 15369609413) (lf 936845490254381104) (lf 15369609413) (lf 15369609413)) (lf 974965) (lf 98964972765236))) (node (node (node (lf 1220741) (lf 1144008871808172060) (lf 1220741) (lf 1220741)) (node (lf 3288719405) (lf 8855365009061525962828) (lf 3288719405) (lf 3288719405)) (lf 114912858316945) (lf 3195157)) (node (node (lf 927837190414786694) (lf 1135006070465789982) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 105015642841239) (lf 720660612170072076) (lf 105015642841239) (lf 105015642841239)) (lf 1794139) (lf 3440975)) (node (node (lf 14563877013) (lf 9298086849239174463532) (lf 14563877013) (lf 14563877013)) (node (lf 1564735) (lf 972865490509299734) (lf 1564735) (lf 1564735)) (lf 136904835916005) (lf 125353251864604)) (node (node (lf 56628003266595) (lf 837769592691966006) (lf 56628003266595) (lf 56628003266595)) (node (lf 7047028807) (lf 882809991307231294) (lf 7047028807) (lf 7047028807)) (lf 7986798647) (lf 963872583764852794))) (node (node (node (lf 79791760605869320014184452) (lf 1026922976333217820) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3959857203) (lf 9298239989218691383372) (lf 3959857203) (lf 3959857203)) (lf 1728707) (lf 3178789)) (node (node (lf 11879587985) (lf 1135019264605519902) (lf 11879587985) (lf 11879587985)) (node (lf 1116994424628740264) (lf 7010555458514021908492) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 51133398229021) (lf 3539291)) (node (node (lf 981886983751221386) (lf 9150666019036560490540) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 34638307647519) (lf 891800697484918810) (lf 34638307647519) (lf 34638307647519)) (lf 614443) (lf 131950455947294)) (node (node (lf 3288670245) (lf 1026920777310273590) (lf 3288670245) (lf 3288670245)) (node (lf 5302231115) (lf 1044956070567280732) (lf 5302231115) (lf 5302231115)) (lf 2072701) (lf 1144031962022789206))) (node (node (node (lf 1138699) (lf 119853210615836) (lf 1138699) (lf 1138699)) (node (lf 33538930286613) (lf 1117012562409160794) (lf 33538930286613) (lf 33538930286613)) (lf 120960776290452) (lf 3408175)) (node (node (lf 14161240211) (lf 139646433230878) (lf 14161240211) (lf 14161240211)) (node (lf 855787295844221082) (lf 891800696679612430) (lf 855787295844221082) (lf 855787295844221082)) (lf 17047437526) (lf 3506539)) (node (node (lf 34636696870935) (lf 981880382721572910) (lf 34636696870935) (lf 34636696870935)) (node (lf 499769) (lf 846766900637040676) (lf 499769) (lf 499769)) (lf 7449927759) (lf 819750798618968110)) (node (node (lf 3959808043) (lf 8855355991966666555450) (lf 3959808043) (lf 3959808043)) (node (lf 14027432133) (lf 7969840217733447778360) (lf 14027432133) (lf 14027432133)) (lf 8523751521) (lf 1135032459349426276)))) (node (node (node (node (lf 1335435) (lf 131948911771676) (lf 1335435) (lf 1335435)) (node (lf 91277957943850287122169870) (lf 1135009369001033786) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 114363102445710) (lf 3227913)) (node (node (lf 7527046280383705464964) (lf 918828887084204062) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 34638441930791) (lf 9372063014101892137072) (lf 34638441930791) (lf 34638441930791)) (lf 972895731106496662) (lf 3350935)) (node (node (lf 1253401) (lf 9297978762848117375020) (lf 1253401) (lf 1253401)) (node (lf 33538661785629) (lf 990879888884596756) (lf 33538661785629) (lf 33538661785629)) (lf 57731273252903) (lf 3441023)) (node (node (lf 88253503491431971867082756) (lf 927840485727911988) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127008023060679) (lf 846777895753318456) (lf 127008023060679) (lf 127008023060679)) (lf 811091) (lf 1135006071204577332))) (node (node (node (lf 188423) (lf 837768490630152220) (lf 188423) (lf 188423)) (node (lf 91882494582086001678942224) (lf 8855401037858544992332) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 132505178579089) (lf 3326229)) (node (node (lf 3288473615) (lf 1116992771199516702) (lf 3288473615) (lf 3288473615)) (node (lf 855785096552431766) (lf 828750301762093068) (lf 855785096552431766) (lf 855785096552431766)) (lf 104576584816600607743361050) (lf 3244369)) (node (node (lf 1269787) (lf 981879283209945132) (lf 1269787) (lf 1269787)) (node (lf 8523341883) (lf 7305658333195195957270) (lf 8523341883) (lf 8523341883)) (lf 136904835915945) (lf 138547391594524)) (node (node (lf 88859811120682653817520134) (lf 7600977392753112088630) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973352521) (lf 990896382364319806) (lf 5973352521) (lf 5973352521)) (lf 8121032761) (lf 1116994971095728186))) (node (node (node (lf 1646727) (lf 1144016568389681180) (lf 1646727) (lf 1646727)) (node (lf 12282405043) (lf 1080977167783559246) (lf 12282405043) (lf 12282405043)) (lf 14430134419) (lf 3326245)) (node (node (lf 1204243) (lf 117654187327518) (lf 1204243) (lf 1204243)) (node (lf 1116994424494424216) (lf 7674692288364302270476) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 68725987057693) (lf 3514795)) (node (node (lf 51129237069845) (lf 8855247898978539700270) (lf 51129237069845) (lf 51129237069845)) (node (lf 105015911309487) (lf 1044923084815794202) (lf 105015911309487) (lf 105015911309487)) (lf 1974477) (lf 783720902088310828)) (node (node (lf 11342766245) (lf 1144014369366736950) (lf 11342766245) (lf 11342766245)) (node (lf 5302214667) (lf 8117360116132747804708) (lf 5302214667) (lf 5302214667)) (lf 14020088513050675216444) (lf 125353386082400))) (node (node (node (lf 9597722763) (lf 125351037239324) (lf 9597722763) (lf 9597722763)) (node (lf 103916265447603) (lf 9298239996915272777818) (lf 103916265447603) (lf 103916265447603)) (lf 1761367) (lf 3522863)) (node (node (lf 10182836929063844724740) (lf 1135039055815114782) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1548349) (lf 1044923084010487822) (lf 1548349) (lf 1548349)) (lf 6510321753) (lf 3408241)) (node (node (lf 1288063580369010702) (lf 1080959575597514798) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 1597507) (lf 1044925284241702948) (lf 1597507) (lf 1597507)) (lf 7449731119) (lf 95666572099630)) (node (node (lf 33538393350157) (lf 9150512904345811009594) (lf 33538393350157) (lf 33538393350157)) (lf 14027432077) (lf 8389599329) (lf 1135033558995271782))))) (node (node (node (node (node (lf 286731) (lf 1144046255808168048) (lf 286731) (lf 286731)) (node (lf 97318390243469) (lf 9298122885732774887482) (lf 97318390243469) (lf 97318390243469)) (lf 990906280989720716) (lf 991345)) (node (node (lf 24740957921293) (lf 139646433230876) (lf 24740957921293) (lf 24740957921293)) (node (lf 99517816152213) (lf 1135033558256894048) (lf 99517816152213) (lf 99517816152213)) (lf 12618104419007622332438) (lf 3359031)) (node (node (lf 47830836387863) (lf 7527055302971760164908) (lf 47830836387863) (lf 47830836387863)) (node (lf 33539064504365) (lf 720660612706942996) (lf 33539064504365) (lf 33539064504365)) (lf 843875) (lf 3449251)) (node (node (lf 1319056) (lf 9298239972726016966702) (lf 1319056) (lf 1319056)) (node (lf 1613893) (lf 990883188224786470) (lf 1613893) (lf 1613893)) (lf 7583965233) (lf 1135002772535476270))) (node (node (node (lf 7158066364012550996100) (lf 837764092583575580) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105015105872015) (lf 9150666026733141884986) (lf 105015105872015) (lf 105015105872015)) (lf 62128917192783) (lf 3244301)) (node (node (lf 81604190059559036492267526) (lf 1135001672419213342) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 93696104730989123407757334) (lf 936845486160740400) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 12691900407449987383320) (lf 3227973)) (node (node (lf 5972893717) (lf 9297996777246626889772) (lf 5972893717) (lf 5972893717)) (node (lf 139100905971885) (lf 747685509140365334) (lf 139100905971885) (lf 139100905971885)) (lf 15571148998) (lf 95666571690012)) (node (node (lf 6641602578041397330052) (lf 1080962874132398132) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8486430125394151096454) (lf 855787294031331388) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1720498) (lf 100064618610742))) (node (node (node (lf 1368199) (lf 918834384642424860) (lf 1368199) (lf 1368199)) (node (lf 1080961229026328744) (lf 1026932871938179148) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 1080978823360086160) (lf 3490077)) (node (node (lf 9731956877) (lf 1116994970222805022) (lf 9731956877) (lf 9731956877)) (node (lf 8120639541) (lf 936836692819181580) (lf 8120639541) (lf 8120639541)) (lf 14698569883) (lf 3211609)) (node (node (lf 50031738740763) (lf 1080958476085887020) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341855) (lf 738678310154043418) (lf 8523341855) (lf 8523341855)) (lf 8855486620552901755048) (lf 100064484048926)) (node (node (lf 8486322021408760414342) (lf 963870382258569270) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14564270279) (lf 936857584882286662) (lf 14564270279) (lf 14564270279)) (lf 16711876792) (lf 112159112298572))) (node (node (node (lf 1253521) (lf 1135019264605519900) (lf 1253521) (lf 1253521)) (node (lf 12282388643) (lf 981902372954128470) (lf 12282388643) (lf 12282388643)) (lf 14832787605) (lf 3375405)) (node (node (lf 10403094675) (lf 1135026961187029022) (lf 10403094675) (lf 10403094675)) (node (lf 94905178115550791936065562) (lf 720660612304289806) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 16980353229) (lf 3424615)) (node (node (lf 51129237020685) (lf 8855274920576303972398) (lf 51129237020685) (lf 51129237020685)) (node (lf 139650796044470) (lf 7010609509406131847194) (lf 139650796044470) (lf 139650796044470)) (lf 2072781) (lf 94566926254124)) (node (node (lf 12416524453) (lf 9150666024534118629430) (lf 12416524453) (lf 12416524453)) (node (lf 51132727140365) (lf 8117396151526836600880) (lf 51132727140365) (lf 51132727140365)) (lf 2089150) (lf 136348368306272)))) (node (node (node (node (lf 1138821) (lf 1144052852877934716) (lf 1138821) (lf 1138821)) (node (lf 103915460010125) (lf 9150566947541339553850) (lf 103915460010125) (lf 103915460010125)) (lf 12322920481182758551566) (lf 3195139)) (node (node (lf 81000834017446539126980612) (lf 1117024657037197340) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915996881045) (lf 1135043453861691488) (lf 103915996881045) (lf 103915996881045)) (lf 14564384967) (lf 3522871)) (node (node (lf 84023517546404981246148614) (lf 9297942734051098345516) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 68723570860061) (lf 792721505279934484) (lf 68723570860061) (lf 68723570860061)) (lf 13134604255219359170596) (lf 3391869)) (node (node (lf 2617548835) (lf 819754094670823476) (lf 2617548835) (lf 2617548835)) (node (lf 11953832472922519257092) (lf 855780696961564720) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 16174948529) (lf 837768495663366196))) (node (node (node (lf 303109) (lf 1080958476085461020) (lf 303109) (lf 303109)) (node (lf 855780697969049742) (lf 9372080998813587701818) (lf 855780697969049742) (lf 855780697969049742)) (lf 62128917192777) (lf 3211535)) (node (node (lf 783705509597364358) (lf 819754091852234782) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 105015777091751) (lf 7231790286609372577804) (lf 105015777091751) (lf 105015777091751)) (lf 16711885001) (lf 3457357)) (node (node (lf 14563877015) (lf 9298077842039919706156) (lf 14563877015) (lf 14563877015)) (node (lf 138551150198956) (lf 855771900197453846) (lf 138551150198956) (lf 138551150198956)) (lf 62129454243941) (lf 119855693643804)) (node (node (lf 8412526040113757855876) (lf 9298239976024551850036) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4899528773) (lf 972880884343177276) (lf 4899528773) (lf 4899528773)) (lf 8121147447) (lf 1135007170581987382))) (node (node (node (lf 598033) (lf 1144014369366392860) (lf 598033) (lf 598033)) (node (lf 1080961228892078224) (lf 1144026463994642508) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 5839151123) (lf 3473695)) (node (node (lf 10805715085) (lf 112156629106718) (lf 10805715085) (lf 10805715085)) (node (lf 136901614280873) (lf 7231862344203410636812) (lf 136901614280873) (lf 136901614280873)) (lf 68725987057755) (lf 3440987)) (node (node (lf 119857170497674) (lf 8855464070661142249516) (lf 119857170497674) (lf 119857170497674)) (node (lf 34638576082975) (lf 846764701211131930) (lf 34638576082975) (lf 34638576082975)) (lf 909387) (lf 119855693643806)) (node (node (lf 3288670247) (lf 8855419040162426601526) (lf 3288670247) (lf 3288670247)) (node (lf 14564335817) (lf 1044949473497514064) (lf 14564335817) (lf 14564335817)) (lf 1040507) (lf 981902375437156438))) (node (node (node (lf 1646745) (lf 117654187327516) (lf 1646745) (lf 1646745)) (node (lf 6863008549520194945170) (lf 9150666042126304673878) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 14564237461) (lf 3506477)) (node (node (lf 12013723795) (lf 131948912312350) (lf 12013723795) (lf 12013723795)) (node (lf 103916399648923) (lf 846764700405825550) (lf 103916399648923) (lf 103916399648923)) (lf 17114521807) (lf 3359083)) (node (node (lf 10478164998020038606868) (lf 918829987938271278) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 516153) (lf 747687708834709540) (lf 516153) (lf 516153)) (lf 7584211023) (lf 1116987274514333740)) (node (node (lf 15637881001) (lf 9372080996614564446262) (lf 15637881001) (lf 15637881001)) (node (lf 12249052438445024641036) (lf 8117450194722365145136) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 8523817073) (lf 139647037456480)))) (node (node (node (node (lf 1138823) (lf 102258473943068) (lf 1138823) (lf 1138823)) (node (lf 1433647) (lf 1035930175722487866) (lf 1433647) (lf 1433647)) (lf 114912858267791) (lf 3383707)) (node (node (lf 112711552868493) (lf 1144052852273938460) (lf 112711552868493) (lf 112711552868493)) (node (lf 846776247694688404) (lf 9150666050922397696102) (lf 846776247694688404) (lf 846776247694688404)) (lf 14430134423) (lf 3473723)) (node (node (lf 7896026202252887867526) (lf 9297969755648862617644) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4094009373) (lf 891800697082265620) (lf 4094009373) (lf 4094009373)) (lf 15369543845) (lf 3539325)) (node (node (lf 97867676287139) (lf 9297996781644673400884) (lf 97867676287139) (lf 97867676287139)) (node (lf 8412634141899923931268) (lf 972874287273410608) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 958547) (lf 1080962875541815348))) (node (node (node (lf 1351813) (lf 95663954444316) (lf 1351813) (lf 1351813)) (node (lf 62125695688749) (lf 9150512914241415659596) (lf 62125695688749) (lf 62125695688749)) (lf 132505178595529) (lf 3227925)) (node (node (lf 927837190347636870) (lf 837769590141796382) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 855785096552530086) (lf 7010456379322219577356) (lf 855785096552530086) (lf 855785096552530086)) (lf 12765696388745191374922) (lf 3457359)) (node (node (lf 12416458905) (lf 963864884700430380) (lf 12416458905) (lf 12416458905)) (node (lf 4228341815) (lf 990879889018814486) (lf 4228341815) (lf 4228341815)) (lf 128108608659657) (lf 131950321729564)) (node (node (lf 56628540203047) (lf 8855274924974350483510) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436416069) (lf 891817190561988670) (lf 5436416069) (lf 5436416069)) (lf 7986667575) (lf 102263507648570))) (node (node (node (lf 1187975) (lf 1080966172666970140) (lf 1187975) (lf 1187975)) (node (lf 3959873587) (lf 9372026965513663807564) (lf 3959873587) (lf 3959873587)) (lf 1728659) (lf 3227941)) (node (node (lf 14027071633) (lf 113256140750878) (lf 14027071633) (lf 14027071633)) (node (lf 1116994424628740248) (lf 7231916387398939181068) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 68725718605853) (lf 3318163)) (node (node (lf 981886983751221386) (lf 9298239971626505338924) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 69823216672815) (lf 936836693758705690) (lf 69823216672815) (lf 69823216672815)) (lf 13355992208999971373098) (lf 136348368306206)) (node (node (lf 3825541157) (lf 1080963973644025910) (lf 3825541157) (lf 3825541157)) (node (lf 6107537483) (lf 6789149506826970382372) (lf 6107537483) (lf 6107537483)) (lf 8389566557) (lf 1117012563281772634))) (node (node (node (lf 1006739467) (lf 1080983764853276700) (lf 1006739467) (lf 1006739467)) (node (lf 31339638464533) (lf 1135026961187078234) (lf 31339638464533) (lf 31339638464533)) (lf 118761350267028) (lf 3440943)) (node (node (lf 1220629) (lf 1135032458745249822) (lf 1220629) (lf 1220629)) (node (lf 104466222637210) (lf 936836692953399310) (lf 104466222637210) (lf 104466222637210)) (lf 17047437518) (lf 3539307)) (node (node (lf 34636696870927) (lf 8855419035764380090414) (lf 34636696870927) (lf 34636696870927)) (node (lf 499761) (lf 855774099891798052) (lf 499761) (lf 499761)) (lf 7449927727) (lf 837765197128482862)) (node (node (lf 1417261) (lf 9298077849736501100602) (lf 1417261) (lf 1417261)) (node (lf 114912724033677) (lf 8117504242315940200504) (lf 114912724033677) (lf 114912724033677)) (lf 1040497) (lf 1144039658604183652)))) (node (node (node (node (lf 1597579) (lf 136347495153692) (lf 1597579) (lf 1597579)) (node (lf 91277957943849737030778894) (lf 1144016568389992506) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 1712209) (lf 3260681)) (node (node (lf 918828891447050372) (lf 981879282806915102) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 34638441930775) (lf 9372081028500401651824) (lf 34638441930775) (lf 34638441930775)) (lf 1777753) (lf 3375425)) (node (node (lf 1677910037) (lf 8043618180232095678508) (lf 1677910037) (lf 1677910037)) (node (lf 68723570810909) (lf 1044923084413141012) (lf 68723570810909) (lf 68723570810909)) (lf 108203214782563847118798918) (lf 3506559)) (node (node (lf 88255274378863047984037892) (lf 8855364995867386429492) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127007486173379) (lf 855785095008075832) (lf 127007486173379) (lf 127007486173379)) (lf 811059) (lf 1144013270325116980))) (node (node (node (lf 319495) (lf 98962489376796) (lf 319495) (lf 319495)) (node (lf 97318524526737) (lf 9298122895628379537484) (lf 97318524526737) (lf 97318524526737)) (lf 1080978823360118984) (lf 3162391)) (node (node (lf 5435957263) (lf 1135007169977434142) (lf 5435957263) (lf 5435957263)) (node (lf 855784546461073558) (lf 846764700271607820) (lf 855784546461073558) (lf 855784546461073558)) (lf 12765696388194831515674) (lf 3408215)) (node (node (lf 17044376608787) (lf 8855419034664868462636) (lf 17044376608787) (lf 17044376608787)) (node (lf 4228309039) (lf 8117315072439892623382) (lf 4228309039) (lf 4228309039)) (lf 136905372803301) (lf 138547525812252)) (node (node (lf 127004935774371) (lf 918834385984782390) (lf 127004935774371) (lf 127004935774371)) (node (lf 7047094345) (lf 1044939577892864062) (lf 7047094345) (lf 7047094345)) (lf 8120901689) (lf 1135009369605242938))) (node (node (node (lf 1187973) (lf 927853678659469340) (lf 1187973) (lf 1187973)) (node (lf 12550840499) (lf 1117005965339394126) (lf 12550840499) (lf 12550840499)) (lf 14698569923) (lf 3162407)) (node (node (lf 1543675923) (lf 1135024762163740702) (lf 1543675923) (lf 1543675923)) (node (lf 1531963) (lf 720657313769357326) (lf 1531963) (lf 1531963)) (lf 68725718491165) (lf 3375461)) (node (node (lf 33537051025421) (lf 819750796135940142) (lf 33537051025421) (lf 33537051025421)) (node (lf 140200551866551) (lf 7674638252865355120666) (lf 140200551866551) (lf 140200551866551)) (lf 1974445) (lf 783720902222528556)) (node (node (lf 11879653543) (lf 8855464076158700388406) (lf 11879653543) (lf 11879653543)) (node (lf 99739700883462732043010058) (lf 7305739405685070168100) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16980353213) (lf 126452763508832))) (node (node (node (lf 10403029131) (lf 126450683084828) (lf 10403029131) (lf 10403029131)) (node (lf 101716973740197) (lf 9372026973210245202010) (lf 101716973740197) (lf 101716973740197)) (lf 48934106488855) (lf 3309873)) (node (node (lf 10182836931263069331460) (lf 1144046255204073502) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 4094124085) (lf 7674638246268285353998) (lf 4094124085) (lf 4094124085)) (lf 6510321745) (lf 3482023)) (node (node (lf 1288063580368977934) (lf 1116988373153349678) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 4765294659) (lf 792724804620124198) (lf 4765294659) (lf 4765294659)) (lf 1974385) (lf 1026916381478387758)) (node (node (lf 33538124849165) (lf 9298086856935755857978) (lf 33538124849165) (lf 33538124849165)) (lf 14832738501) (lf 1024121) (lf 1117024657037197317))))))
set_option maxRecDepth 524288 in
private def p22072 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x186630d80548c1f186402a400d8c1e00322f2c69b0d4a1c842e742e18ba60b82174c5d305d10b8e2e982e28bbb17342ee45cf8b9e179225dc5d1097512fe2e884be896f174425b44b98ba212e225ec5d10979326e0228c9a98ef010c63b4c4980923122631c04518c52e260ee8b88987b00d461e4bc183c62f0261fc035187d30a60678c288387011c0e141c5808e07120e3c047038d0ea602483a8874f01241d343a580920e921d5c0490755072602381c8835300dc0d4409f8066027a04dc0330135040e01a81028167010c05940b7808602da08ac0450229045e02281168237011408d4119808a046205ac043016902be02180ae8163010c058409d80660272050c0330141044e0228112834f00dc0d341af806e06ba0d5c037035506b601b81ac872f00e41cb46f18de2155a605c147184a302a672c9e919c718144eb460d8c1a0032670c4c302a1243e67082390476243a670c987046a255a5efc3a90706169a22ecab116060564591445b88b611740134bd7975a14045d746e3973a0de45c6451d85861b8c0cd8bdf0a3a2f5a66fc043008e08aa66ec1c11965336e29f85c299b3066c1004cd787aa10842074cd58962171a669c4a90b8d334609c818a999f04bc09685c6859b170c2e2813b05a50afe22985a68223332415f82b7191a04441668072999b151416685c499972b0458a8167177933260228047057d331e5738aab02b22b7a598caf3166205cc5a94cc596b62cdc0b98afa9987005c00c814e998312bc2e1469195d60de457645218a0e15dc2da81b70a41185e30b8690997f12342e3450f8a0a143a342c6850cdb1bfc3364cbd806a00dc60c4cbb96962c3c0ac8aba997318143ca4c4d83ea3132606c1f5181932de5a48ab902b22c3265acb2b15da05cc5a64cb38a7214a2340c35f0bcd143e36f86810a1e09ec29682c10b891ade37f86b699632afc0ac8b4e995f181439846e383361b8a370c19b0dc132b613785a69953321465446e38a0a16b418882530586143c13d86e30dfe1a12655c1f306023132370c5ad0a0a08d40f883110a1e080437087070cd532a612982c30545329e2d28476983f19e434b45a3983e168a652c035006e328e12e82cb0529327664e8054844b089417d4ca180be018c12246e78dce1c1c35a461d8e0a187402a4c9f8732107231fc7090c7d1c0638887010b4518d63858634993b189430d4c9b825e044a345c7070d15245e1898317122d1c0e38387030b4518b6384862c8c4b1c2c3124c99901e17e43f54c978bf21fa264ac5ed192718143f647dd8bda18143f747db8fb61f740394c91981e1a2230fc4a700aa187c36446578e0a195a0a9c13b00e505460a9801b02a1323e1728c8b097d323615f82b701da04b408a41d583aa0672645c69b0d4a1b52360cc8b08221404242817f0d821c1c3264c8b8d6e1bfc327817e98eb16dc63a4c898e0e1b0235cc6dd0d71321e352869a990b1a34374c6ff0dd1313e2ab8c4f0d2d320e11a821c9903174c12b834b05c11c36222870c989b174c19b8c4c9847174c19d814718f20b8c2aa8c2298ff174c0a384ba98fb03642248c7b80e2093a63cc33b18151ac638c86b098ab141c62a4c77819602c263ac10b055131ce1cd851e9837136c0448c1a98e30f340394c6f88a613842644c6d889a12da635c61f00a91bc637887110d6531a622684828c2f185c33346f38de6155a387c10b014a05fa308c6110e1d1b2e38c86ca98cf01ac037818298cb0e8c0c34c6381da046a125c45508ae009a123c24b00d2091a630c55f0665148e283852298bf0d842f34c5d86c6179a369c6d30aad1bbe30b86ef0aad1b4e37a84b70c27184c36946cd8e221b3262dc023029d1abe62c871c8cfb1bfc35746738ce61c6437d46158c2a19f262cc7070dcd315e0f8823704350b5e16b855698ab0e6c2914c5381a20932628c5570da2313e37f86f2989b095c17046ad896e0fb436587190d59312e36587190e1919e637f86788c3f1be430f4c4987020e9a06ac0d50315311e02381df0442070a075c0eb01d2169a622c25f05e509a601a825d04d2040a621c4890b4d30ee01a813300e52f0629283c918752e260c881a8876b2edc1da8bbe96fb2df41d883af17852df65e383b717812dbe2b1855d0a8d07660ec8b89039a2df20ecc1d303b22dba61dc0471875310602381e100e530fe0738102987b039c09981029877071c01283a8987312542d34c37878a10542234c3580920f240394bcf8b0a161c5e74c338412093a618c0f508a6053a617c29705a530b604c856b013530ae0678180813300cc04c4137826e0622614c0d101a62e52349c6930e22192a613c5cd184a12ec17186cb0b32185c38685dc984b173434886990c2e184c38686d30972165c2ee4c21869e02940be42e78ba60f5c0a28c210c2e1a4436582e71847168425e4c218c8a05c260fc7030e0e1a5260ec5cf06a6305438d85e4888b1c64348443f887e01ac2224c1b88420f541f64c1984be0a5a60bc6410e0a18c260ac5cf06a6050418581f305c91a8e30a86a29827051c1744c11821605ea38dc71b181f1c443494c0d84aa0b8216bc7110de10b5616b806d05a9302e2e8814705c930260448abe980f1324602c5a505f1300e18b8c01811205c20c3c1c10a5506160c28067030d2ffe1ea839b08192ff6033806d049d) (q (ReplayFast.packedGroup 6 0x2a1662f897d036206dc2958a849a4f18145344d2594ba341c4be4d2385de169a681c10909960d0468181430c0a2202681cd0518be340a682c4b9097611341ed86051a09340e36a86530c0a25f4683817b14ba042c6814d2188a2169a63fc3d718fd347e678817a8aaf02941ea821f0c2a155a68ec25719f1346e25d855507ae0ba44fa4d19930a298c4478355028633ca18fc5ab063d345e0a188909a2b04a40894d1384be0be2688c1b7043532162da81b70a42321415145fd84be0bd22f5c34b145517a62f585fd0bd22a32687c1470286215a2f5ca9d0bd62a22686c0650959342e25d84b907ae113451e4d0987b60f5c51a4d0786aa33ca682ca5d1a0713bc5344c8183e60c346404d01814a15f410e4cff814a15f466b4cfd821616dc634440f87b602942be840e99f7095c1714cf9984a0b8a67bc12f023133d622684ef14e133ce1ed80a5097605f4678c6530da933ae0f081c899cb01a4036818299c7114423a4c1380ce1122606c14105c5273e12f829293930bb40a849c1860222ee0f982e48dbb097c2d346478c8e05c2084c8bb0212275c4e08c0c87470e8c36e49c199c627a42b389c109de13b44e489cf0d561b543248c12980313340a18c009827159c4e0884b099a050c6018c1298e714d4293439d88a611ca084c39d021127160c981a692370e64295471987020e921cec39d13ae179c4e28ce5066a159c4e084e3057e15a42f0825112360bf417589b703e60b8434b867d1836212a29dc53b0b860f1c1e985268d6314ac29381e30a990e7635889d709e631cc1ce85270a761c62639c4f313ae31cc38c4ce983c6070a673c195038531ce35889d7095218144f485c30b8e14d436e83a1092a30e44f1c567072e11dc099896181d60a0408146dd8952171c22886d38b4e12740778c72863f0c7c2ee4055871e19fc02a44ad895a01c4037806b19d11ac608489d70e32278c67589c913ae1ac4038806f00d622ec36e84ed0bce273c19a844d0c0a27a467684af0ace33044e083d107ae0b4c0c486d318be26dc0a38ce705fa0c9c37f81f312351b4e28389610aee1b4c0f88c1299df020405746dd93c627244eb86b10a0e27142ba860513d2159c4e084210dba1ad462c86f50a5a3302676c4af0b8d33ae4eb87190d6201c4037806b0f5612b4674c5c3186a0f342288477093a03940894ce797ae15a4180891a991b0c8c1b24c73825a044a636c1ef0a8d30c60f582d2932304cc08146e58c5e12ea358c6e513ae1ac438c813b00da18144f48c6d0b851ac64eb87190d62275c37289e3186227242d9860513d2264463986e49323275c4e4860513d230342b389c1093e275c45d84ed139e179c22686ab099a0cd436786d50d96322432986a30db212041cc8503083e26444b08c5f136e051c0be80a30839264619a82c1042e0d9464689910ad2246c1888c9f846a0dea646c32304be17845fcc4610b4d1ac64eb89e3138a32344e483ab09e60e6c35889e7096617f425089e90ace27144eb843f138210845fc46b193c627144e4839b0b6615d44eb86e50a0e338c4f485671382108436e86b50d62322462c86f50a5a170c24f848109c60afc2b085a10ad2178413e89df12360bf44c8819b0a1d323e04080b6991b275c38c89d70dca18144f484a918e7170c0f78c6d8ac2151a625c0eb020518be62585dc801b00343174c57810231da375c08101611aae26683d70d551b964eb8c0d13c6275c3758c31139216cc37284ed0e3227244e7844d1176275c62f89b70bce051c19a860513d2171c24f8567138213341eb86ab0d9e1b543658c890ca61b640be85030146107c64f8480986313bc60646eb93c627144eb8c310e3227242ba89d70a0e18144f485c50a5a1bd437585670d722704619c4210db930c63048cd313cd30b624784b2982715a448d4c0d8bf227aa5ffc44d09a60f5c25b4aa383da151a372c9d70dca1c6630489e68dcb334c372471182861c3e1eb84ba8e1707d41744709819602d2383c38107511b9667281090dca279c30489d68dcb171429689c913c625842bb8507117615842b385690a8e270448d806903e21b4c1d589c5016a0e6c05286f507aa2a8c16b86e48da713b44e789d70ba211341eb84cd0da5042638389ea820f041c084860d0c1d1c1e2fc89d68a1f16b428742e789aa0b9a382c3410e1d1bfe2e98c8e8d5b174435646f99992323237bc03318591bd62d98c728de7174c60946dd8aea2ffa36bc5d318191aae2e88c6c83ab00bc0ea46a98ae2315a353c07f18611a960688c3285cb174c172450d8a0a143207cc02d01f1147e283851e833f00bc0cf41a1805e06820cec02f03390e460188390871f00c41c7408f8056023a045c02b01150236015808c812300ac048410f807a043a086c03d021903f601680fc814f00ec05340a9807602a20ddc03f037506f601f81bc837300fc0dc40ff805a03fa0d1c02f034503ee01680fa8cd31c4433446878e321a1a332c6f90cc9196637c86588c531be4314469d8e0a1a9a331c7050cc5190638286408c6f1c1431b468f8d4a1a3a338c6a50ce1194e35286528c931a9432446518dba1942323c6dd0c8d1a6e37f86f28d071c1c341467f8d3a1aa232fc6d70cfd196e36b865a801b1c2c006460d8e121832310c7090cbd155e37b85568c371bd42ab43df8d560f7a02ac62100a9) (ReplayFast.packedGroup 6 0x343c09d806700da0eb468d84490a9a0e545da83af082a2eda687c4ab02762e7c03383ad1a522ee46878bb5077634945df4d0f875a12ac6948bb91a6612ac6948bb9075a1c641da813b173e01b41ca84b11a1e1532699c067088134a61d683b1076e2edc38c8bb49a4b343c2234d1b973e343e2c88d0e815301dc0544d19896617041bc8b9e89e30edc5dc83b917760ebc5db848f082a346421f84e10bce13c268cc3af176e0eb41db8bb9082a0ee45dd848f1a32019c2f3844109c213c268cc3ad07760ee41d78bbf17762edc24783ab0a7212ca68bcb9f1a1f0de45c74d0980fa031c058427b84a60b0c13d4d0589a6135c4314c71807231c264fc9210632287263cc133052d305e1588118843b07d410e470787861c1a5a9c18f03392a1617f83110626209a53fc319060a0c5448949f5855e08846754387869e07d4610869305c905b60b684e3070d268e2fc8892870f0e1c4d185ed19e90a9e13282a693470e1c6a1490d819e0282095c12b02311c4603f814e8b3702040a7454f818e02820b6c16d0b360e1e1c384e30a9d1a860b98af08c9b0c8c689454f82da0e1c340818502120d0443b84e7148619342b4893f0112317c49f8977048e08d40f88b8d0406153c33486a08c9b0c5c2b4893e8c230d140528af0895b0d0425643ef85f609b408d4387830a1c4427584ed09961a04084834107de2a2c52e8a690216138452483d5070e2cbc08d826d057d0e1e440831b14ba0d041b0897d070e02942be864f0c9a192c35b868b0c22104c2ee83990b322a1463a43ef8e2213ac276860514ca29c41f7864f0d6e138462f8a5519fe261a15cc26505711c460b68a7d0db3181453945e58bf2182454e459b94e615e62fc8a7e8a9f0bf41918325134624fc1618c9e894315e423fc5b10b9d0fbe34081090e0a317c4c3438794ba1c144be436b84ca0d7c17a416f8c5218e20b6c16d0e22132c68784e702de12841f78387097611fc2cd85a10a9e179468d416f82da343c3888185096a054426586d50c92194c643836b09ea13dc23e8451081211fc69e816f06ce2d3c2d382ab06ea2d3223fc347067628aa0b7c2fd1a1e34f40be817b1a0a0d9c1b4816f02e20a6c10b80df023e02ec03b810f182e02a21b5c16d1a121c440b68d0f096a05440c286d5190e0dac17e86cb0db2194c32484e7099605ec682817108fe270463c82e319f607d412a810918ba2434193895c88ff28644fa8d1709de280c5a98b590a0211fc5ab841516a92d4e265849f08d6140c1f28b529a2f286421f89fb16ad0dae5a7856906d633cc1818317124534261a083450676042462e89669a0b0bf442b8cf305c60c9c12a884099e7215c4e0882e933f019c12642a786ba0bea0b6c2a7096a13d40b6893384ca3482446c6cb0c8905b615384b509ee13d438884cb0ac2139c2b483a302da34a42f9838682db05b439bc5f30bf22a22256c10b0b6e3512153c6810e220a9c25081430e6e22040c284cb09ce21941f786ab089621c4277886d087e317c2108839014a18242d38af7111e02dc66984ad0952158400f89e28943132c2738d08854f24cc0a1810911021b3c644868b0da21ba41a0899f09de21c4226810b0b6e121c2418399093e12844478c5f0b8e170c41c82c10a5a0a9c29081b10a5622324cfc8810da21adc388886d18be20e467f84e710c924ce36a86530c9204241a0871102f6042c49984ef10e2132c2738a3d180615a449c49338e2212d427981090996317c69289330c123462499c1090996317c6928185068233cc43684e71a4212a421f8a3504be300c4cf893306260c945eb4cf38212132c62f8d2519e6139c690843f12e210845ab82f11771340e0a18d3a99f3051c67c40ed81da0452388cd050e2233d66818a9e8e2334143888d17099612e467a8d329a0b34146a3c5ed1a15341638884cb0c0a22040a18d048e23340c3884d458586094c1524d41868a07c46804d3d896a0614687815116a126c61a08147136134761658d349a0717b42fc8a8a8e23350c3888d1d1a82340a68fc10b0549340e36a8c870996347c0848c5d1a7a28a44c381f51a0631e269ec6d5190e351268fcc870ca60d0469e825713620ba453885550216347a69ec3411822280a68ec6d5190e194c2778d411a3a042462e8d3d1a8b181450c897d060a07d463c4cf9860a0cec67c49fb93f610844fa4d1d86821b546438d1d1452095c1718d0386062242388c6cf19121a2c36886e90e221a040848d0306822a2c538844d021616dc24384830732127c2508a9b18be261c2e385c3058214b41538521036214ac54c47118e22050c44886811a051c4662f84ef0d021c426a1cd0b153d35060a38d07145134fe1b285e69a7b29945148c21130d34ee1a28cf29a3b0d0426589b11a0f181450c49b1860a3472388c4cb0212340c5328d07130d1b4e13285a68be317c444043ef897212dc0a183d710c90e1e52b8711112505b625a84f508a21b5432486d10cfa2a344ac8a5711260f5c0a18c0101120c741f7816d13620e1c07b825f188611da1d1c451074612a466985c30da60f246364d398aaa0ba269bc30f111d34d612e82929a67132c68484bb09ce0f6c5324d318596171a697c25d05960a42696c19b04f534ae23385a69a53223c3888a529a3f347c25d4d039a06342e3028a8c9a13342c25d84ef1a11))) (q (ReplayFast.packedGroup 6 0x3de1d68bbf076a0efc1dd8bb9176a045c20a8718811702440258b7707722eec0458bbf07762ed423580f703ba2efc1dd8bb5076a045c294870681ef0ed45df83bb176a0e041df8bb9009200dc24c83ad00e603dc28b8396822f0ee42478bba81ef03345788b1507722eec1d684351a4a1c6406f8493165d022e0258b7703d20ee45dd808b176e0ebc5da84630a2a169c0c981a30355022e0258b77093202441dc8bbb075a045c138808b176a03dc0b781bd0b4d05be02485a509162f7c29a84b281ef012c5bb81e9093200dc61a83b71772033457880f701222c5404283b917760eb41d581a90a3614940fb8b83037a169c2308bbd19960fa40b78624837b012c5bb81a3850609fc5d38373173d022e02481e9162a00dc04283b917760144027846b08c614541c08ccb0b4e03fc0c986390352009c31481f700ea022a08bc04b16ee07a41dc8bbb022e2ed423185150b4e06360c981aa822f012c5bb81e9093200dc61a8091162a02141db8bb9019a2bc407b81a703ee13c403b83b917761264028804f0116189c31b82d881ef01dc048804b16ee02141dc8bbb009e014c1d68025031a06440c98b830b4e0864230848b177a332c1d483e90a36023429981ba8123012c5bb83b917761264026c46501d6169c143810280970ee45dd80f7162a198411e8bb5022e07ec0d180f7162a06f40f18b83031e0ee45dd804f00a611b45de83e90122189c311865703aa067c1388389093201340258103187e0374306807916a108f607b8b15077211bc5dd41bd806a0ee45dd8499186a2edc1d7846f176903de04283b9177603dc0de8ccb047a11ac5da423d837a021407b84f0837b045c0d181fb093206f40b7823d176e0ebc5da8c71008a010c5978af101be01dc1e0416f80a2013c003800b02dd08f60d18117093201240fd81bd18e22ed41d6807300220ee45dd8051047a18e416cc0fb01be2cbc2498114847b013c02986290cb202441c6819e837b014402981e303de2e0c5cf818f04ee03fc31d819c822f068c0fd808507722eec028804f00a60eb45df83b507762ed41c0846f08d62c5466581170c4e022c0488005000e0f8407d83970c72142432c819e822f02141dc8bbb07762ed4235846f19962c5401c849900a2014c1d686370cc603ec07f80dd000a002c06f827708862cbc5cf85310926310408b8b83053606f20d1c1fb03462efc1da83bf07762ee45da80cd15e201dc1c083b917760eb423783c108862c5406f8509165e0e5c24984350e31068e0fd82d9176a0edc5dc80cd15e208f458a862b0a922ed41db8bb9075e2edc03483b91776014c1d6819f0346063c13b8b83173e14942e0858b0a9518ae16c8bb5076e2ee40668af1075e2edc0fd83b917760eb4284838d0756146c2928b83031e18922a4c077010a013c32b8627011613c62788cca847b0b645da83b717720334578807703f6013c11e86570c4e343c045423d80d20b645da83b717720334578823d00160ebc5db81fb07722eec02983ad033e14241c683ab0a3614943128b82875701a42a38549087212a41d5423d80ee0ebc5db81fb07722eec0278053075a343c04586270c56188c32b865f0c5a34a40cf818d031e2e0c29281c5042e02a411e84090afe0eac254854a9a530ebc5db804f009a012c02983ad0a120e24306818d031e2e0c29281c50a8e085c2bf823c9a1f0ee45dd8661893211b42328bbd02d605845d38b51187e196e14285a685b307ec16c800500ee2bc40668bb90cab02141dc8bbb00a2013c237846b162a332c5de80fb07ce18e4314809085b301a40fd808507722eec24c8051009e11bc231846b07822c5466580df01162cbc313863701fe09c413b8b9f0b820b64156c2ad0b4d110e04283b91776013c029846f08d60f04665800b0116067c32d862a878302141dc8bbb00a2013c237846b162a332c0b7c08b02de03ea1dcc3bd07662ee45db83c1019a2bc41dc841508850ee61de8bb907720fd45da43c187722ed41d98bb7077a2ee41e08bbf075a0fd41c08d29072d110e1e08bbf07722ed41d98bb707020eb41cb851516ee14241de8bb900a60e9c221851b0a4a034c06c8b8315822e3c0c7821903f606ec32a819e8c4b013c029821900ee06ec04785338c4a198224cc3ad1a1e2eec1dc8bb507662edc1c083bd1772019c1e08bbf1a7a14cc1f9849900b201b420a84470b22345c61d84749a7b343c5dd83b9176a0ecc5db83bd17720eb420a8c488933343c5dd83b9176a0ecc5db8381077a2ee41e08bbf00ce0eb424c853308a21c1a24ccd0f17760ee45da84691a1e2eec1dc8bb5077a2ee41f98499165e0ecc5db83c1177e019c1d68b1501be349457884171a7912662d28d0f17760ee45da83b3176e0f045df812d093203c43838525056e046a299c4490a660e5a6a1cccb07ee01fc04d4d3d87020e94228847507e6110c1cb4d29882a110e1d38533088506860288053034218ec07f4d1b837a195631086549a1f343c2558d1b17720edc5da83b1176e1c1c1df8bbf0a4a2e0c0978b2f026a2c5406f813b173e01b40288053075a12c42a685090a2a2ddc13b818f01fa068431dc65b0c75343e2558d1b17720edc5da83b1176e1c1c1df8bbf1a1e0eb41cf85330aba0e5a68dcd0f1a3610541da4d25962a014402783e107ee2b04665807701f605bc0464d1b8962) (q (ReplayFast.packedGroup 6 0xd742844989803e316a4accb0f02ba2d2a488c989122225625d1c31117b1262611d823513110db65d1836d172d31ee0358c7a922308e44884c778b4a0bbc2644229845231dc1184993858e264a6c1c2db0529148e37485228c8f191c34c4d8180fe027a6bfc2a3043635f633c868c9af7039408a4bb5976a0a426bcc027009218aa1c1c025070618aa6bbc1a5032d358e69281bc99b30c4411a81f119b101d60c380750b9f0f241d2457b8af602946b185ce9a8f099417c4d25803a00840a746e587ae134c372491b846e07c427882028aaf19c438b43b98d6e19e42b880a51a02087c2c381b112361042184c25506123032183c255060e0ee2246c57d0aad041e01e8106875f0ebc692446388c612325efc04917bd1ab61eb86ac84cf039413343ad8b6a0eb228bc4c10a2d038609280e0871304c41c4419d83ae0672682c4cf1a0934663018d46840f03441034ca983ce34625a9c1cd16a5022e165808a8b2b15d42ca40a9817602a260bc12d182d1a960f586a480fb01f465443b583ba0ed2624c3c318912e2601b8b889aeb0d7c2844d6784c6359a6b9c44d0dfd054e0f58152840f0794103824e9ae30abc6234d6f877a03143074d6d81a60282234c4690b4d067e0e9850b031e067a375c0cd08321baa001c0310d3a1874001838e9ac303446b04d6b819633ba6b4c0d9049d359e13080269acb1064066844082df01ac0b745ef8bde2a2a6b1c17d0ca21c7a6b0c07f0131357e04a80829abb15ac04c840697b3066c5ec41a38a520ea207ac0f50345023603b80bb0119355e1e38072993b106406680b080f3056403c80c3193a355a36bc3e517d504e609c86d6878b0f1420a83a49ab704ec16d4d5987a612ca6abc0c307ca02326aac4530991354e2f384f49aa30b6408a4d4f878e0e9204dc07d018e026a6a6c2ab0b4d352e008801900e53526007801700e5350e13f85a69a7b0fa40464d2980ce01ac1d84c9b85b2326a692c04106fe015268cc27f0355343e1458c3c99d31244674463783ba18da07dc02d01f533a609780ec9953031c04c46d78066033c03940f985fe0ce436b40e181c209dc07c4c9b825e124408a40f1892e03c408a4c7988360e92638c451095211da61bc9dd066e287a07dcc6b0c7203ea5ffc0c700fa02ba5dbc13103152ed616a8c7905b5186630c863501fd268e00b80570135267e034806705b9263e09480e5020525b6162898e9077006c04d48398aaa12f2393c44d09711c9630588888e33182c40e47078c16268a37ac5b5067e14840db8ca88ddb1c94393807287970f2c1cb45e58c1617921fbc3cb01a60fdc224411781a6045a347c5f71101199e66885c68cc307bc169465f8daa321c171465987b612ea32ac5f7152118f606c84468c6f06440d3462b8a5633a42934625885a109c4b64623826a30fa310c1e7035d166623b840108e9165e5ff84d30c5d165628386f48a9709b42d345318a6220e441b86050ab620ea2a4c5a5098e0bea299c12d023114c630588368a2f131c603451583ca0912100c23b0401142613282f289e31bbc333449983d206ba249c9910b8d123622a85c3079b0f341cb448b88f60a2c2e3444389da10fa20bc5990b2a165c3458c89054a120c1e0c2c1093e171a1dfc25d0b4d0ee60f982e0876b06440e143b188a212ca1d6c521036e1bb434782a887570b640978115193612341c6c2b50b4d0e2606b818a833b09dc0ce42d981e203bc2d342b780fa031c37b42678252044c13485a6847b037c07e41df8a56151a0eac26104ce0b4a0dec26b05f102ce1d7837f01f602cc1c740018002023207bc3cd0aba03da0ddc3d1079e01c403785c305b5068606c844882df019c259411787f6112206ec06d133d002e086800b037102ce33f863c812301c403484468117097415b4075838214a2029c1d7005e00f40908c6a80a307bc1e985c10a99013e23185a68097013c028849907722eec0258b8f00a6036406580d117722bc456083b1076e01dc5db8bb508de11ac58a8ccb177a045c1f3808d0c4e18dc07d80dd01be0454597405380962e3c0298bb507760ebc1db8bbf176e2ee42c88c3680a7012c5c784990072014c5dc83b1077e2edc5df81ed1869014e01c804b171e0ee45dd8499075a024402981ed0b2201cc0228043165e2bc42378b1501be34942244053876a06f41f0804b171e0eb401c8499009201cc0f28b7703be2e0c0c781eb173e022c5608bbf01220ee45dd8051009e014c2378b1502de09dc0d080ff0a6218cc31c86210c5206ec046821700ea01dc5788417016506f60258b8f075a00e424c804900e607945bb81df1706063c0f58b9f070202441dc8bbb072e11bc2848b1502de06f2048c3b908d62eea025c091176e0ec45dc804b15820ebc5da83f701a6022c1d6858b089106f613b81a082df2c545de8d4302ba2d4207bc511072d02461dc8bbb00962b040458499075a123c68c408b875a2efc1da83bf07762ee45da80d307ee0e041cb85650141012e048804b16ee00dc1198499075a022c010801901ba03dc0f4807302de2bc40668bb9076e2ed428a865503ee06a20b7c019075a00dc24c81e900e60374011808507722eec05180db02de2edc1d78bb508d61454692839682df115c1dc8bbb09320eb408b816e834703cc2d3416f83d2008401183a9096614d42d382630355) (ReplayFast.packedGroup 6 0x26a416a831105862e72382cd6113b21c144d482c305aa2ff40c28e311c2625241998b9f06c225fc11a8b8b1c6b156c123470597fa06146b089d911e20c74709894904be3624441897f046a1c145a582470aba220c18e8e131292292c6c28e2981122ad2382ce13129208d40f88e31028629d42768a5f1a0213ac33d870514d52ff654885f717fa2a226b0ce1312920c74153897f046a38c40c28d611512091c5c7835f0ca935ae1eb8c029ac30c7413282fb06be2ff62ad8e04863b384c4a48883063a0bb40c2831717fa27641ae8e3a97fb38d453a88831c26252418b81851c620a6c5fe8a91098636c42fb8a890aba156c52584df151d2ff671a8a751106384c4a48317030a0c74176814906c235aa272c10b16590c762728a91110638c47098949030a0c5c5d385ed151e0c8c2ad831c89cb38d453a88f11c6213ac535868113b2318c0858185165d0c7671a8a751106384c4a489a9063a2a24718818504762e9c5c783331ac22ff45608c3f0112332c2728a4a9ad725244bf823513b223c45c68d951ad6044c5778b2d014a38a271ace351522384c4a48883062e38e41768361030a38ee4bf8235171a091c6b08abf011215745254e399c6a179c5484e37889a135c25c4e359106178c09e8e051c6a0f5c7194e358bc638147098949180638ce2b38a4a9c6338c4548834711e1300e26a84bb111a300a718ce3112fe31747194c558aea3152719c9d9068223c2718c34511e138be22584be9c3b0d1c70e8a90863f137c18f47058ca21c1270ec34506823872716c5f7151138ae0c28b129c27157c2b48e13151d38a652f810b09de29aa713c5e31c4b17547024e2389ae220a710c2e11c420cdc4ec4e2198ba0ce44bf4e1f869e0d2c70ec97f18ba276270dc037006a0a526c1c063006e00d40308d82913308ec44c4d1b95f205e459a4b53831e346c5a94e19889a051c25f46cd869e1b32378c5050de2335a366c14707b6308432586cd181e12fc2d0870a8ddf174c3774e1794ea13b452f4e1589ae0c3c61345238a46121a709c603151138462768a749c17180c5474a25878e0ea2511c0810299285e50b8e0b1445285e50b86050ab62892707c4a909e5383604081568d5b135404486ac9c17182c50b4e098ab6198e2ae89f68c831adc209400b8c82198c0054637840a18da703c2d9022538166e58a8f0bda2a42701c0d1049d380655e8167162137fe6c082f89bfb006c03381028c930f5c0a284db09761b5432481709b9f372c2ad85f30c12373a387c4d50e1d20d61818301106937ee23d8455072d03ee06f80fa9bf30f5c34d4dcb8c12372a1ddc3171b2d0e461dd83909b3f0c146cf4ca9832632a2151c257054631326fbc2c5054937d61e784409be7018c01b803500c20b6c14c4c0d84ae0d2c60646f187aa1bc26f8c5290a4e06c41cc821f08221ae433d44bd869612f26f2c3031bc937be18182ff10850e061c083969a73303c3668d39097d37b60a088e29bd72ef40b58ac09467109c2168a32933310b44cc4de989c617826f3cc49093937960a28cfa9bc705146c3c4d51b0d37860fa830b011208dc17082038c2e080a6efc14511c120e612b82e8897b095c2e881471b4a12f441c470d8e1a0b826eec30d19021c3638685dc98a3007431545ef8a0e15dc62845e98bd217bc549477d836e1df2151c1b70d2a1a2c1514d6f80420532306c2d90235148e29186c28bf718346b745e98b7217ec2f446ef83ea1bba41cc83905d11bce2e981f307aa1a6a2d1c1e3039115462aa85510b461bca6d2c34b04ae051c6d24dc997120aea36fc4450dbd1bbe2be83d50ddd26765268a6108462a2a4cdc99d133530de19e8c36934f37244d388529bb705046d549a7860a22124cec9a7084626726eccd810991375e14185a69a2307c411a8d109af700dc01a8296825304a46bd4dd59baa0c6418b88849a8308d46a04dd592960c6c4164dd39b7a251c11a897c9b9b37344ca83151439372618d83031439327e6e48c9e9ba30c6c4294dcf8c0e2a326e6c30505fe26aa6e5c5f30bfe2a4a6e4c3050602252a6e3c5ff1515371630388ee9b870bfc181883e870f05041c34dc186be15226dfc8d709de23726dec23b0472242a6ddc141169d36d61918db48d3f059455a46878d0e1a7a179c26506be0c941794db982a22d6a338c6710da936de1b082f29b6b0d84622496d858e25b26d9cabf175a0f945d44d9783e208d46cb45538aa6167c170487b828e050443d43918a160e426d8c95d1779347e0ac8aca92bb0bb45d846658b6e347a321c047009214aa0dcc1b90cca190a455c8a3046a22aa48ac95d046a24526d7c19103890fc6018802b07e120ee033883a995b008c0128cac9b5b05146d5c33903ea0b9222cc4590b4d36a62aa82e49b4f070415d44bd8d2a12f42a8870291d305144744d7784c235da6d2c5d30d9e1b543818c870aa60ba26d1c1470dfd36860a0814710f1367e18183011065367600f8023029936666cc88c9067222b26cdc02302ad366619d834512d1365e04482029b2b01b403382449b272d4458a8159158136460b281671761363e0ad8b4c9b1b097c19082f893db0c8462249b380d2019c16d4993932626cc16189ec93270b144c94d8b86c20bda6c4c36105f5361e1eb84bc9b0b03440504c5b83d60b6a4acc95917312f6629a85288a13)))) (q (q (ReplayFast.packedGroup 6 0x37ba25dcc5f097518ee5a886a1165d0456030805f0312004408a80350066197225dc06100be06240088039006a31c408a803318ba179c19a84bb08a611e426184e30c76197639887a50cba1f4231dc63b0c0a1eba31dc63b0022018408a80350066117408586050fa512ee030805f0312004401c803518e20454019800f02ae150c25d87b50f42042c22e87288a87018402f81890022045401a80330f9e1e8c085845d0e5d12ee01c803518e2150c37f89b1097615a43b384cd0ec912ee0a384bb0daa321c2b487611bca1c8a4d8c1470022003c0ab886709d2018402f818916b51bfe2b3856b0ece1dc4267877113621d822a1c147007200d463881f7060207cc4e086990c261bfc2b38543183e12e422687d28a870044007815700c2017c0c4803500660cbc2a187c5996238aa37fc039006a31c425d84cb08f2112c37f83d70e5613443e344bb897212ec22683d70f8919fe0a3865f8cbe12e232ec10b08b9195e58e8d1f16b518ee302873c8a4b0c8c65e43c384ba386a1c8cdcf1015067e12e8d7a811f03040fd819f0cba195c33f862707220024047438183c60f242928546833b0f0c1c040e1833a18ec070496b868e0cec4b54a5f88ca169a529c60710ad06e63048852821b06e40864a4b8afe093a522c5bf05d102361f3808c9437161450d498589fa2612513c1ef1875286e2de81b493cf140417440fb823e03ea4ecc059030526162dd82e892ff04d41e784b290cf341443384d109aa2932433cd05110a1334433495587f635b24a4c87909b22182486c4db09ba291247dc937011228ea474c1311855223e0218047046121ee1a083371195200609880d4819303245db47ff85da0cb23dcc87b11d2208a386c1f30e19143e222850e8de3078c0e346df80de01c416946c183d635a235cc39708ed165668c85948a1b1b7c286467b87a6077a33bc06b00d2151a32ac9470c97182430581b48c8f2f442808bcc8bf717fc17445e59c0a17e46e586051541167e33486748b2b2a4c3058a9e8af7157c40145438e621cf4267872e8a6f08d411d8782897f12a42e144a398661b9c2ca44858a861514039444f8c0a1ee2214c5390a4d10960f88c828827181447e44118bfe06d21adc35b0af50f762af80a087b3047c58340e581ca3452172c0491aad06d60da8a530ace25fa0dac2e507c206d4513865514f60ba444784db07b2243403e80a100ce23ec0b68d81198a03c426443d985d2223c17289550112136c0da8a2711f606140b68aca85cb15a44bf42d78616022432388ba820f041c25f8a9c836b0ba408385e4836731d46be821e820f23ec2cf88fb0caa29ec083898509d629bc62e89e702160d2c0bd864b181e33ec181888e820f041c34c865111f6195453d84ed14c6167c610410791f60d3c0fa82170ba6195453d82e9020e2a5c27684eb14c615f405282e514a610fc1ea84210de2335c6f88a950d661aec29b8615043e06c429583a5003e02dc55282d6820f23ec1a781f50caa29ec17487ff0aee13b453180a50cee06cc0da894914de113c2d9839b0d861adc2088413084a10a41ee83d9020e1b02227c8fb0caa29ec2768a6303ea0d3c33b81b3036a1ae433d8d01014a0ba42bb85070ba620043ff8a6f0b660e6c22786b305ca294c1ea82d685cb23ec1a781f50caa29ec6378567027a2a6c69b82e4889f1044209842508520f741ec8107090e121422784a30bf51ae647d865514f613b453180a505d215dc3ff86510d722524537839b0822104c212842907ba0f64083817e929319542758a7a8cef23ec32a8a7b09da298c0528577043e19dc62c866f09d629ba45dc30b1175195617489490ad2255432a888f07ae300c0a188fa81f303e430b8cd892ff0ba44a4c605153523c66d48c26910715dc10d46558ace294a2cfc141111d12fe2f68a9a863b2ca41bc8b2a85d338c41748a890de612fa174c65505d225244bf42e985d229d42758a6b18ba276418e8a1b1106167c32888f1028230424a4c2e914ea220c2cf8651063a286c478814109da2522379c6f313b2292c4bf8c5d1c49292e478831d1436220c0a082e90b3e19447128e111293308452f46f391e2220c18e8a1b1c3a05041748a750b3e19447138a9109d63044535466f8b663152151c5b505450ba61748a911c5a308c25fc55b151d0ba66118a8f063a286c2cf86130ace292c1748bfd14d50ba63378c23151e159c52583d70ac22a04282831d143615a44a481f30ab62a242cf86130ade1bcc34b88f1028e12fc2d08e1f05d12ff62268bfc8d37141434d4c2391e20c7450d859f0c26388c60fc147060a30946114bfd9bc6220a337c4ef14bd167e2cf8bfd151d167e3378a890b3e195260ac33b0611167e2cf8699063a286c2b4894903e60c04710459f982a2a443378a891c1619bc544831d1436095c4ec8c5d12fe15c40fa859f0ba6186c71983d707aa385a60ace2d0cdf157c3374bfd91060c7450d8699060a2ff44bf8ddb11e12ff618e8a1b060a17547028c5d13b23034478466f8d32252418e8a1b19562764337897f18ba2a444418c1511e119be34c831d14360c0433d866f03e60ce411a8dab17fa381444183bb1c652ff618e8a1b11e2051c6808e1684370d2462681b7183e086a4d4c3b503860784148470583d206a218ec31d0e0a0be470989490e0a06146b089d904be) (q (ReplayFast.packedGroup 6 0x360c03180290026070c0198239046a0b243b081b70bce2ae458682ed02b22d220c4c0290e8a08d43a140b3807232bc00a805f00c200d401b8c19030200a41908ca1006600440078abb161e1d1c0b386dd029e13145cc403981660c1c3e58015007200d401b8c1906421dc439e808900521e1c11a827b00c2017c0198181157500e605987bf04f600cc01b803905fa0c0410a877080730ea405987bf03121ebc03180290026070c3c385430ff600e44048cb305450ea605980290f0e08e411a88030abe1dc20c4c0b3002a32940c4427b84f600a4650427b816609ec2bd4307816609ec2ae880284f702cc13d419b82f22ca200ac19b01660054151c80304f7182c3f4419b8c06005430287e28317180c2084015802a02cc65c879a802b00540cd818a84371814379419b8bfe18143f3418b802a02cc0c4c809007302cc30487e8802b02cc1c880290ab2005440687870fea179c2d6855f0ee203e466c819b06221efc335835f0d0609ec3d74015807200d4638802900c2004c00a806300ca06240e182d319660ea40c58063059a157c29680630052004c0e185590afe086c37085ab0dea1ea210dc0630052004c0e187610dea0b220c5c0630052004c0e18cb30ab200dc3bf87750f0214742af875c831315641c8802903121e2c3bf85e7062a1a0419a855f0eee1d7412a83070336143a0c4c5590166018402f8011001e3254340855f14fe0cac0c4814d07621ca439a80f90e45038e65985390bce0abc2e240b38052017c03180b30ab60932059c0b30052017c019803700720194071855b0a6e086c5d182a3031614943dd8567060211243e48ad30dae2fa2151c0370166038c014855b0a6e086c5d186b10c161dec2b385e70f8e0cd43ca8d7b0a4a09443db8de10e61086e2ad856100c2017c03180650fb6182c3f9418b8f2a182c3cb40e3816600cc01b821501c6156c3b540e3816600cc01b82150c161d9a059c0b300c2017c071818b00520c9c650832300661ddc3b18729046a2aec04485670f6502ce059821b01c615840318065194a156c2a6421b81c600a41918d3f0d6102ce071802905fa1ac41e1855b016632942e282c104361eac3c187f9066e0a8a10dc0e30d6200a41938ca10ab60f0c030805f0316158437f821b0efe1e042978b9a8437038c35883c30436182c3ef421b81c60c9c37c855b05fa02cc65285710dfe086c30587a48dff00a439540b38d62038c01483271942156c0098063078607141918011001e02cc0aa86fe8e5714dc11c875c8dff003c014805f015e01840c587410dfe051c0a0872e8dff00a45a48ae71696192c10c877a878700a400980630bce14a40e182af0785038e2ef80e28a8707d444144bb8c0e045632582e881c7038c358802900c2017c008800f0026018c350818b015e1cec2f3868105da0bac1698113097618ac2d385c70e8230e437f84ed0ace11842a18115198a1344266872a8e771a84358856100c6019439d835f059a156c2a34747806a00cc65d47418ea2182c3a9473b8bce1ac2396c5ad1a591bfe0148013002a01943158c4307491be601481f503e61d72358c3910fda1ac4304880a8d630e443f680290f1600d401c80b30ace31c43ec87cd0faa1aac368866d0d621e7c2b485250ee61f0c3a088351b2d1ac61c880b30fb2159c3e687ed007200d463887d50d561b4433685610fee00a43c58cd90ad21dca348cd4d0b4e0f6613e82cc87230f642fb839087b3156c1ec43e787ce2fb22d5c55919661fc225dc539059900a601484bb0bf217dc2ad87e2897700a41ecc5ed192d0ec601a80330f890e462fc87e281f700f407d431d8a72170a164c76b19661da20cfc2a704ca31940e086f881c7018401a803900ca0ec423d40298052038c1c840b388a600d401c80b2820f0d0460840e380521fb407186051019038e01c803518e200a408380e30fb1041e01484b509e9038e22980b389c611e2014c0b300521d5c3048750816702cc014874f007200d4638874d0ea218143ac8c5d18be159c3a387490e961aac36a8c87195615a43a140b3805200d401c845308f21d4427186050eb102c658d8ac902b22d62014c06100be060462e831d0976041c37f8c5f006a00e46c185a508ee067c197855f0aca018c032854d001e00440a6806105b6044c02f80350066004c01b8039096613ac27784e90162123c1f08b310d62071c0ec80290166117439d85ff0e7902ce01a803302e6038c6638aed15be2bd439d82c9016500a601a803300522d545738ab516460f6405d83ae863b12ec083819f0bbe1bfa16ec691063a05cc5a683791695067e0cf8df2820f3174083426f8676367c5d3410780c612ec03082dd0dfe317c3c6810704de16ac2ff87ae8b571e84008800f09c6055c2d587a284df12ec62f86ff020e1e34031806105ba0044007826f0f1e17fc3cd84e302ae16ac3c9426f8976317c37f878d0026004413780610226018c16e872d065a00d401b8b1104f32dcc13c8b9c8e5b00d40198011001e138c0ab8b2b169a2af4588810b0b4e0564228872c820f1e34031806105ba004400787bd0f321eb408384e302ae1f5c2d5c1471699041e26588090b5637743b7855f0c06041a3c6c78d0f320b0c3d6478d858a0b1c3c647658b4a11e237fc035007211ec25d806100ca0ec61d884788d4315a4194465d860a) (ReplayFast.packedGroup 6 0x18b60ba8b4e8c4f08ec45040fb876e03ea01dc03d00750dce5c28ba116ae03845bc42798472226213bcb9517420dcc5d6403f807a00fa10cc63b04322b9c0bc8b2280130bac2d340038a522f7a000c003000200220c9cb1908da2f32004c0310c3a189c1f48d3d00120152000c627000102a60c985a680c3018431680a8807f010401f8b3c807700fc01d8ae2811b2b0c0468af284eb09e413a827716e912f622684bc8f671ecc5834619805a1862092c125023e2caa3dbc68d01511ed63ca80128e5f010c39747b3960605cc56f47af83ca07ac14c47ad859e17223d5cabb01862e523d2caeb01762aea05fc0bf0f491ea62168427119906060c08af6817f030c05f8aaa8f4b2b1c05d8af68f47107427947a18c16180c479418183022ee23cfc79500e5031e02180c700e51e6e5ca858317351e660f281eb05291e5e3058a1c8f2b182c30187ea8f27181c30582e88f1f08ec11c89088e0315fc380478d8472241a1c2c449082a015c1c245958afe17dc2ca4701921e18046de46258afe1894380896e8f0f011c3c3478b80762b92087c0bd01822aaa06fc0df021d1e1e287802703220a5a3c1c127023e2cd23afc23b04721d7a3c0c0d308910fde08b83f7079e11da24dc49b02351dfe58f80fb167101e61db80788ef70a1452f47799592057c5ac4777850e169a3bacb8703a22e923b9c4970c191dc61fc860e8edf207c04488a48ed706d42168427146d1da61eb8da28ecf20a44288201108d1d8e409876195de2d3c0b98b2c8ebb2a1441e830110491d660ad815f15591d5e1bc8b4c843318ec0bb817515c1001610c80048ea7118c23d46678596323209bc1370ccd1d466aa8e0e8e9f0b4c1af8328870b0e1428742d78ad20b5c3a6c55b11010b5e16b86418ab6207216bc7470c82098c12e825f030a156c425882f19561a6430985f91126159c432861710ee13b4275843f0dfe0b5c08d8b328c2f133463f420183e60c04655861704011d1e12f87470e97216c429860b0ab6215a3a4c393004d1d1e12f860510a51a3610b8364836706dc1cd81b28c830974320868d0e8e0d4c1a5884e8e8f208c1a688148d1b0cd42f34641866a097412f8817108a0d642f3885c8aab12d40a284d11b7106ce052857d18ea06cc34685550c811c6e040822c84cf099c094447f86121c6c23f47458b6230723a1c195038d1d0648c810b126d1cf639e8d6517991cf60828cc485af0424085893914060b5c438473b828a231239ac7b911951cc62718d548d5b10b435644a7877a129a397c0cb00e51cae394881b1bbe230a394c72910a6050c50447298282051c43a42d789b6050416b4493808e078c03941ad88da124a0c9c19303591c8e12b865e86a307cc41c41f983f20d42380c97d084625ca37fc42d084221b237cc88110c6108c435450b83fe142c33546f5802a27ec50c4015802a27cc21389f08de7226c48f8143104d0d5e1ab85870b0a2daa1abcb5f0b062d8a1a8cbe103f62b72017c031005e00ac567434986a2287c4ee834913050d461a8896506ae26d21a8c351069a257a376c44d0cbd1b9e1eb8d728daf2e7c5bb827716291ac60458b8919451abe13081a88cdf06145a8466b8cde19ac4a7468385961712337c60b128519ae4a186050ab6254231bc06705a518c61a082530ba2113408587010d123512118c165157901463158529033a014423b4229838607840f185c4833f0d740e082a7033e08a404082308c1f01bc60941cf83d207bc14a410d89520ba2053c1eb03ce0852032c4cb10ce29041f0806509be1212005c9071252029444e4007847608d44b84005839e002c31880a7000a001c08644b787ae135425b45dd83ca0a422d7c5350b8916ae6b181a8890310a429c83990b86127c24041dd83ba36ba2bdc3d10891150e2e88df88a6f092c1c24525859e30ea28fc07f0299121643383c314ed003e007848485cb003c172451d801e35e2287c00f1acd116e007845a8223003c088424b801e092a26cc00f18810f9e0078c34804f003c0134073801e01ca1f2c4d907ce2fc41f28bee87cf0fa41f344d995b62b641f18ad683fb07f426f84d5046a25e20fec4df09aa25020fcc1fd03f22b42262c5a90bb9111e33786af0941099e22882668883051470a44118ae2246a206c5af1bed0f0e268890c86870d0c43d43b1839a2d4a1d4c3031bb500d612f8034833f0d740cf4391819e04da183c133026a172a164c3371bc90ab6147863685470dbc5ce40638636018a13dc5f90fc909a61348a5e831f0f94565418988a212a423a418182f22cca0a9c3e5178903860c780e0825b124467b40f1825a03c41568e068167097469040ad888e1574220406590ce355443a4063862a0c644124061805602ec307405f8bbe2f5a01cc51f0dce103201bc0371526136c44b403789b2137c443403586420a42019c12d1c0d00a60568082802b10b421189f88027003c039815303da1712008cde51916361a007c0390bfe181400a800f194a0ba2007c029001e0d942f38391192600e2007c0390722324c34080b3002a00d401b8c19064200a4030805f00c6019400786ed046a1c8a007c015006a00dc60c83210166062403080110226017c0c0800f005202bc01980130eba14dc2f382ed0aba1174663877902e638a2009c0b3002a00d401b8c190642017c030818104be))) (q (ReplayFast.packedGroup 6 0x1cbc6aa869f0f69089e068801283331714257857f0332118423581970f02359403c843f00d2179c2d38d4d01060e141664209803e2892100c0650f4106be2b2851904fe079c4e241998b8a12bc01d857f0bc206142f38c17032e359421f84ed0ea1065e0c2879a83270f0c3fa40c58786195a01dc7930fe600ea046c0c50119049606889a300250196032806081ff08246c240fb9732161c5e640c58b0e031203cc3cf089100b6092802d0b0e2c3c5b88abb16962e2c5c881d700f103862d383d90b8903162c18bf2811b2fc42c28bfa80cb161c3eb406196962ca40b98aea80ab180c526403b896212bc01d804300aa032c00940558e7a00ec20d841909da019402a85df09d10156097818500fa010c2f384b1095e015462f80ab044e0ca4039803f04e2072c16785c503d2018404680c517e20de45fb40c5830a038411d8b98811b0614062808d172a2094563408d824a161c587861909fe10ac431406192b201842c3835680ab015419783290ac206ba02ac4ed00fa061404684b105d6013c298805504722e6202ac4ed00fa1f1c34088670c9a03ec03e818500aa19843cd4055805a061402a40fb8b0e13fc427408d92b236f43c784d100c3161c0c9403b8e7a179c03284b1095e15fc09780fb034203546c28247102e085c62f8c5d044200a419482710bbe10242578561083a01240ce84790eca115412581a3032e17040cc812500761d9c40a8cc50f6603fc31c86290fae0f8c046403b824a00ec1728201032610bc6638acb0eea0182100c1bf04020d5e3ac8b18840313fc4618201117106fe30588a081f71cf427684af025e21442ef84af0e7a13b4097885100ca15fc2b080fb18be08ac0df8d6d083a0e0420f8356837f06140df8811047606142aacb4b083f182c39541bf830a2564172823b037d0b9666287b302ce057455a41bf830a227c44d85550c4d03ee257873d09da04bc42885610bce0194258857f035e0ca407d868105d6112405085a7083a020c22a845717be0b9428e853d037e14a20d7c3230cce207a07dc0b900d212bc27688510ac2061419a84b106521d3c0d782eb0b8a013c20f8d6d0ce614c4408823701f630a2339c57f12b236f43c784d1179a331421680071139107e2968069030a15fc06d841f082a077c0d8885d0a6215c440882370d5219cc2c44811902220ac4168829099a331242ec9590c1636f2428c18509d20b8c3da4817848e317c197473d89e61cc422980650e791f5e5998af702e62d5a39ec3330dba0cba26cc0db101613642e242e38afe0f0c1718bcd0f02195a032c12f0ad201920f2c60b103501960f284ed030a12bc27488170832084403287d7168a1cf43d047d78bce13b4274820b00ca0adc021818503ee12c425782e30fae317c0558227065a01cc16780e18b0e03823ebc7d709d20bac02785870c16213e1f28862902f13a40c287518ea21ed63d087f519891d461e18cc50f410b8e2c3895883cb13cc398857f087e06142f3833503ee205c62f832d0f6a028c684822705c61d44265819308a6061415f8dd704fa0792171c2fd0f9e108c00a8141057e094417186990ca205f23dac731065a15fc21f8185096212bc15f827d0b8a1ed4115821310151ed611f87b4902f1cc422982bf05d60d941df832c8f372f3c3cd4065878601923e6cbf90f990a0e14189c480cb219c4a480648f931b743e4478b89da05420dec1bd0f15205640b881104022052423cb3702f22bea41ccbb9166605d45ab416b971a2aec0b58b98906b2e3455d8165161d20960f281fb16f1208e5a28bf717ca2c04002c1210009027603f809c903f0d94651825d1b9120663e782769027097c6ff480d82c605ac55a480b8926089c06d480986360c5c493480382a21a7a198cc770661064e5ab8ac702b2064a3fdc6af05251fe603188330622210a3a4c74906e51abe35782988fef0bb419747f590ce252443a47c78f1e0f944304485898613a21e1c3c3090a137c26b8a408f8b056c5ad475982ba2d5a211c7a90f8e108c46b4005854200121bfc03d06fd03865908bdd16c22f9c0708be2825f04bc6a8469f8f8a1d6434f8b068fe7297c14287c88fe307b4397418f87c6063a3f6c60311091fa6565815f16b51f9e563816717991f8e40c842d10351f7e28f8d54812f025404b8d5c8fb715ac21f47d9975a2b1c0b58bcc8faf0d94651832c8fab28cc52d8a330846291a026c13500991f4e5668bb302d62f523e8c7d10fa62ab40b58b1c8fa705a46c88aca8fa32afc6c88b128f9f15fc37c86ff084e217a02ac0c500aa2e523e6c04f080d1f2e0ac8ac68f9304d462547c3868622dc19e88c08f170dac6c581c285730d7c15c476b9342265445889ab09a633e229bc23b047224121f4c76b05d10dce29b802684eb09d45858b1104e62c4a0f2c373163100c60f28205138a169a016c02d006200ac557400197862f345638ba1166600045d081d716f10dfe020878a824b04945818121162103ee5c58b7116522e4458781d701f501563e18b7d178e2f0c5e68ac717422ccc1bf83e903b6048402a47c78f52233a3e1c041007a2d0a3dfc57f1336109c4cc47ab88ca3532000c12107d20002062c7ab018a030456347bd803e366a3ddc2f10b4d1ee630382e88c772bf431d8b38878f0f1c616463b82f22efa1d3ccad074d10be217842b119d) (q (ReplayFast.packedGroup 6 0x68406a8aa303da146c3218073047e0d9414d8d2f056619ec03d84ed014e015421686030ed61e5c17f8db280ab182c02a407b86ca0a6c28d84f3074a12d41be87a100f6029c054c01503ea189203dc3350a36029c0ec818f00f5029e5bc8ba1170a2eb413983b080f700542c087d50c4a07642e9870b076e1a5c1c786790d360ee434e821d00f60f7a048c28703d20632046c5c51a1e179c0538465026a169c3d5828105a501e60e38c5d0389000e0018792807f1b8c1bb80a8800700fc2bf8003079e0ff43c0403f8006004c2bf803f098e13b4261808c807f15fc0098003007e317c048403f800613cc20a80bf0afe004c03c85e7007e159c2bd867701220d7c692862a807f13cc2bf80130006024401f80bf0026000c2f382f105da2fe42bf856d086a334406340bf800601e400985e70ac215fc048857f05e20bb42d384610ac606fc2bd40798b8a00fc00980030bce055c03c856701ae13b421a8cd102a2317c2bf86c1017d035e27984c709860fd423c40798afe01e421f806901ae13b404885c509620bc41af8c2f1a4a06a42d3856108c2031a0abc5e7000615fc00982ed012102fe08b8701106902460a88ce1098e13b4046c47907ea10fa01fc09100060f3c2bf808d034203640f6803e811b15fc001808d09da1f6a046c57f0026000c04884f30bce1054046821503d2054462f835f0aca0ed433d40918b8a12c400183cf002615fc04880d90c7a07ac1268d491a9613b462f81568123000c2e285e7012208542b480a7017e11842bf856b00f206fe06b80c6817f17146a180be812315fc00980030bce023426384ed012206fa046c0131392179a001c01301ea000c2f3808d057e0bc428f41d98c4a00543df87d50e1616b4286408d802603d43888002809f254c4978935094624ea001c1850bce004c00185670f9a15ac17887f719c2031a001c5e70006004c04684c7098611e402782f10a2207566ce83cc811b06142f3801302a20bb40ea85e108c202320eac15105da121406341b386aa06ca0d1c07f05de0532001c013000601fc07a85e70a3e03d417882bf029d000e00980030bce06142b387cd0ad617142d282f10346130c063827d065506fe34885c48007061400981bf0006130c2f080c6800706fc66085e7030a004c0018461034703d42d382f1034502363dd8150800713cc2f087d10fea03d40a88d25011a166c178835f188e000c20e41bf8b8a33042f3801305da06fa0d1c5c5096233042798e0d0f7a055c20e801d034635c426c82af1a7d06fe0a88ce11b3a131c23c85a7072e09f42b08565066106be13e832c825301a416940c78fa2045a04bc16902ba2d3a049cd9f104e0c6442d403f8ad6093a016c97f08de101a014c7411232242c1d6894480271e4c0168c6f09e615fc0098029082a106421a83fd08de12c4257856318960b940758a5f0106171413083730926016c33d402988ca11b423784b1095e101c04b856300fa312c17280eb14be0efc20e85c504c201245e08093044e08ac01f4013805a31bc2798013082a00a40634125824a08dc4508601114d04964548601115900a61fe84350ace0494131826104be097469f80290f2a1d22092c4b1095e159c09285c5059e1e7a092c493039e14ac5b740c7805a31bc2798013096210d40c1856703aa0ff4092409380d214f41048098807f0f9c2a38093073e1472009c0c7030a12c4257802d0ace15fc0948c5d17fe004c01f4129818e12c4257802d18de13cc15b841d0092089c06382b7005a159c0c28cf70401031e0168185025206142f3802d0ace06fc3e681d5018e1a0416581af065d031e3e6857f19ee031c2e086a50f35031e3e684b1095e159c2bf85c5052a073c10380c7040107562b58332837f0bac2b5832e837b1abc6af850e835f083c14a840508061d92097ca85062e244a094c567024b1a7c08bc60b0fd903ee5f583e50bb6235205fc5c51a9a0b32054c3751715004e0688c5300b6004a01dc357179900b63c9803b0afe12bc25880bf0b82061401681a1024a1fc40f6812f01f611b4230869f01521cc41ec40a9830a15fc27485610ad2091c3fd8c5f01521d7413a876281f702fc016812f096212bc3f88125030a00ec2f08d550f6a0f0c0cc402d830a02fc2e084b1095e00ec2bf80fb08da1184235802d09da1cc421f88190afe10fc0c2869f1a1200fe0978200805b06142e0803b0afe13cc2f384e90ac215a409785a7022e00b43c08d6500f210540418069070a077c0de875d0dc500b60c2812900ca106c016854f0a7a14ac40582b319cd00b62bf85470cee07a40f180a104ee00fc0164129830a1f8c13b4117830a15fc34f8117013601940df83170dc503ee6aa803b0bc2061425781af025207543fa87a101f6359466241d5830a15fc1e181990f02026c10041af89e600ec2f08185095e0b8c09787f510a2106407d41998fd22ec20cbc82317e102fe25885c5017e179c294852703c209fc23085a703aa35c40c281970e6213cc20a879a832f15fc2748443032d02fe2e284b1095e00ec2bf8199034207ac397812504fe11b4230846b01aa02fc34f81af025e179c4fa85a71952079459887d7076e160c0ec877e87b313a427687cf0fae1e820d7c1af0b4d09fe25881990b8a00ec2f38c1704fe0b96625828114bd09fe25880d50bc212bc09285c503d6) (ReplayFast.packedGroup 6 0xa0c55e44f19b1e2c42118c23117390a0e0af8b4c811f2ea45d98b8116ea023c55f41998332203414144d996a2057458a434d8ad2159c6c0400595f62e1c59b8ba5000a2e62091c783069a048c58144af895e2d2a26ac433175913460378102896f08d449f406380c6245a258c19d093908c61188b1084032afc1008b8c895f056c587449382be2b1a219cb5702b62c621e4c31308650dd61ba8bb2874f0f241d344438a6e2452097c303025d0d5e0668356887b156c325443b80d218da098c131189510ce181831b132d10be02b89d88617138c1d242e7861607cc04482e6818b026c062442b813e37f40504407974a101c5a6441f969a2e940ae8b10882338045d2440782c22af2201c00712590cde0f8833687fb1e3c4bb43e7809e0bb466543e581120f5c20843d98a0e15dc2a142c7858e263416289a4858f0b1c1ec43df87be12da1f1c24b0da50f7e33883ba87b3269416189d0866f13c41dd4011828a0cdc008415782ae171a154c25719f6324415443ad83e6313c6554339860636b20e0c4450672154c377408b8382022a19fc33f07590f4e2b386b88773159c4df43b785d21e4c6e343b18cda0eea1d7c6f10b850eb61dd859f1a2100e61cd8038874b00542f0439f820a121a1c7c2c513ad0e261bc8cba870b1574050437d81ce332a1bacb5d02b62c7a0d1c2e90c0e068a1b9c135078d0696196832f04c2069414a436d86f205665888abd02b22d321acc3791731065634185c5059e038205ec1950451001605e800486af29cc26a8a48869b1e0c58d433d877e1832169c2d316290cc616382c311790cae2a484c885cb37ec23a42e38eee0852094c6df0c1e04a422442d395be05dc58341258f5204920bacb59177605d459a42cd97762d640bb8af8817f02fc3e142b386da2eea157c50116ad0a1e4238bbc85072afc0b08b4e84ff30dc50f88c306b226d213bc3fd1ad909362298c6f1bb107163e781c483c307845d8423f847e0932139c45308e9093608485eb11fd08fe084834d06b2231204ec0d3013908f6347888683c7078c5d84237867626ea100c1fb16e9063612e82cb1b9234ba01bc5e1006e05520a4c2010c8d00de0a4855f1baa2ec427a8149006e301c2af818d044e137c2f6823c844f17b4443418d9baa252c442855d1b0230245264037806e05242af8c9f176100de0a4818d0292089c2af82370bda00dc11ec55d149d08de5368a93129623cc11b888504de1d141b385730bca3374543423795260cf41b48ba6844f05244d341ed860a37420a4c4f50abe05241138c0709f2191c2198d8103d9055e1688156844f05242af8bb10127024c6cf8808843b0b44167821c8413003c2e141ff8a8a1eb20a4c20109ea082460384f90a2e052421b84390bca07fc23a85251321087621e843b00e508262af820903c1083e0378d328413367c049831709ba249a103c4fd1775080627f84fd179507fe01f85910b9507e606e8c3083db17e43028acb14b2225c044895a82ab16540aa41e3975e13ec5d641e189fa2eba0efc5f9142507662f68a1e831b063450f41cd812a1d220e3c4dd09a229f20e2c6ff10c906fe52780891299068e2f98a8c819b134426d8a42815b0334056419b8bfe23ca0cbc6050c1224020c7c3d3079e164a0c6c5ed1439058e2f688f282af0b3c03941559a3233d20a9c01d1add0496468842111b10026004832c823f07a41078282821f182c2fb8886821b047c11e40f381e6068a06fc11f01bd00e62ba803881f72e3c0cd8aea81af348c0a840c78c1617dc47a40bf868a25aa05cc32700f902a630586070219029e2bf89110bea36f204bcab102ce2c0a048caab02ce2b7a046cd5509e901ee03d808d163a058c583408d80f6025c3e2407b9626025c5d8405582a62b2a027c657009e2ad40b38b06809f05840ae8aac806b1f9c58c402f819a33ba016c0e70e2100a655d8b7117222e342858b9a802b1a841964013821e1e92005c0030b0e32ea001cb570f962c62000c013000604d407380010206119436e851e80030004001846d005a004c00184650b4e179c178878b000611b4000846f080e15fc257863d0fe60e2409a82e5007d00063c98013000611b40738135000201fc0818d8105ca013401a87df02a90006009800301ce119400085a7001613b42f382f11c19002e0098003000202040738c8f18be0532000c57f00aa000c00580010ad9002e23687f30bc1000600985e7066a02342e0852d00aa12bc001846508de11b4073813519d204f42bf85350a8215842d387f304a20bc4289807b077e05346ce81510e86352451284ed017210fc00580d5002a1f640004015802604f4001846d011a14b42f383350a6a15843f9805508ca169c12882f100f605442768ce908de170428983bf0a821d0c257813501ce05346a4800b01aa15fc21f80b91b3a289400a8d9f005e36cc5c08b7517562e745968ba9039a04841d7400b8afe10fc05c822b009e002c2c381f90051002e2bf843f07ca024457f8bdb15b22fac0ff800a8123005431280a90e161a5c34c86790ca234040bd89bd021628c2027c57f087e108c0cb812501f500a60148601009d00065be8000811b000c09a82e50b8901ee0018623002501560098003011a15fc2f385650b8214b40fb84af08ca11bc2368135027a169c12882f101221fcc2f082150466))))) (q (q (q (ReplayFast.packedGroup 6 0x374a058c4bb0ad9000e1e580c509de03b402f84eb00760c8c00182851a41000e23e823105fa017c13880b31a42098c13e8159021a037c24881130162083c00140df8432037c1b2410d84f2182416288b881bf1ecc086863308ba18fc06f82a1196e08841c440c580be00ec19180ed04620314145828504ce0b1c2ad80a11ada1cc40b78628858f34ac20382e508ca0b1c1b984c90f450b962ad87310c961472062c03b01da08c42ef80c484f3151417440c58ac2013c050806b02de0b9201dc23100760cbc02f80c5049b119c36e40c581da08c4062807d00be00ec1458407076e1fcc126858d0b1e137c192424d880e14941ac40c5885600ec076826700be0a2c118832f032e32d436e87f308ce3314292824d078500ee02f8231065e097c690842b007502de13c88aa80770f2c118832f0d0218341e580ed04620cbc340805f04be36240cb83b70076153c062804f09da130405a870902de02da01dc05f0dba00ec0aec4c109d100ee3d9804f198a02846b6815d02de26cc312803a8567125c36e40ed81da0f2c27584ef1392154a076c05f071e0a14076832302a2131c2d34125824a108a076c53707960e3c02f810101da0edc11887f700be0e3c145832f0572039c2ae841f04621fdc02f838f050a0a2c0cb82b3092a05240c08c570661125617485ff13b60d041628b9e85671bac163858f0b160a1c15989850c75107e276859b07860a1c0cb441188a21b721c7c38f0986017c208832302a1104620882310fee179a208c38f00be338419185e4871f0e3c1f4c5e707970dd42f2438f8462017c4e487f70ace131c6ec855b03460efc27685a7087e09f401a841107d2192c303838e866304d40c78c4309650c9e20c843e864b05241744181850e13fc0c042f786aa0d3c4da40b78aba13a42768477016e007c07b410d8f66043422e40f78ab2157407b83cb0b250b1e621897e855f092c23a423180be0c9c2f5405f84620b1c192805f055e0bdc2b484fb030a0dac16a84f10ab61432192c2c70462017c19284fb05ee0b1c02f82af0d02156c2ef82d5030a107a17bc375058f0abc118805f056e0bdc24a85e506d617ac4aa8331131e11b42c082d5058e065a198c23105ee17ac4aa8063092a0abc02f85e506d60b540c282b709e20cc427c8761025a2f5a17bc2f7085715741db42f784620abc24a818500f617ac21542af84620d341db8231053f157c2f9429d855e0a7c14e8b26855f2cbc1508b82846308c402f850f05ee08c4157805f076e068c34085df0b7d143e0c282af0462017c2a183b70ad2068c1b58d8b05aa143a2a1c583055e08c402f85bb06be150c2dfc2d5030a143420345bb855e068a2c1c231055e0614027869f0bbe0eda0d5c2150aca06aa2a1c2eb1a550cc619888af058a22ca157c55b0a86017c293868105aa0614118855f0aba0ccc0cc828308da13a427c849309da0aba2a1c18504621a7c2a1804e85070a0c5ce454d84ca0bea2a1c5df18c1149e2ad85e4858f061465a84f9058e050c0cd44df8b7e150a118c4df0462179c1bac55b034508c6293837500be0bc42a685830d020b540c285a708ce14341184583834615362ad84de8a6f13741db452789be177c1ba44df876e0dd426ec55d09090dd61ba85f50ab617942f3818506ea17943e88c3f187a017c1b0855f1b2a00fa1bac05f06ea0bb4257c5e7034512561db83758ab631820bcc17909b6137446a4179919e137c47940978122332c0bc8097050d02460488afa80bf12542b38527092a017c2ed85bb030a10ac19480a1133e13c46c284af00d201ac2b0854d14360dd2293c55b092b0edc02f849500be176c19485bb030a149c2ae842a8a4f150403d44958bb60ca409785bb030a16041268c6f0bca255405084eb09aa267c0b784f10b062eba02fc1850b76176c19485cb076e159c398869f033211b42b1898f025e18e429b805f092a106455f8b9d0ec216fc29345cb8ab6176c19481850b7606642e585408c5b2e9c3168b2c8b97176c19481850b761a7c0cc846d0ac604bc2f284ed18de18e42e542af841e312a0cdc2af16b1065e0cb819b05d1172e625820f0b9518a631486368c7304cc62546378c96371417446298fae18940a0872b028618245074625969a160c5ac460f829214722ddc5bb0bb60ca467085f58bc20eda2ddc5db065204bc0a88ce1030a17d461e86230af616ec01f45f58b3e17ce2ae8d808bd7157c1db45db8abe15a41db45cb975a160c5ce45bb8b1e0524174858d0fa616f42dd8bf48927158c5eb82af0a02124a2cfc69f09861f42001c583000516461fd843e8b0b02dc6fe80b48b0716fc4f3416797922c5c0b38ac4895f12bc5c64423884623ba2c0cc6f085515ee073851e839b07342744573815200022b6c8c511c6228c17388d08ac71de45d745538bce13da2a2c52711a6231c32488e48a8716f45e945418aba13a229bc2e90e5616fc5b245278ede234a28ec15105d21cac2df851d16d9149628e85bf09fa0ba228ecb5902c22b2228dc1430282283228ccb970a022e52289c59909d1144625f853908a231c42548de6818b13a4062450f848e00fa20fc41f0a1b192c27c44f189e22e720d1c64b03450ede32583b6872b0e5423b41c7838e2a2c26b8a72892b159c21f43a7892a0e9a27dc567085511ce24e819d08e513e64b682e88507) (q (ReplayFast.packedGroup 6 0x21d439586e710c5064612e8d310d0610ac3f982bb1946073c5c481910a7e16bc4408079021d08f60ac8569105a0cdc40d8853067621bc424810b04ae16dc65586950d16322414f82a505d20b0411e85c7093e15cc24182d706a50eb60778b2c82b3056462f823c82b3056441b83ad064637a21d6c569105a0eb4424883f04a60b0c20f856110f90eb60ac833984ca0afa0acc339110e1a044248159066e21bc40d810b0ad220b419c8887030a317c2158279046a156c1238b2886730cdc2f184f4866f0cdc11ec55b04790b1e25482c6866f13ac2778567030a156c43a886b018e220437c843f0ade0cdc13c81510e562d5a19bc345014a103c35d8615084a15a4416424d8ad20704126872b02a206140638003169e0c5c1808920849b061402f83231b6a159c2ad8569048e374c4098835049a05aa179cb23156a1d0447d8089021626fa0e0c2f302b31ee43a640c782b2070406342f3800637a20e0c3b1066e00e40ac857f103613ac276800111ae15bc19c88cf024a0eb462e8d310b8622a4458852d04720c4c2c486fd0df619a40e083bb11860bcc45043ad866e00e440d805f067f114c1df43398ace0ec219bc33f066e1cac46188e10072206c1d88c5d1152120419c433782b2031c3408038831b12a4000403982b2031c0ac857f103606344798039118615a462f88a10c4e22a4123833711c20f6c2e8831707ca16741ef433782b215c42bf881b09da159c46b843f024a233c1ea8aa9154e0cda01cc18d11e622e40ac857f0ba6181c174848f09d613b42b388dd0002235c09288cf0b6e170c2b783d50a5a00e4476853511d614142b483ad1141123e16f881b11c21cac16484818d32184c38783db8ace233a1d8c18d11e50cfe0638158831b180c0acc185091e22840b188f511de206c062855911d60cfc2ad88f307b6056445c868118ba230c45480f9116210ac0c6415991de206c2ad88f302c623d42ac88eb0b52179c19a848f11420ec4461825702b215740bc43b191de058c47a8c5f11521574477881b0ab623cc2ac88eb091e228418b88cf02f20eec2ab84c4867f058c47a88ef030a206c062848f11421254461868118be22e4454849b11e60ccc1ed86dd11ba112c2db833f11da157424088cf07621b0a19fc48f114223bc40d8577067e1574467449b8ab623ba24ac8ef091e0b7c2ad832e891f157c477444181e214421edc8ef02c623d427588e108fa36fc1ed855911d6179c19a881b0636135c26284410e26230c37484a9126612fc1b0831d117214b4454852111d9058e477855b02c5022e1b1808a8913162c3b84419988613ca00dc01b09a102b620c80ac88ff06dc11a81f11afd11be4ae8cc488bb1814410445b8b6e12f220dc4050419032e38480cb015e106c62841ad81d606b2215cccf1aa1108e71a8b8c883f0c4466c86850e5910360c280c4880f0f6c7174403891200020eec1dd19450ff629a8c73091e170a1a9c44b0b4d03be08d80ef06a50fee0a886a106010f761fd855b07b90fee51f860514750f7651e860b14750e3e19d866e87130a442e343738502169a1b7cd1706de0dc45c5435983ba0aea1a9c0e50a660a4a107c5050b5a083a19ec45b0db90cc63c784b707f9001e003878d08050c962b48924861b141c2bb861a86030c0c6dd42e582861cea163c5c704fa1162118c147184d026e04d823083d316840f442c58d3e026c57742a38522334a150c25d057508c61188218853f0d042064291826625842d342838f0e35da13ccc5f0a6107e61238d8d03f108361068d848463046441d811a842b04bc3ae41bd837a0a4a014c2150051083e2db863083d316cc29141cd86a611fa0c0c82d0602214a0acc30d0e19043640286050fc903fe0b6881c81bf07a414840c58006017c0268527018a037c159868118c5031602f80030a4e013406280df8ab6037c022826701e201ec1498d350b4a0984131833d0226126c2758067039a0e1206fc2670d3d031614f8ce104ce1f42026c00300be013414f8d13009a0314068855d07b903162ae80c501be01344d983dc818b017c001855b077e114c2af855d012613a408640b181a60fec1ee404d809a0314001805f0d3e04040cc8467077e316c141846d0b1e02c2062c003009a066406280ed8ab6150206fc003007d0316001804d03321304001869f041e017a026c23102b2017c00180ed0ab61f44026855f0172131c27584ed077e315c06f8197030225fc06240df8ab637543e881010076316c15140c5818a00ea05ccc4502a10136001805f01be08c407681590ab603fc2c6858f0fa6157c13c80b9009a052213ccdd505d216f40808c5b173908c62ad84dc82b3037c001805f02d605640a884c7041f169c140803e82b3017c001855b0aba1b742638377021b0f0c5d840ff86be0efc263815081db17842f240df8006017c3e8859f19c2358c4e78c1903ce157c2ac81a8818b0a1c27e8d1a8173163c2c685590fb205243e984ff08de2dec5658bc50a162ec2058c5630926291201dcdeb174d000e0c280b100be00ec00180b901da348414285df009d02c6001803b01da1cc427984190bbe017c01d800301720c8c076804f0516101c3f9860e800700ec2b3805f00760c8c1e580ed0462031427580030ab6027c07f80a10036019c05880df092e0efc08940df80c20b744d9864b18ba) (ReplayFast.packedGroup 6 0x2cb20abc0c70c0a2324305855b118902660ab806f0131086e1fe845119a612a46908d0d01e203fc24e83a113c613a20dcc45119a612fc2548d2101e212741d38c49050231c20dac1b504360cf40da8315030a03140dc4315836a294c304824c836b086c18a8a2d071e27f427682e9141e113442c855b064a1ab40da438f88120e3c10d8a2d1bd2000c42c43a38daa194c083438f862a11f4279431584360c5413d8a2d067b182450e4315940a182450042e18a5a14e42518a16856317142e1813b186210ec6fa8592855f050c71b427b89d60544028424b92ca092c13d42a189e611446698d4d06c9092e2ad824a84f718144b4424b8c16259a124c4d9177908765a8815b1629082607a851e83cb054418041df84ae0b820c4c45119a60a440c441bd818e11740f28640830708cc1bd41738c12031a00bc0170679055e00b81568273005c1574111802e0f8a086c0170439026600b8208806f005c01b4073802e06f202dc0170e91016600b813880af005c513400f802e003a024c0170495011e00b8c3a804f005c0134045802e01ca021c60510e5005e00b80470eaa006630580c6802f0124088831500b2015c0c180470086011402d810d0492005c1ec80fa802f0ac402b8017021a02640248059030600640b98cc3098e0bb436e81030b3d05ce0248111062a016c0238057021a092402c8183008601141ec8060821b011c2b4810c82230f4c023827b100d017602884f48093006400b814d0086015c023804900ba044402885670e6211243d14111808e043204bc04f0fa20bb404b404d94be0a4a023c04d0fba011a026c0470baa0ac402c8057008a04440c1804d074605cc1c782a1089e0cb40ef8dba8747179c00c8017029a330c120c2f1057d05ce088805900ae060c321804704820e8c0b942418222016415880570306011c2ea85e706c20904227832f06010e8e30287e10efa1e9a088c3d5008f156c02482b1085e01140268429008e0f6c1d18cc3098e044464c83150bce157c36e83b905da018c5c04111856210bc022804d0746330c00c83db0ab6016402b8047002e017413282a10222040c3ff86f70b3d0e8e1ed855b009210a43f583e50d020e8a1f2c0430ab61fac3ad8045085e05cc10c83b906c20e8a0b9c047008601140b943db8ab61d6c158842f0032005c02180450f8205341808219065e0cb412082a106c905ce5938ae902e62d221ecc75f0eda08d43c242418482337a18ac361111d077e0ef831505fe1f0218ac31503bd04363ca810c87ab181406343d38c1617dc3f743b98f121ff40db87b0871f0d7c1c7423189a608c2150c047008a0a821d8c1f107b10e8e3ee85f9101d086e2ff821a871f099466442a185960a82158c2b10e7e1ccc305855b0e710ac6302873280670ac40194353831a171a1a8c2510b4d0cde35585d107ae07c42f742f3846a20ba167c2390a610a7e182831b108908f632e823d0792216a11ec305062a0f2441e41df8f3a0c143c84125828e113412b834b08b6176432f40a9828e185c645835080a3156c0ef80c70e32077c0638215016602a40c2855b09ce0144398823d09de348421f8125053e0c0c15ac60b11890a7e5d6827d19a6000a11ec3670f862d442fc873483bf0854059818500a21cc411e829f09de0d9c15a81df071e2d441a1834713750ad61b381850e5209fc5a8429f847a0854059855b0e62114427b8d21053e09342548cd3097e34340788281059e12742b083d30742151a14fc55b0152139c398823d030a0144305851b087e2d5c37a8301033612a4001423d82b20854114cd210c160b5a0efc1410286077a10ac0a909ce11442b0820d0952334c0d680f1096231c20c8c0f119a502a62ad85610ace02a410a819101e2334c0d140a9842a178425480a9000606d42f88892842b178469080510bce159c2b080ff095215cc00182d70d4103fe6718191056a0392028c2151a42014411e85e080a30854690826b08a21b742b484ef1266139c0c2829f0ab6362c21f824700a2017c16a881901fd01462ad84e708a212fc6698d0d035a08a42b0805118d90a7e10a8d21047b0bac2f342158e6213dc10a855b126615841d142159a42097c106c05f040710f40ac419188a211ca070c2df02a206440c281590602038425481c18b8e09f469040e182b215a40708141126e22ec34c86130ace299c38783dc83230b7c18582df02b206141fd40e18ad203840ac819108fa0b7c0a084f5049a06140a882031a6207040a08181123235ac1dc41c183022732070c56702b2064423e82df028213d412681c102a206142b48203059e0b2c2e0800101c217842ad819513ae2924539844b0021038616f815108c203841804203842a0ca45a741c18ad2064423e82df02b2050427a84f30ace056412685c508fa10ac0c285e702a2080c0ac824d0b8e33540e0420382a211f41b282f3056e08346b6822b178210720e0c159030a317413481c1056e3614030855b1ba50706027869f08c20efc194419182b20c0c0a082df0616114c2b483bf0ab606041dc89d7123208ec45d81f30112080a0c0c30302823034349810682b305644298181107e09546e1833710360cec43783a509960c2c42988750e561bb20c0c3370ad208f40c08d31077e0b2c0c884651a3906060ac8853105a07cc0c0833710360cec43781c10ace))) (q (ReplayFast.packedGroup 6 0x3c43168031173e01ce099828b189500c6063818500f2016c6c980e504322b040b08bbd0182012c03985b901e218b4018802b165e00f40a082c10242020c5bb81d70c3a1af41b780c70432021c41c80b30e121024105843105f6022449040b3844a088c05940c18182030c5c78bb9010f163c1fc832681072cbc0908ac1005601e46c9846d02ea014c04180c1010e2e3c1568205053a2462041c04b007a187a029c1db03a22e3c1568b8280632b040158b2f007a031c10c80791b261694041828500de047409980ad173e1fcc41c8175077a129c36480c318d6014c0ed8031171d014e597805316ed03c60af8ac081670a744da4083850a312a02dc185018e0adc04180790492016c202809a81070394474821880e7031c03c805f000601cc2fe80ef0106050450089b502162d040af815b15662c144748b2e810701e40018b6701060adc55b816516a20324584408380f2000c02f807301de031c0c2821880e701e402c81850105016e02d807900b2061404185b900e6031c10c8491059a11f410e8ba705a6012c5a88127094a04fc36386351a4203f407885c9023e1b5a041c2e9018a01442f4405b818e016402d407380f2061402c80c71b26016e1a3834506760d044c18a1f054e277202cc079018e03ec10b8157049a1144275805b00e6017c00180b30dba3484130826305ee1ca45b38c9f01062c240b4816516d22adc10e8bff07220162041cb51100223a4171407388a201cc0a8405b82ae114403c805b00e71b7402f405b82ae01e402d80b300bd016e34680fa80b311446728c6700b213a403984ab078e020c02d407388ee0e541c9807280b30164289847482af13ac07d815909de062c228815719a61b744c884408317179c10b82a082b303ec10b8159031606d40a881e90ad2374a0f4c185042e2d2c2b48246836b03ec0ac81850316085c2b48dd3048e2d2c2f381af85e234820c5c159027a01420acc0c700f205640a18a770c0629ca0acc15914ee03ec06384ef031634ec53041598c0605620c5c4cb0311056607d80c700f229cc0e38d3b09de297207dc15900f2061407d80c5031503ee0c2815900f20c6c06384eb01f617546908c5f19a61ca40a881af169d03ee07d897d02b2031c03c84eb09de25d44b9814309ae1964309871500f20c6c2ac84c512f5056607d84eb02b226042ad897c82b3056462f827a82b3031c03c8a771516050c0c280c50bce0d841b18151143a276c18082c9065a12a40da40fb89d6180c0ac857f018e01e40c281e9130225d4125856909de050c4858dd3048e0c5c5a58b8d191e0bb4691849701f507a6301815918be003450e856713e5056630180c70afe05640f481ed130107a606381e903db179c275833501c107a62758079018e0cec0c2814105be054453b830116a20cb42b9836313b60b240dac6990c2613bc2e38a6104fa101c2d3415980f209341db41179322335203cc0791102056408b40798abe01e40f4885280f305646ea807910ea031c0c282df028e05441978b4e80f3086c2af80c703d2214c0da81ed00f214c40c28159105a0cbc2f384eb06c621bc424810b19021a5434584ad075a20fa0f4c0790a62317c10d4079843601e442980c7068a06d42e68159034a1a042ac884910fa07a428285a90aba157c431882d1baa07c4246886b09da13bc43a859710dd089e17582be834b17ec0da4079843601e406384eb09de21d4366886a80f306d411381b505be085c0ac85fb0bce15641b2887d04b2097469882cb01c63334215804d0fe60aec0d2807884b320fc07c855f1059086e44385ed036907a60d881b7196621fa0aec47b02ba11da0d9c1b302160e6c0f44039851600e20dcc6030c1606d60ac8884808721bc021886f0c16156c438415788ae152a03bc1430e1d010603b84ed143a01045084077945201dc5148663049628a42f381b502ae26e450389ff143a13cc17085c508a635320dac5e709d60a820abca290bce0cd44648a07021616dc4ff8a1d09e633fc17086b50b8a1a2c22982c106a20a92020c4b50bce01041508a2900ef00347044041945201040068662808328a42f3824b06ca198c2778a070ba228a435583d70c26038c50b830d03e2157c49340398ea611d2006c1b50bce31741f0800d008200e45004041801a06d42f38c5d07c2010401c8605140d01062ad860b07c206d400685e718ba280c01cc4eb09de086c0dc400d801a156401c8561062900e600685591432180c50e807708fa317401c89b502160102006c47d18ba055c00689b502160964020cc5d07c2114c0c288530c1a096c2b484e312423764020425b830a287430181ed1a0e2cb42af832e84b3003450a8a0900ee28742d486030b2e341c18c855f124101de50485691242214c3958d6a801b055c62e82b1081213b4006860b0c0a26dc2ad89b8801b31740da85e7064a00343058605141a156c508404181122ac2006c505021616dc19a85d107ae113435584cd0da21b3c36a867d1912105c381865319fa121c12d82590a0201041f883ed07d605fc1c58077001a1eda192ca0b0d561b5432988550286041a158c15708fa13cc1f08453057e061415886f5087e0c542b48de90616138c6ec8285006a1d1a18ac60b0c0a28a2158c1b508fa13cc0c2845318ba18342ad860507c227fc4dc82e10216157c15881950126) (q (ReplayFast.packedGroup 6 0x108c08f80cd0bbe2e62003c1f7000d015e0fb8247030a10fc02b8123000f0cc40038077016d048e0c28e0f0a31015e21f824700ae029c5ca40d78ace156c30580d702460b9c2b088888247158452840d785be09c42b0830b14f101460c4845100a2138c06b4121857e1cc41778de8823f15a462f8247030a000434085c70a3210ec36f85670891046618b83110165043e31084990b8903fe019842b197e0e3207dc60b10ed03de69084f481cf07bc6ad40df89ae050c317872681b3323c57882ed15dd008e08c811b00da008c01081c3011903262db85cd024a175c064400d801a092a064c257069611342a88e19089a3692061c25f04ce0a5204ec13b0b823562047c27d0b4d01c606484e880af071403c404d8ac215a40d4402f805e278430289d4805f00bc2ad89de808f0c14061402f8c162752014c5e70952336c69080730b8e043c07f4013805e023c0098047005201345eb404580e201a402281ce808f097c52f8046808b011402b80de808f00a40c7802f04be004c2c98293039e04ec0228d290b4d00be009802904be164c0178046809b0ddc28c4047802600a42ae855f1026311412f82f90ab612143dd80990a2e039c06d402f8b820132014c58d005e170c0908028805f00bc12f8c43005e097c08f855b02de17946db8046805f004c0178149011f03140d2402f8ab61574274825f0982169a014c25f005236dc08f802f008f157c122402f84be344c08f8c450f76131c2ac8297048616aa014c25f05f2156c014802f09ba338a017c02904be310a014c25f026613d2009c55b0272061412f81350aba169c28b8c05188a35d42af8db7013a0cd422a855b002608cc01f8d63090a00a44d487d10b1603dc09f8377051a07f4047402984f208d407d88328027104412f85a708aa04d41e280c504be36dc2d38c05005e10446ba80ef06fe049c09a855d0abe011c04e827100520a5c0ab80d9028a004c0918618828b2e4c1d98b968053097c09a855d0b4e30146ba855f0a2e02742348d630ab2163c2c58145007e079c0144157852e036458740478b4e11540e58bb5076a036401f81bb13660b6c023815701ee11ea0abc4891736074c5bf414583522ed209fc3771b6104e62f28135826a0b444e7858b060d04d609381ff04be348412f8139008a10dc09a413984be10e409ac4f30267145c2d3412784be0f3c0908293052e04ec0f380450872169c17c84c70831048612f8a5e823f07ac2ee40d981b2145208ec313063626aa074c9890ac213d402f8cd31a4206bc25f84a90ace03a41e68ca680ef01dc4468c00821f119c1484083810608ec04340e9987a264407482f48207152436e40e78b36020469280e7027103f62b38091106503ee2ff8830819301e427380910aba182c44840bf8bf201e2059c091108606e42ad88408123181403c408d8a56173c2944055874a009e2ad802700f2192c01380790c1617842ad8027006a023419a82fd0646159c2b4856110ca215c41782d703e6169c2258463091612a402a82bf09e5015627688770ed206f201ac70700f1009e046855b0bc20c8c2b08027007200d41b3836904ba0b2c3418d31017633b41d581cf1b4e151a01ac55b004e00e404683350bc20c8c2b3856100b20154000803480ab031c50c8a6901c2060419f8108807309340d140278ab6192c046855b0bc20c8c2b385690ac2009c1b380b304ba0b2c69880bb194610ac6e440278ace17842b08027006b00e42e34027830a02342ad85e10646159c2b485610ae612a43f98c9b017e27246c081531b3a03d427684c7004e353c21f81950102059c01a83cd012213fc02a840b146902fe0c2804f056e09dc06488d1056a228c6aa82e711c502ce2548cd3058e34c413e85a70896182c2bc85f901f502362ad85690ac2023407884ae814f14c416782f2811b179c2ad81a301661c1c2ad81a30bc202cc191808d0c1608fa046c5e1011a15a42b38d81030a029c3bd8cca8167178419185670ad202ca053c55b0346178419185670ad2029c059c21b030a023413f8d810165029e2ad85e10646159c2b48185011a05243758c7d045a02fc1038bbc811b179c2ad808d0bc20c8c05380fd030a156c2b3856918fa052439884f50952068a053c55b0ad2158412e81a3014e1ac2046c1a30ad21584078808c814f297c698408d830a156c2f0832301fa029c11f8bbd040e12a404640a78bc20c8c053860b01fb09fc01840a78c1615a42b38d81021e178419180a70e3606140a6827f06f9029e6c0810f0692029c56a85f7037d03ee52b8a2b112600444f540f19a6202ec35840c9998a13fc3eb40c387ae08c2054c34b015100f601e8bbc81830f9c3e840bb826a09a205cc4650f9102ce0158cca80e713bc0c8851080b712a469085e70556171a029c2b700a6016c0cc807300b6066400185c700b606643f98052811330e463c408785ca37b450640838de605140a0889e80b70324029c185009d012e1e88435008900f658a8169174d00b63cc824e805700c40c2802b158215ec01684c70dba01fc073810300ce1bda015c03101ca0614597803d005616e403c805b0076343c0258b9f02421fcc5dd80830c3e075c0298b76810702ec0618af10dd62ee201dc0850075016e261846d00b602e461e85c680b711b468785c6806306145a880c700f2016c0c28d9301ca) (ReplayFast.packedGroup 6 0x7c410241038a12040c094423d80b20d0411e8361020604a45d3423d926e042c14d8079124207c41808c63165908ee301894683e7181449e41df8c0a17b44d64045808a1eb20e9c31b012103be206808583a601e2021c079037218140e98043036901de0c28bb0808708ec03c80430a62157c30280ef038615642f3808501f202cc03b836481df18142fc81948087024403c823b0abe024c0f881c30bf207cc0ca85e718ba0cd40df81bd030a077c34a868b03fe13ac021810b165a12b407780b283ff05440ff8b4e847701e4302874a845308a406341d38c0a18240e94237991e0bea0d9c1b70aee06ca075c0eb0c0a27ca0b3c603041104fe09f8a4f0bda059a09fc6050bf204fa11ac56b010508ce2cc808284630074010828280e30afc1408272800b0014038422d800a1fe20aec00502b90476002811c845300142094225800a0c52020c0050081088e002823c843b00144c94179800a05e2031c00500c5071e00281c6843700141e44219800a0eda10ac005133900260028008812700140494193800a064a107c0051b99083600283c2841300143cb4207800a1652102c00504dd080e002886683ff00146d041fd800a36620fdc005121d07de0028a8283e3001419741ef800a27920f6c00513a507ae00289ca83d3001446f41e7800a236a0edc0051159075e00288be83a7001444a41d1800a24020e7c0051515072e0028a76838b001443c41c3800a20ca0dfc005109906ee0028872836b001444841af800a239a0d2c005135d068e00289da834300144d54197800a2a1a0cac005112d063e0028962831700144f74175800a28720b8c00514d905be00288c882d3001447c4167800a29320b2c0051301058600288fc82bf00144c5415b800a28ba0acc00514e1055e00289e882ab00145324145800a261a09fc00514b104ee0028a9e827300145144133800a29f2097c005153104a600283328243001445a411f800a28e208bc00514a9045600288d481f700144e140eb800a27da074c0051275038600288a681a700144a540b7800a255a043c00511ed0216002888a81070014274405d80f608243e84055800a065a029c46f050d01460298cc4809b24640028605123900e612f82bf04be03da013c005018e18142fc8902800f0554002c005000e193400380050646047c6228d63004e00e423387ba807300140038323139e30640f3804c800f061408f81510072014402a800706ea09342ad805d01f60014013856708da106c0d0849280ab00e4028805d000a0154233846d06e6171a02ec0050ab6001c2b4869f0f5e380a028c0050bbe009a01cc0510072047c2aa40518072156c003811f010e2d2a01cc039000a156c0038569023e009c4aa80510b0e020c5ab40518ad200140138955010a001401384cb0ab6001c2b4811f06ee0de41b88083169e2d340b8805d04fa191436584451176283450c87270336310c50140398ab615a4003811f0106001455a8051007207ec5a3828f05120db201cc0510ad2047c01c805d0c16031c490837101c1017601c8005004e132c17e855b0ad2001c08f8083127e248c1b887570596023c084844b0e4500e62ad8569007101462ad8569000e047c0418377169d00e63c98654800b001c02f8039000a001c0c2856900ba02dc34f832918be014205bc0eb022d01460288039000a001c0c2855b0ad2013c65d80b70242374a02ec039023e0172028c039023e017410685690ab6091c0028007030a047c62f832900aa06b440140398072047c0a88051014f0bb42f340518ad2156c01c811f000e054402f8c5f048e00140c286810bce17842b387bb035a11842e388350252374c221831317ad00e608f800700be13d40a8805101d1001600381850ab615a408f80a7000a04bc1948151171a020c5a74005823e00e427a85e7000a15a41af843b022900e61a68214800b00e466980070072029c09980d30ad201f40c2855b023e13d427985c71936171400085670ac200fc6c08357083a177c16e8381000904ce2b481158ace0282053c5690ace361201cc55b022a001c2ad8609007100d662e8076800f06e400385690ab620ba003c0a7006a001c13d8042800f001c2ad8132800f00d409c80b3040612a42e1852d000d00d62ad80348273029c021822900f104d62548d30826701e4053860b10e1001e03c80070dc209e2093c6ab0da2285c1d8800c814f11f40538335023e354a07dc56918f5029e05385e7024d029e05f80a7023e01e42ad80fa814f029c093855b026601e40de81470c16215a099c13d06be06f432680b30ab601e42b4860b0c9620bc425820f000d029e0998135014e132c02a40a780f211f42b4836106be156c0c281bd0c1a091c0538b290c16042c0844135826601e4266856710d104ce099844d09721b5464380790ad2182c2ad8cf28267113425c86d50ca606e4093835f037a041c2ad884a824f11f40934117822e312a093c11f09e9049619d867e824709f42e341218c1605b208fc7311bd2047c26384c31a460e9201dc03b0cb6332a08fc4e3004d038e1a187c3068e08da06bc34113b903360c2859e80ef179c1df825d059634c407180ff08ca0d6414a4057861e0d3c0fa84d71815001e06b80070ab6182c2b08a20800f156c2b3831104e2001c2b08724800f048462f805709de07dc1238185000e)))) (q (q (ReplayFast.packedGroup 6 0xc3058003047200642f3835f042e01540d1802100ae091c063818500b205c408582d91651015e136835f0346031c19a8d8d05f2068402c82fd058605c41bd8687095901563018002804308642f380c700320d7c19a82170006068c01081a10586015c02a80dd01aa07e40658113196901562f3833506be015c02a81910855015e0d181a10586094c2b88197022a14bc03a81f70aca034a02ac5e7018e0d7c10b80550342031c10b85a704d60bac05e852917b214b429e81f70dc2034c0d58bff00c2033c09b40558b4a100c1c1853b0b8e10ec09b8061015e022462840218bce0d7c0638019042e1b746c68773048e016412f81a302e2042c59282bf0396050c03c40198006182c2f380c7000608e400c86dd098e112c07a82ed027a0d7c10b8185029e016403c807f0042132c106816b0ad6091a010c6030346072c0b883a3097100662f382ed06be000c0dc81850032180c30581a300b2047463184e502e1001e05c85c68007001c1148003004208642f3805706be042405b8189085601cc26780550216061459b4073804208a400180070432179c02b835f021202dc0c48a69020a01e202bc057044a286202bc2190452008400180571a4209440c484cb19f1015e11480030042015c08480c90115015e003822905be00840018c5d00e6015c02141058286041c67882ae81df03bc10c40478676011a073c5c101cd018e031822c816f05b4114408d984a23c203ac5b508fd00860ad82290042001c15f807505e2179a03ac16d1aa900860018d070042000c693800307aa01d40c080428043056c27580211a16000a03ac00300ea1b62045cd27000501d600181091a32000c0e98339008618142768c5d018e29744be8387143100862f68003800e000c62f8021036a01d40e38133028a0584681808a800706d409c830300ea00840b0818503fe000c25481c1002901d603a816f0275022e277815480eb13ac010c15f02b20554046813b0b6201d4045813d0042055c0b0834706b612840a2871f0e42067c1ae85090ca21a8c09782fd02fa05ec22380a3020a06c415e822f0582060a046c07500421a040ab407582720554045802102ae05640b0833b036a36740468145025601d405b812f027616cc2ba84a1088e073438e81b1034a32240a487368117022c0e7408d86060e1a045c16f027600840ab8159024a04cc045812f011a06940af815518de045c0b08c3302361acc09c8c0f067605a2046c1250266008419f8156811708640b7813b024a04cc276808b0119046e1af816d065502360aa816f027600840ab816118ba1a040a2813904460e1c0da408b82de04ec09281330042055c0b083bf0116370422f814503fa04e40fa815f02aa0234052857d0362087c08d867482bf05bc09d812509da04ca092c16f0276086401081570d0204e40af842b024a069412e83bf1a620b2c15d84650b5e34746518211171104960b7813b0042055c340813902b211340b084b50249057e0ac844d02c200840ab84b50856057c0d2812584aa0bfc09281c70369057e62e825d077e34c416582bb08ca07720a4c25d077e0b2c225839f057504ae010815702b20e641cd8187025d046e60783a9036902de0108c5d02ad00860b08159053605bc09d81cf0216058c62f814506aa00840aa80a502fe193c33c86b71a8233fc05b856b022d008614d816f0276073c0ac816318be05141aa810b0b6e13b40b6813302be008408d849f18d21b1432981651821046e0e78185166e13f459a4021825a046c095802102921054315415f82de04ec14d815902c613b40998c5f043205b40a2810b025e06dc0af842b039e05cc59f856b099a045a0b9c24703f62ca459d8ce5039105be2fc81ce82d30c240da4165828606d20b1c16102b2042409c81810369057e2d18ceb0b89056e36c81328243182c02c4115832e32140d140f181e217e42fb834702c503c61f485e7000e009c19d8345068204542af812102b603c40c5412187d2179c0038027068a04542af83410676181450f89dd01e314240788128822b260c302815e81fb182c0d140f980e6182c0b240f193da156407840e18d3e010a06fc4ff177101ce0398144810f000410340738c0a25f202ac60502b10046008801902c1004602a801101c205bc2ac803518ba021c09081db01f203f2008c0df035e01cc0f4844d01c205bc0eb855d00220452039c17303a211441518072820706240d6807281c3156462f8681010e076c0eb80e102420b0c129841f01f9038662f81db037a037c0d7855d0dba157c08a844b07be038206fc55d037a13ac0f48115018e040c0c281b302d205e427680de83670c740624179894614b430485c303a1040e24f8179022a031c27680df0842140c36d867d183603f62af80e0802300440de40df818e18140f34023804617b44a6403183e21b74094402387aa074c01180d90c0a00c449b85590cd616a42cb80df01fa24aa06cc60500b100c6302823a804707cc302810303a608dc01181f106ca0812011c2370206074c27680c712160d1402c89370e8206140268931036602944a280d9004600c41138b2c846f040c11e826506be13b448580c7030a24c411b8610847b074c08180431216031c4908ddb02821a6432884ed184224c2102c90b018e06141a28ba68207074c0638185047a01341b181031242) (q (ReplayFast.packedGroup 6 0x1ec34f803309e9000610380190016008c01284c309da00040c280d301c1009600c8015004a06340c28803010608cc04a8048804b00941184023840e0064011400b840e00640058023830a0172005c207008a06340418019002a002c1f98ca708ee31c4149802305a2170c02584f2801701140238d21040e006400a8293008614cc2f38011030a0d940a884f300161d84055802c808f081c0228083031a0ffc6534045840e0114000c0010986061426a404592aa0332021c043008a011c68e80150d02015c02d818500621f4403f80591a4a044202cc05b057d015e0238045008634746a38014808f015c0f8805b057e348402c404580ae0114094804700ae0114094828b03e20a3c06182b90795011602180bb008a016e132825d002901160c2805f008a0dac02d405f830a0afc0a88d7500b724cc3698467006d015e021805700b60054698808700e9016e340820700e901666a9835f09e9015e09a89330029013600c8206808f1fcc69840438f2603e2005c011000a019415b800a8083081c000c0010242002201ac1230b4d0006004800100320054077803519c201c41a9403598de13b400480350c0602f201ac009085a109c300811e8063130c07b402198c60fba002c0910062008401a81290122070c08c81b900120714002807700e6080a010c1b9001200140488041037601cc0c98011030a008414d810b0c1a2cda020c0410e8e3482020c2df008500d60dc8074806302fc0ca402f85e2348427a8019000500a609487d0803700540c2801b02522e72010c0ef0042180c010802f01fa0086010800909e600a401880410822040a018c0210012036427940298042002427980d90062008400484f3002200240f6814703460b7c01a84a919a600a40a881850192066a01ac2df002900c6010800900b613ca010c02100621a0401a801480630084017c019002a0b2c1df84030b8d0086010860301fa008600485e700e613bc03a804d005e07ac0d180fb03da00843558089008e1b44110866d031e0eec0df402f80c200bc2778073001200c2010c4ef00e6179c00481eb034603ec0f681ef0042049c19b8361031d011e03c80af082a0152018c1d30b5218144df89c70b2e2732010c047004201cc023803100c200bc00881470bce0cd42d480570dca023426789be80af0b7c14f404789de01cc00883dd008e015c0f54047808e004202bc171015201d407440318bce00440a383350042068c305807301f61aac36a8c87138201d40264021889a00440a385e7066a095c69c86890d7e19941e08cfc801f01cc6c0400980c2061400884ed09d6003c229801500b2008401880570bce10ac2e38c5f001210ec03a80b500c61d82018c18500ae003c00a8059004204b46378185002213b401884530bce317c004807500c6043c3b080a3016a0b1421d82750165016600780150482179a018c00f0062005405c805708a60e2202bc0c5010900c6098800f88a61b7402f800f1aaa010c018846d00b100c636e80430b4e09840c280c50b8a01d438280310531003e0c284530dba015c2d3826300be04040218a230a3e03142e2800f01aa037406d405780ae114c261847880bf015c22985a70dba023c140847908ee130c0c284eb01c20274058841b00a9015e22985a704c20efc36e8073033a13ac02b8d5508e211ac021801100b2023c0c280c501c2026c0578099075e034415b822b06c901662e380f880af114c03986dd03aa114c03986dd00ae007c1cb804318ce3304062405788a6169c13186dd029901166988014807f03cc2d340238b4a01b4022401b8036017c042401b830a0c843c98012802b061400a801b02a2010c011857b09860172011c01b02a2010c00a859f0046006c00a8c3d00ae022c01f4057803605442618c3f00ce01bc311805707ea0e72011c01b0086086c00a8151098630fc03686231b3a054c0f18059034e0294021821b002a080401140a580ce01b452580d5060e03ba02cc06f0ad615941cb839c8067020c2008c70803700540c28223008600440528b4f028200cc02c869f131e11b43b08bd7015a006c64e40598022010c0c28223169e0504052803300be0adc02c8761174e059c07f812d01622f5a052c1850446010c008819900f6263c15b876080b300445a78177056e2bba019c175020e01641078105008600440758a09132a28042f384ed13f200540c28167006626d462e824b014a2bbc647858500e60b12019c0110586042c5ce8033165903ae021805f002a0614075801100860c04261805d187a188c2e340eb8022010c0a0820f02a203aa083c1d90086077c2f68207020e321c38b831f00e6293a083cc1500210416021821b096a05440088043028603ae00a8185169d009e03d8213009d0036006856b01d500461ea8011004d03b610e860509f100662bf8018800703b400141038206000a01ac035000503e62068002805300a400140138026000a016c57f0059026604c8002816302c400140dd8b16000a06ac58d0005034e2bf8590818b031400140cb870a000a064c10d000502f62bf8214816f15fc1fb400f801e000a057c4290005022e2c78002811332cc00140798a72000a03ac55f000501ce2ae800280c3156400140578afe112202ac593000500662f3801906c20152011c02301a50156001860301f100861af854c8033) (ReplayFast.packedGroup 4 0x4427a8d2500e60acc00b820d01020a1a001c00b0986000a006c0110086025c15980208017000403a8019001a002c000812903e2061402780390046002404140198002010c00681f104ee032c068806100d201ac094825f0016008c04f801f003a0e5c0d4815d00320a52011c00100e500660738054801b002c0068001004e01f400880191a26002c021807b01261d840968773046600940114019803200b4005807b00fa0044031840500461d82016c001004f033c0654019801600360c2869e80070004001400b8016119c0008185018a11b42e385a7050206b2005c00100e6002c6aa820c8017010c0728011030a0142000c793040e00340058001003215cc00a81850b8e07c41458026801b000410380190ae600340f884c10469008e02180a100ce381a006c019006a0052005c00b0bc6081a005c2070032002c27581508017081c301813d00020bf4021801903e203d4008818518c6288c3058171034605d400585b702160aa459781b106ca082c115400b8086035c00c82f706760032000c04d0002002c0c280150502008c2d38a5f057e119c0f0816703ca031a011c60306060822005c353040d00060c280010016130c01140018016000403d869f08a602dc0208432804b138403d400b830a0134000815100f6002c01280928017))) (q (ReplayFast.packedGroup 3 0x4a006c00d001600040048150801b0614001c04300060d9c001800b001a15ec0218151002a338426380e300762b02006c003001605440218ce1098e0034071803d007e332a006c04306ce000e000807507960004005800305da004c0068c3d000d0036001800b05e20cd40008031001e0302001c00307960624008800d0016000427a8073029601d404f8028802300341e5800b0002188c61e8cd3006e01d4094400d8006002c000801305fa27b412f80110086031400b845918c601cc6c0801900a60034078813f09b600aa00cc00b000201cc6c080c50dd6006402180f11996037c015401981e22ef200bc0010016) (q (ReplayFast.packedGroup 1 0x10c16a80ed003500060068185001e000c00080090016179c19a87bb005e03d435380c11322001a008c00100e9003e0c28003001a06140058001014e) (ReplayFast.packedGroup 0 0x5001e00440318001001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22072 : (runProg 6 (evenMask 217) (s22072,get4 s22072 0) p22072).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6075 := (m.poolC false [6, 34] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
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
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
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
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h16 h32 h64 h78 h79 h96 h106 h111 h112 h118 h122 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u42 := (R u106 Z2136 106)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u118 (R u117 Z2737 117) 118)
  have u113 := (R u118 (R u117 Z2738 117) 118)
  have u125 := (R u118 (R u117 Z2739 117) 118)
  have u101 := (R u118 (R u117 Z2740 117) 118)
  have u85 := (R u118 (R u117 Z2741 117) 118)
  have u54 := (R u118 Z2753 118)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s22072 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4711,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1098 u54 54),(R Z5552 u112 112),(R Z1098 u54 54),(R Z1098 u54 54)⟩,Z1968,(R u64 Z3278 64)⟩,⟨⟨(R u65 Z212 65),(R (R Z4885 u78 78) u112 112),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1317,(R Z5840 u112 112),Z1317,Z1317⟩,(R Z2210 u47 47),Z3563⟩,⟨⟨(R u106 Z482 106),(R Z5054 u79 79),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u32 Z1502 32),Z7023,(R u32 Z1502 32),(R u32 Z1502 32)⟩,(R u64 Z2471 64),Z3835⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z5296 u112 112),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u65 Z1689 65),(R Z7413 u16 16),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u64 Z2867 64),Z4234⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4749 u78 78) u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1160,Z5573,Z1160,Z1160⟩,Z2032,Z3359⟩,⟨⟨(R Z280 u78 78),(R (R Z4914 u79 79) u112 112),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1349,Z5872,Z1349,Z1349⟩,Z2248,Z3615⟩,⟨⟨(R u4 Z554 4),(R Z5108 u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1531,Z7114,Z1531,Z1531⟩,Z2635,Z3886⟩,⟨⟨Z888,(R Z5390 u112 112),Z888,Z888⟩,⟨Z1805,(R Z7438 u16 16),Z1805,Z1805⟩,(R u57 Z2928 57),Z4314⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4795 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1212,(R Z5680 u112 112),Z1212,Z1212⟩,(R Z2078 u112 112),Z3425⟩,⟨⟨(R u4 Z346 4),(R Z4965 u79 79),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1394,(R Z6784 u16 16),Z1394,Z1394⟩,(R u111 Z2322 111),Z3719⟩,⟨⟨Z602,Z5170,Z602,Z602⟩,⟨(R u32 Z1559 32),Z7248,(R u32 Z1559 32),(R u32 Z1559 32)⟩,Z2707,(R Z4046 u78 78)⟩,⟨⟨Z961,Z5450,Z961,Z961⟩,⟨(R u4 Z1838 4),(R Z7461 u16 16),(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z3098,Z4416⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4841 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u121 Z1270 121),(R Z5736 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u106 Z2163 106),Z3500⟩,⟨⟨(R u1 Z392 1),(R (R Z5029 u79 79) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1469,(R Z6902 u16 16),Z1469,Z1469⟩,(R u106 Z2379 106),Z3778⟩,⟨⟨Z661,Z5218,Z661,Z661⟩,⟨Z1594,Z7339,Z1594,Z1594⟩,(R u118 (R u117 Z2784 117) 118),Z4130⟩,⟨⟨(R u68 Z1004 68),Z5497,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1924,Z7525,Z1924,Z1924⟩,(R (R (R Z3207 u122 122) u125 125) u128 128),(R Z4656 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4722,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1116,(R Z5559 u112 112),Z1116,Z1116⟩,Z1977,(R u64 (R u32 Z3283 32) 64)⟩,⟨⟨Z248,(R Z4890 u78 78),Z248,Z248⟩,⟨Z1325,(R Z5847 u112 112),Z1325,Z1325⟩,(R u111 Z2216 111),Z3574⟩,⟨⟨Z506,Z5065,Z506,Z506⟩,⟨Z1506,Z7059,Z1506,Z1506⟩,Z2560,Z3866⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),Z5309,(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨Z1715,(R Z7421 u16 16),Z1715,Z1715⟩,(R Z2882 u54 54),Z4248⟩⟩,⟨⟨⟨Z35,(R Z4756 u78 78),Z35,Z35⟩,⟨(R (R Z1177 u85 85) u119 119),Z5582,(R (R Z1177 u85 85) u119 119),(R (R Z1177 u85 85) u119 119)⟩,Z2039,Z3376⟩,⟨⟨Z304,(R (R Z4930 u79 79) u112 112),Z304,Z304⟩,⟨Z1367,Z6471,Z1367,Z1367⟩,(R u106 Z2271 106),Z3641⟩,⟨⟨(R u68 Z574 68),Z5127,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z7190 u16 16),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,(R (R (R Z2661 u113 113) u119 119) u123 123),(R Z3994 u78 78)⟩,⟨⟨Z913,(R Z5400 u112 112),Z913,Z913⟩,⟨Z1815,(R Z7445 u16 16),Z1815,Z1815⟩,(R u57 Z2951 57),Z4346⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4806 u78 78) u112 112),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1231,(R Z5689 u112 112),Z1231,Z1231⟩,(R Z2082 u112 112),Z3458⟩,⟨⟨(R u68 Z365 68),(R Z4977 u79 79),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u32 Z1413 32),(R Z6788 u16 16),(R u32 Z1413 32),(R u32 Z1413 32)⟩,(R (R Z2346 u101 101) u125 125),Z3729⟩,⟨⟨Z644,(R Z5175 u112 112),Z644,Z644⟩,⟨Z1564,(R Z7294 u16 16),Z1564,Z1564⟩,Z2716,(R Z4066 u79 79)⟩,⟨⟨Z968,Z5477,Z968,Z968⟩,⟨(R u68 Z1854 68),(R Z7470 u16 16),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R (R Z3102 u122 122) u123 123),Z4498⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4848 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 Z1277 121),(R Z5798 u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u106 Z2171 106),Z3528⟩,⟨⟨(R u65 Z421 65),(R Z5035 u79 79),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1473,(R Z6933 u16 16),Z1473,Z1473⟩,(R (R Z2398 u78 78) u112 112),Z3789⟩,⟨⟨Z671,Z5233,Z671,Z671⟩,⟨(R (R Z1603 u79 79) u96 96),Z7366,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,(R u118 (R u117 Z2788 117) 118),Z4170⟩,⟨⟨(R u68 Z1012 68),Z5504,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1942,Z7644,Z1942,Z1942⟩,(R u64 Z3265 64),(R Z4666 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4733 u78 78) u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u118 Z1120 118),Z5564,(R u118 Z1120 118),(R u118 Z1120 118)⟩,(R Z2002 u47 47),Z3331⟩,⟨⟨Z254,(R Z4899 u78 78),Z254,Z254⟩,⟨(R Z1336 u122 122),(R Z5851 u112 112),(R Z1336 u122 122),(R Z1336 u122 122)⟩,(R u111 Z2222 111),Z3589⟩,⟨⟨Z529,Z5072,Z529,Z529⟩,⟨(R u32 Z1511 32),(R Z7071 u16 16),(R u32 Z1511 32),(R u32 Z1511 32)⟩,(R u118 Z2598 118),Z3875⟩,⟨⟨(R u65 Z840 65),Z5323,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1735,(R Z7426 u16 16),Z1735,Z1735⟩,Z2904,Z4260⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4765 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R Z1181 u85 85) u119 119),Z5654,(R (R Z1181 u85 85) u119 119),(R (R Z1181 u85 85) u119 119)⟩,Z2052,Z3385⟩,⟨⟨(R Z329 u79 79),(R (R Z4945 u79 79) u112 112),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1373,(R Z6749 u16 16),Z1373,Z1373⟩,(R u106 Z2284 106),Z3680⟩,⟨⟨(R u68 Z583 68),(R Z5141 u112 112),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1551 u78 78),(R Z7194 u16 16),(R Z1551 u78 78),(R Z1551 u78 78)⟩,Z2669,(R (R Z4022 u78 78) u112 112)⟩,⟨⟨Z917,Z5414,Z917,Z917⟩,⟨(R u4 Z1825 4),(R Z7449 u16 16),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u57 Z3011 57),Z4364⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4814 u78 78),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1235,Z5694,Z1235,Z1235⟩,(R u121 (R u106 Z2112 106) 121),Z3465⟩,⟨⟨(R u68 Z372 68),(R Z4998 u79 79),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1436,Z6800,Z1436,Z1436⟩,Z2352,Z3738⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z5181,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1568,(R Z7298 u16 16),Z1568,Z1568⟩,(R u53 Z2731 53),(R (R Z4094 u79 79) u112 112)⟩,⟨⟨(R u4 Z978 4),Z5485,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1863 68),(R Z7479 u16 16),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u57 (R u53 Z3122 53) 57),(R Z4594 u112 112)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4872 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1288,Z5812,Z1288,Z1288⟩,(R u106 Z2180 106),Z3534⟩,⟨⟨(R u65 Z428 65),(R (R Z5039 u79 79) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1485,(R Z6937 u16 16),Z1485,Z1485⟩,(R (R u111 Z2448 111) u112 112),Z3803⟩,⟨⟨(R Z676 u16 16),Z5254,(R Z676 u16 16),(R Z676 u16 16)⟩,⟨(R u64 (R u32 Z1615 32) 64),(R Z7399 u16 16),(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,(R u53 Z2810 53),Z4182⟩,⟨⟨(R u53 Z1027 53),Z5521,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1950 u54 54),Z7674,(R Z1950 u54 54),(R Z1950 u54 54)⟩,(R u64 Z3270 64),Z4674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4739 u78 78) u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1135,(R Z5568 u112 112),Z1135,Z1135⟩,(R u111 Z2012 111),Z3351⟩,⟨⟨(R Z275 u78 78),(R Z4904 u79 79),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R Z1340 u122 122),Z5864,(R Z1340 u122 122),(R Z1340 u122 122)⟩,Z2230,Z3595⟩,⟨⟨(R Z544 u79 79),(R Z5095 u112 112),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u32 Z1515 32),(R Z7076 u16 16),(R u32 Z1515 32),(R u32 Z1515 32)⟩,(R (R Z2610 u113 113) u122 122),Z3881⟩,⟨⟨Z864,Z5352,Z864,Z864⟩,⟨Z1765,(R Z7430 u16 16),Z1765,Z1765⟩,(R u57 Z2918 57),Z4302⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4780 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u32 Z1191 32),Z5661,(R u32 Z1191 32),(R u32 Z1191 32)⟩,Z2066,Z3417⟩,⟨⟨Z334,(R (R Z4959 u79 79) u112 112),Z334,Z334⟩,⟨(R Z1390 u123 123),(R Z6780 u16 16),(R Z1390 u123 123),(R Z1390 u123 123)⟩,(R Z2318 u47 47),Z3686⟩,⟨⟨(R u68 Z590 68),Z5161,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1555 32),(R Z7200 u16 16),(R u32 Z1555 32),(R u32 Z1555 32)⟩,Z2697,(R Z4036 u78 78)⟩,⟨⟨Z938,Z5429,Z938,Z938⟩,⟨(R u4 Z1833 4),(R Z7455 u16 16),(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z3052,(R Z4396 u112 112)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4823 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u57 Z1250 57),Z5707,(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R u121 Z2121 121),Z3493⟩,⟨⟨(R u68 Z379 68),(R Z5008 u79 79),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1444,Z6823,Z1444,Z1444⟩,Z2362,Z3758⟩,⟨⟨Z657,Z5189,Z657,Z657⟩,⟨Z1572,(R Z7302 u16 16),Z1572,Z1572⟩,(R u118 (R u117 Z2780 117) 118),(R Z4114 u79 79)⟩,⟨⟨(R u4 Z986 4),(R Z5491 u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1883 53),Z7502,(R u53 Z1883 53),(R u53 Z1883 53)⟩,(R u64 Z3171 64),Z4646⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4881 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1305,Z5824,Z1305,Z1305⟩,(R (R u106 Z2187 106) u122 122),Z3540⟩,⟨⟨Z461,(R Z5049 u79 79),Z461,Z461⟩,⟨(R (R Z1498 u85 85) u125 125),(R Z6941 u16 16),(R (R Z1498 u85 85) u125 125),(R (R Z1498 u85 85) u125 125)⟩,(R (R u111 (R Z2452 u79 79) 111) u112 112),Z3823⟩,⟨⟨Z722,Z5290,Z722,Z722⟩,⟨(R u64 (R u32 Z1624 32) 64),(R Z7405 u16 16),(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,(R u53 Z2820 53),Z4206⟩,⟨⟨Z1087,(R Z5535 u112 112),Z1087,Z1087⟩,⟨(R u118 Z1964 118),Z7818,(R u118 Z1964 118),(R u118 Z1964 118)⟩,(R u64 (R u32 Z3274 32) 64),Z4694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4714,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1100 u54 54),Z5555,(R Z1100 u54 54),(R Z1100 u54 54)⟩,(R u118 Z1969 118),(R u64 (R u32 Z3279 32) 64)⟩,⟨⟨(R (R Z225 u85 85) u101 101),(R (R Z4886 u78 78) u112 112),(R (R Z225 u85 85) u101 101),(R (R Z225 u85 85) u101 101)⟩,⟨Z1319,(R Z5841 u112 112),Z1319,Z1319⟩,(R Z2212 u47 47),Z3566⟩,⟨⟨(R Z487 u78 78),(R Z5056 u79 79),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u32 Z1503 32),(R Z7038 u16 16),(R u32 Z1503 32),(R u32 Z1503 32)⟩,(R (R Z2476 u16 16) u47 47),Z3837⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),(R Z5297 u112 112),(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨(R u65 Z1700 65),(R Z7414 u16 16),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u64 Z2876 64),Z4238⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4750 u78 78) u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1161,Z5577,Z1161,Z1161⟩,Z2033,Z3372⟩,⟨⟨Z281,(R Z4917 u79 79),Z281,Z281⟩,⟨Z1363,Z6075,Z1363,Z1363⟩,Z2249,Z3619⟩,⟨⟨(R u4 Z555 4),Z5111,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1533,(R Z7173 u16 16),Z1533,Z1533⟩,Z2639,(R Z3978 u78 78)⟩,⟨⟨Z890,Z5393,Z890,Z890⟩,⟨Z1808,(R Z7439 u16 16),Z1808,Z1808⟩,(R u57 Z2929 57),Z4338⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4797 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1224,Z5683,Z1224,Z1224⟩,Z2079,Z3427⟩,⟨⟨(R u4 Z347 4),(R (R Z4972 u79 79) u112 112),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u32 Z1395 32),(R Z6785 u16 16),(R u32 Z1395 32),(R u32 Z1395 32)⟩,(R u111 Z2325 111),Z3721⟩,⟨⟨Z603,(R Z5172 u112 112),Z603,Z603⟩,⟨(R u32 Z1560 32),Z7272,(R u32 Z1560 32),(R u32 Z1560 32)⟩,Z2709,(R Z4050 u79 79)⟩,⟨⟨Z964,Z5452,Z964,Z964⟩,⟨(R u68 Z1848 68),(R Z7462 u16 16),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R (R (R Z3099 u122 122) u123 123) u128 128),Z4418⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4842 u78 78) u112 112),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u121 Z1271 121),Z5747,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u106 Z2164 106),Z3501⟩,⟨⟨(R u1 Z398 1),(R Z5032 u79 79),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1470,Z6904,Z1470,Z1470⟩,(R u106 Z2380 106),Z3780⟩,⟨⟨Z662,Z5220,Z662,Z662⟩,⟨Z1597,Z7341,Z1597,Z1597⟩,(R u118 (R u117 Z2785 117) 118),Z4134⟩,⟨⟨(R u68 Z1006 68),Z5499,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1935,Z7574,Z1935,Z1935⟩,Z3211,(R Z4658 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4726,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u118 Z1117 118),Z5560,(R u118 Z1117 118),(R u118 Z1117 118)⟩,Z1984,(R u64 (R u32 Z3284 32) 64)⟩,⟨⟨Z249,(R Z4892 u78 78),Z249,Z249⟩,⟨Z1326,(R Z5848 u112 112),Z1326,Z1326⟩,Z2217,Z3575⟩,⟨⟨Z512,(R Z5066 u112 112),Z512,Z512⟩,⟨Z1508,(R Z7068 u16 16),Z1508,Z1508⟩,Z2576,Z3868⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),Z5312,(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1718,(R Z7423 u16 16),Z1718,Z1718⟩,(R u118 Z2897 118),Z4250⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4760 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R Z1178 u85 85) u119 119),Z5583,(R (R Z1178 u85 85) u119 119),(R (R Z1178 u85 85) u119 119)⟩,Z2042,Z3378⟩,⟨⟨Z317,(R Z4933 u79 79),Z317,Z317⟩,⟨Z1368,(R Z6716 u16 16),Z1368,Z1368⟩,(R u106 Z2272 106),Z3665⟩,⟨⟨(R u68 Z577 68),(R Z5131 u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1548 u96 96),(R Z7191 u16 16),(R Z1548 u96 96),(R Z1548 u96 96)⟩,(R (R (R Z2665 u113 113) u119 119) u123 123),(R Z4002 u78 78)⟩,⟨⟨Z914,(R Z5401 u112 112),Z914,Z914⟩,⟨Z1816,(R Z7446 u16 16),Z1816,Z1816⟩,(R u57 Z2953 57),Z4354⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4809 u78 78),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R Z1232 u96 96),(R Z5690 u112 112),(R Z1232 u96 96),(R Z1232 u96 96)⟩,Z2083,Z3462⟩,⟨⟨(R u68 Z366 68),(R Z4978 u79 79),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1424,(R Z6789 u16 16),Z1424,Z1424⟩,Z2348,Z3733⟩,⟨⟨Z645,(R Z5176 u112 112),Z645,Z645⟩,⟨Z1565,(R Z7295 u16 16),Z1565,Z1565⟩,Z2717,(R Z4074 u79 79)⟩,⟨⟨Z970,Z5479,Z970,Z970⟩,⟨(R u68 Z1857 68),(R Z7474 u16 16),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R (R Z3104 u122 122) u128 128),Z4506⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4852 u78 78) u112 112),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u121 Z1279 121),(R Z5799 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u106 Z2173 106),Z3530⟩,⟨⟨(R u65 Z422 65),(R (R Z5036 u79 79) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1474,(R Z6934 u16 16),Z1474,Z1474⟩,(R u111 Z2439 111),Z3791⟩,⟨⟨Z672,Z5234,Z672,Z672⟩,⟨(R u64 (R u32 Z1610 32) 64),Z7386,(R u64 (R u32 Z1610 32) 64),(R u64 (R u32 Z1610 32) 64)⟩,(R u118 (R u117 Z2789 117) 118),Z4174⟩,⟨⟨(R u68 Z1013 68),Z5505,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1945 u54 54),Z7646,(R Z1945 u54 54),(R Z1945 u54 54)⟩,(R u64 Z3267 64),(R Z4668 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4735 u78 78) u79 79),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u118 Z1122 118),Z5565,(R u118 Z1122 118),(R u118 Z1122 118)⟩,(R Z2003 u47 47),Z3337⟩,⟨⟨Z258,(R Z4900 u78 78),Z258,Z258⟩,⟨(R Z1337 u122 122),(R Z5852 u112 112),(R Z1337 u122 122),(R Z1337 u122 122)⟩,Z2224,Z3591⟩,⟨⟨(R Z540 u79 79),Z5074,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u32 Z1512 32),(R Z7072 u16 16),(R u32 Z1512 32),(R u32 Z1512 32)⟩,(R u118 Z2599 118),Z3877⟩,⟨⟨(R u65 Z845 65),Z5325,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u106 Z1743 106),(R Z7427 u16 16),(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R (R Z2910 u119 119) u128 128),Z4282⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4766 u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1182,Z5657,Z1182,Z1182⟩,Z2059,Z3412⟩,⟨⟨Z330,(R Z4949 u79 79),Z330,Z330⟩,⟨Z1378,Z6755,Z1378,Z1378⟩,(R Z2293 u112 112),Z3682⟩,⟨⟨(R u68 Z586 68),Z5144,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z7196 u16 16),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,Z2693,(R (R Z4024 u78 78) u112 112)⟩,⟨⟨Z924,Z5415,Z924,Z924⟩,⟨(R u4 Z1827 4),(R Z7451 u16 16),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u57 Z3013 57),Z4374⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4819 u78 78) u112 112),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u57 Z1239 57),Z5702,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u121 (R u106 Z2115 106) 121),Z3467⟩,⟨⟨(R u68 Z373 68),(R Z4999 u79 79),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1441 u96 96),Z6819,(R Z1441 u96 96),(R Z1441 u96 96)⟩,Z2356,Z3739⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z5185,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1569,(R Z7299 u16 16),Z1569,Z1569⟩,(R u53 Z2732 53),(R Z4106 u79 79)⟩,⟨⟨(R u4 Z980 4),Z5486,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1864 68),(R Z7481 u16 16),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u57 (R u53 Z3123 53) 57),Z4614⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4874 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1299,(R Z5819 u112 112),Z1299,Z1299⟩,(R (R u106 Z2183 106) u122 122),Z3536⟩,⟨⟨(R u65 Z430 65),(R (R Z5040 u79 79) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1495 u85 85) u125 125),(R Z6938 u16 16),(R (R Z1495 u85 85) u125 125),(R (R Z1495 u85 85) u125 125)⟩,(R (R u111 (R Z2449 u79 79) 111) u112 112),Z3806⟩,⟨⟨Z716,(R Z5261 u112 112),Z716,Z716⟩,⟨(R u32 Z1617 32),(R Z7400 u16 16),(R u32 Z1617 32),(R u32 Z1617 32)⟩,(R u53 Z2817 53),Z4186⟩,⟨⟨(R u53 Z1032 53),(R Z5525 u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1961,Z7683,Z1961,Z1961⟩,(R u64 (R u32 Z3271 32) 64),Z4678⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4744 u78 78) u79 79) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1151,(R Z5569 u112 112),Z1151,Z1151⟩,(R u111 Z2021 111),Z3352⟩,⟨⟨(R Z276 u78 78),(R Z4907 u79 79),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1341,Z5869,Z1341,Z1341⟩,(R u111 Z2233 111),Z3596⟩,⟨⟨(R Z545 u79 79),Z5098,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u32 Z1516 32),(R Z7077 u16 16),(R u32 Z1516 32),(R u32 Z1516 32)⟩,Z2613,Z3882⟩,⟨⟨Z882,(R Z5356 u112 112),Z882,Z882⟩,⟨Z1782,(R Z7432 u16 16),Z1782,Z1782⟩,(R u57 Z2921 57),Z4306⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4782 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u32 Z1197 32),(R Z5673 u112 112),(R u32 Z1197 32),(R u32 Z1197 32)⟩,Z2068,Z3418⟩,⟨⟨(R u4 Z335 4),(R Z4962 u79 79),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1391 u123 123),(R Z6781 u16 16),(R Z1391 u123 123),(R Z1391 u123 123)⟩,(R Z2319 u47 47),Z3688⟩,⟨⟨(R u68 Z592 68),Z5163,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1556 32),Z7215,(R u32 Z1556 32),(R u32 Z1556 32)⟩,Z2700,(R Z4038 u78 78)⟩,⟨⟨Z940,Z5430,Z940,Z940⟩,⟨(R u4 Z1834 4),(R Z7456 u16 16),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u64 Z3069 64),Z4406⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4824 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u57 Z1251 57),(R Z5732 u112 112),(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R u121 Z2123 121),Z3495⟩,⟨⟨Z384,(R Z5010 u79 79),Z384,Z384⟩,⟨(R Z1445 u96 96),Z6825,(R Z1445 u96 96),(R Z1445 u96 96)⟩,Z2363,Z3761⟩,⟨⟨Z658,Z5192,Z658,Z658⟩,⟨Z1573,(R Z7303 u16 16),Z1573,Z1573⟩,(R u118 (R u117 Z2781 117) 118),(R Z4116 u79 79)⟩,⟨⟨(R u4 Z987 4),(R Z5492 u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1885 53),Z7506,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u64 Z3174 64),(R Z4650 u112 112)⟩⟩,⟨⟨⟨(R u1 Z188 1),(R Z4882 u78 78),(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1310,Z5832,Z1310,Z1310⟩,(R (R u106 Z2188 106) u122 122),Z3542⟩,⟨⟨(R Z462 u42 42),(R Z5051 u79 79),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R (R Z1499 u85 85) u125 125),(R Z6942 u16 16),(R (R Z1499 u85 85) u125 125),(R (R Z1499 u85 85) u125 125)⟩,Z2465,Z3826⟩,⟨⟨(R (R Z728 u16 16) u47 47),(R Z5292 u112 112),(R (R Z728 u16 16) u47 47),(R (R Z728 u16 16) u47 47)⟩,⟨(R u32 (R Z1627 u16 16) 32),(R Z7407 u16 16),(R u32 (R Z1627 u16 16) 32),(R u32 (R Z1627 u16 16) 32)⟩,(R u53 Z2821 53),(R Z4226 u112 112)⟩,⟨⟨Z1088,Z5538,Z1088,Z1088⟩,⟨Z1965,Z7838,Z1965,Z1965⟩,(R u64 Z3275 64),Z4702⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4716,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1113,Z5556,Z1113,Z1113⟩,(R u118 Z1970 118),(R u64 (R u32 Z3280 32) 64)⟩,⟨⟨Z228,(R (R Z4887 u78 78) u112 112),Z228,Z228⟩,⟨Z1320,(R Z5843 u112 112),Z1320,Z1320⟩,(R Z2214 u47 47),Z3568⟩,⟨⟨Z493,Z5057,Z493,Z493⟩,⟨(R u32 Z1504 32),Z7044,(R u32 Z1504 32),(R u32 Z1504 32)⟩,(R u57 (R u53 Z2512 53) 57),Z3854⟩,⟨⟨(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),Z5307,(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112)⟩,⟨(R (R Z1706 u101 101) u113 113),(R Z7417 u16 16),(R (R Z1706 u101 101) u113 113),(R (R Z1706 u101 101) u113 113)⟩,(R u64 Z2877 64),Z4240⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4752 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1163,Z5579,Z1163,Z1163⟩,Z2035,Z3373⟩,⟨⟨Z301,(R Z4918 u79 79),Z301,Z301⟩,⟨Z1364,Z6077,Z1364,Z1364⟩,Z2267,Z3620⟩,⟨⟨(R u4 Z560 4),Z5112,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1535,Z7176,Z1535,Z1535⟩,Z2649,(R Z3982 u78 78)⟩,⟨⟨Z895,Z5394,Z895,Z895⟩,⟨Z1813,(R Z7440 u16 16),Z1813,Z1813⟩,(R u121 Z2944 121),(R Z4342 u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4799 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1229 u96 96),Z5685,(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R Z2080 u112 112),Z3451⟩,⟨⟨(R u4 Z353 4),(R Z4975 u79 79),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u32 Z1401 32),(R Z6786 u16 16),(R u32 Z1401 32),(R u32 Z1401 32)⟩,Z2328,Z3724⟩,⟨⟨Z609,(R Z5173 u112 112),Z609,Z609⟩,⟨(R u32 Z1561 32),Z7279,(R u32 Z1561 32),(R u32 Z1561 32)⟩,Z2710,(R Z4054 u79 79)⟩,⟨⟨Z966,Z5460,Z966,Z966⟩,⟨(R u68 Z1851 68),(R Z7464 u16 16),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R (R (R Z3100 u122 122) u123 123) u128 128),Z4478⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4845 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u121 Z1274 121),Z5748,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u106 Z2166 106),Z3503⟩,⟨⟨(R u65 Z415 65),(R Z5033 u79 79),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1471,Z6910,Z1471,Z1471⟩,Z2382,Z3786⟩,⟨⟨Z669,(R Z5228 u112 112),Z669,Z669⟩,⟨(R (R Z1600 u79 79) u96 96),Z7343,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,(R u118 (R u117 Z2786 117) 118),Z4142⟩,⟨⟨(R u68 Z1008 68),Z5501,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1937,Z7619,Z1937,Z1937⟩,(R Z3237 u47 47),(R Z4660 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4730,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u118 Z1118 118),Z5562,(R u118 Z1118 118),(R u118 Z1118 118)⟩,(R Z1998 u47 47),Z3317⟩,⟨⟨Z250,(R Z4894 u78 78),Z250,Z250⟩,⟨Z1328,(R Z5849 u112 112),Z1328,Z1328⟩,Z2219,Z3577⟩,⟨⟨Z514,Z5069,Z514,Z514⟩,⟨Z1509,(R Z7069 u16 16),Z1509,Z1509⟩,(R Z2581 u54 54),Z3873⟩,⟨⟨Z811,Z5319,Z811,Z811⟩,⟨Z1724,(R Z7424 u16 16),Z1724,Z1724⟩,(R u118 Z2898 118),Z4254⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4761 u78 78) u112 112),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R Z1179 u85 85) u119 119),Z5584,(R (R Z1179 u85 85) u119 119),(R (R Z1179 u85 85) u119 119)⟩,Z2044,Z3382⟩,⟨⟨Z323,(R Z4935 u79 79),Z323,Z323⟩,⟨Z1370,(R Z6733 u16 16),Z1370,Z1370⟩,Z2276,Z3671⟩,⟨⟨(R u68 Z580 68),Z5134,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z7192 u16 16),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,Z2666,(R Z4014 u78 78)⟩,⟨⟨Z915,(R Z5402 u112 112),Z915,Z915⟩,⟨Z1818,(R Z7447 u16 16),Z1818,Z1818⟩,(R u57 Z2955 57),Z4358⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z4811 u78 78),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R Z1233 u96 96),(R Z5691 u112 112),(R Z1233 u96 96),(R Z1233 u96 96)⟩,(R u57 Z2095 57),Z3463⟩,⟨⟨(R u68 Z367 68),(R Z4991 u79 79),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1429,(R Z6791 u16 16),Z1429,Z1429⟩,Z2350,Z3735⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z5177 u112 112),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1566,(R Z7296 u16 16),Z1566,Z1566⟩,Z2718,(R Z4086 u79 79)⟩,⟨⟨(R u4 Z973 4),(R Z5481 u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1860 68),(R Z7475 u16 16),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u57 (R u53 Z3110 53) 57),Z4510⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4855 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 Z1280 121),(R Z5800 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u106 Z2175 106),Z3531⟩,⟨⟨(R u65 Z424 65),(R (R Z5037 u79 79) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1476,(R Z6935 u16 16),Z1476,Z1476⟩,(R u111 Z2441 111),Z3792⟩,⟨⟨(R Z674 u16 16),Z5247,(R Z674 u16 16),(R Z674 u16 16)⟩,⟨(R u32 Z1611 32),Z7388,(R u32 Z1611 32),(R u32 Z1611 32)⟩,(R u118 Z2805 118),Z4176⟩,⟨⟨(R u68 Z1015 68),Z5506,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1948 u54 54),Z7661,(R Z1948 u54 54),(R Z1948 u54 54)⟩,(R u64 (R u32 Z3268 32) 64),(R Z4670 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4736 u78 78) u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1123 u85 85),(R Z5566 u112 112),(R Z1123 u85 85),(R Z1123 u85 85)⟩,(R u111 Z2008 111),Z3339⟩,⟨⟨Z264,(R Z4901 u78 78),Z264,Z264⟩,⟨(R Z1338 u122 122),Z5857,(R Z1338 u122 122),(R Z1338 u122 122)⟩,(R u111 Z2226 111),Z3593⟩,⟨⟨(R Z541 u79 79),Z5084,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u32 Z1513 32),(R Z7073 u16 16),(R u32 Z1513 32),(R u32 Z1513 32)⟩,Z2602,Z3878⟩,⟨⟨(R u65 Z851 65),(R Z5333 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u106 Z1755 106),(R Z7428 u16 16),(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u57 Z2914 57),(R Z4286 u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4767 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u32 Z1184 32),Z5659,(R u32 Z1184 32),(R u32 Z1184 32)⟩,Z2060,Z3413⟩,⟨⟨(R Z332 u79 79),(R Z4950 u79 79),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1379,(R Z6764 u16 16),Z1379,Z1379⟩,Z2295,Z3683⟩,⟨⟨(R u68 Z587 68),Z5146,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1553,(R Z7197 u16 16),Z1553,Z1553⟩,Z2694,(R Z4026 u78 78)⟩,⟨⟨Z930,(R Z5424 u112 112),Z930,Z930⟩,⟨(R u4 Z1828 4),(R Z7453 u16 16),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u57 Z3014 57),Z4386⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4820 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u57 Z1242 57),Z5703,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u121 (R u106 Z2117 106) 121),Z3488⟩,⟨⟨(R u68 Z377 68),(R Z5000 u79 79),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1442 u96 96),Z6820,(R Z1442 u96 96),(R Z1442 u96 96)⟩,Z2357,Z3741⟩,⟨⟨(R Z650 u78 78),Z5187,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1570,(R Z7300 u16 16),Z1570,Z1570⟩,(R u53 Z2735 53),(R Z4108 u79 79)⟩,⟨⟨(R u4 Z982 4),(R Z5488 u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1874 53),(R Z7484 u16 16),(R u53 Z1874 53),(R u53 Z1874 53)⟩,Z3158,Z4618⟩⟩,⟨⟨⟨Z175,(R (R Z4876 u78 78) u112 112),Z175,Z175⟩,⟨Z1300,(R Z5820 u112 112),Z1300,Z1300⟩,(R (R u106 Z2185 106) u122 122),Z3538⟩,⟨⟨(R u65 Z431 65),(R (R Z5041 u79 79) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1496 u125 125),(R Z6939 u16 16),(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R (R u111 (R Z2450 u79 79) 111) u112 112),Z3808⟩,⟨⟨Z717,(R Z5285 u112 112),Z717,Z717⟩,⟨(R u64 (R u32 Z1619 32) 64),(R Z7401 u16 16),(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,(R u53 Z2818 53),Z4194⟩,⟨⟨(R u53 Z1038 53),Z5528,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u118 Z1962 118),Z7692,(R u118 Z1962 118),(R u118 Z1962 118)⟩,(R u64 Z3272 64),Z4686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4747 u78 78) u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1153,(R Z5570 u112 112),Z1153,Z1153⟩,(R (R Z2026 u101 101) u119 119),Z3353⟩,⟨⟨Z277,(R Z4909 u79 79),Z277,Z277⟩,⟨Z1346,Z5870,Z1346,Z1346⟩,(R Z2239 u123 123),Z3613⟩,⟨⟨Z546,Z5100,Z546,Z546⟩,⟨Z1517,(R Z7078 u16 16),Z1517,Z1517⟩,Z2623,Z3883⟩,⟨⟨Z885,(R Z5366 u112 112),Z885,Z885⟩,⟨Z1799,(R Z7434 u16 16),Z1799,Z1799⟩,(R u57 Z2926 57),Z4308⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4785 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1205,Z5676,Z1205,Z1205⟩,Z2072,Z3420⟩,⟨⟨(R u4 Z340 4),(R Z4963 u79 79),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1392 u123 123),(R Z6782 u16 16),(R Z1392 u123 123),(R Z1392 u123 123)⟩,Z2320,Z3691⟩,⟨⟨Z599,(R Z5165 u112 112),Z599,Z599⟩,⟨(R u32 Z1557 32),Z7220,(R u32 Z1557 32),(R u32 Z1557 32)⟩,Z2701,(R Z4042 u78 78)⟩,⟨⟨Z941,Z5443,Z941,Z941⟩,⟨(R u4 Z1836 4),(R Z7457 u16 16),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u64 Z3070 64),Z4410⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4825 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u121 Z1265 121),(R Z5734 u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u121 Z2125 121),Z3496⟩,⟨⟨Z387,(R (R Z5022 u79 79) u112 112),Z387,Z387⟩,⟨(R Z1446 u96 96),Z6842,(R Z1446 u96 96),(R Z1446 u96 96)⟩,Z2364,Z3763⟩,⟨⟨Z659,Z5204,Z659,Z659⟩,⟨Z1590,(R Z7305 u16 16),Z1590,Z1590⟩,(R u118 (R u117 Z2782 117) 118),Z4122⟩,⟨⟨(R u68 Z999 68),(R Z5493 u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1887 53),Z7508,(R u53 Z1887 53),(R u53 Z1887 53)⟩,(R Z3183 u54 54),(R Z4652 u112 112)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4883 u78 78) u112 112),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1315,Z5833,Z1315,Z1315⟩,Z2189,Z3543⟩,⟨⟨(R Z464 u42 42),(R Z5052 u79 79),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1500,(R Z6944 u16 16),Z1500,Z1500⟩,(R u64 Z2466 64),Z3827⟩,⟨⟨(R (R Z729 u16 16) u47 47),(R Z5294 u112 112),(R (R Z729 u16 16) u47 47),(R (R Z729 u16 16) u47 47)⟩,⟨Z1659,(R Z7409 u16 16),Z1659,Z1659⟩,(R u53 Z2822 53),(R Z4228 u112 112)⟩,⟨⟨Z1090,Z5539,Z1090,Z1090⟩,(R u118 Z1966 118),(R u64 Z3276 64),Z4704⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4720,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1114,Z5557,Z1114,Z1114⟩,(R Z1972 u101 101),(R u64 (R u32 Z3282 32) 64)⟩,⟨⟨Z242,(R (R Z4888 u78 78) u112 112),Z242,Z242⟩,⟨Z1322,(R Z5845 u112 112),Z1322,Z1322⟩,(R Z2215 u47 47),Z3572⟩,⟨⟨Z500,Z5061,Z500,Z500⟩,⟨Z1505,(R Z7053 u16 16),Z1505,Z1505⟩,(R u57 (R u53 Z2518 53) 57),Z3861⟩,⟨⟨(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),Z5308,(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112)⟩,⟨Z1712,(R Z7419 u16 16),Z1712,Z1712⟩,(R u64 Z2879 64),Z4246⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4754 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1172,Z5581,Z1172,Z1172⟩,Z2038,Z3375⟩,⟨⟨Z302,(R Z4919 u79 79),Z302,Z302⟩,⟨Z1366,Z6469,Z1366,Z1366⟩,(R Z2268 u42 42),Z3635⟩,⟨⟨(R u4 Z561 4),Z5113,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1544,(R Z7189 u16 16),Z1544,Z1544⟩,(R (R (R Z2660 u113 113) u119 119) u123 123),(R Z3984 u78 78)⟩,⟨⟨Z911,(R Z5399 u112 112),Z911,Z911⟩,⟨Z1814,(R Z7444 u16 16),Z1814,Z1814⟩,(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125),(R Z4344 u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4801 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1230 u96 96),(R Z5687 u112 112),(R Z1230 u96 96),(R Z1230 u96 96)⟩,(R Z2081 u112 112),Z3456⟩,⟨⟨(R u68 Z361 68),(R Z4976 u79 79),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u32 Z1407 32),(R Z6787 u16 16),(R u32 Z1407 32),(R u32 Z1407 32)⟩,(R u111 Z2334 111),Z3726⟩,⟨⟨Z615,(R Z5174 u112 112),Z615,Z615⟩,⟨(R u32 Z1563 32),(R Z7293 u16 16),(R u32 Z1563 32),(R u32 Z1563 32)⟩,Z2715,(R Z4062 u79 79)⟩,⟨⟨Z967,(R Z5474 u112 112),Z967,Z967⟩,⟨(R u68 Z1853 68),(R Z7468 u16 16),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R (R (R Z3101 u122 122) u123 123) u128 128),(R Z4486 u112 112)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4847 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 Z1276 121),(R Z5789 u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u106 Z2169 106),Z3527⟩,⟨⟨(R u65 Z418 65),(R Z5034 u79 79),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1472,(R Z6917 u16 16),Z1472,Z1472⟩,(R u106 Z2391 106),Z3787⟩,⟨⟨Z670,Z5231,Z670,Z670⟩,⟨(R (R Z1602 u79 79) u96 96),Z7353,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,(R u118 (R u117 Z2787 117) 118),(R Z4162 u112 112)⟩,⟨⟨(R u68 Z1010 68),Z5503,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1939,Z7639,Z1939,Z1939⟩,(R (R (R (R Z3259 u119 119) u123 123) u125 125) u128 128),(R Z4662 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4732,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1119,Z5563,Z1119,Z1119⟩,(R Z2001 u47 47),Z3319⟩,⟨⟨Z251,(R Z4898 u78 78),Z251,Z251⟩,⟨Z1331,(R Z5850 u112 112),Z1331,Z1331⟩,(R u111 Z2220 111),Z3579⟩,⟨⟨Z517,Z5071,Z517,Z517⟩,⟨Z1510,(R Z7070 u16 16),Z1510,Z1510⟩,(R Z2582 u54 54),Z3874⟩,⟨⟨(R u1 Z814 1),(R Z5320 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1734 u42 42),(R Z7425 u16 16),(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u118 Z2901 118),Z4258⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4764 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1180 u119 119),Z5586,(R Z1180 u119 119),(R Z1180 u119 119)⟩,Z2047,Z3384⟩,⟨⟨(R Z328 u79 79),(R Z4937 u79 79),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1372,Z6740,Z1372,Z1372⟩,(R u106 Z2282 106),Z3675⟩,⟨⟨(R u68 Z581 68),Z5136,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z7193 u16 16),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,Z2667,(R Z4018 u78 78)⟩,⟨⟨Z916,Z5413,Z916,Z916⟩,⟨(R u4 Z1822 4),(R Z7448 u16 16),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u57 Z3003 57),Z4362⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4812 u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1234 u96 96),(R Z5692 u112 112),(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R u57 Z2099 57),Z3464⟩,⟨⟨(R u68 Z371 68),(R (R Z4995 u79 79) u112 112),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1435,Z6798,Z1435,Z1435⟩,Z2351,Z3737⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z5179,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1567,(R Z7297 u16 16),Z1567,Z1567⟩,(R u53 Z2728 53),(R Z4090 u79 79)⟩,⟨⟨(R u4 Z976 4),Z5484,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1862 68),(R Z7477 u16 16),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u57 (R u53 Z3116 53) 57),Z4590⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4869 u78 78) u112 112),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1282,Z5811,Z1282,Z1282⟩,(R u106 Z2177 106),Z3533⟩,⟨⟨(R u65 Z427 65),(R (R Z5038 u79 79) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1479,(R Z6936 u16 16),Z1479,Z1479⟩,(R u111 Z2444 111),Z3801⟩,⟨⟨(R Z675 u16 16),(R Z5251 u112 112),(R Z675 u16 16),(R Z675 u16 16)⟩,⟨(R u64 (R u32 Z1613 32) 64),(R Z7398 u16 16),(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,(R u53 Z2809 53),Z4178⟩,⟨⟨(R u68 Z1016 68),Z5508,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1949 u54 54),Z7663,(R Z1949 u54 54),(R Z1949 u54 54)⟩,(R u64 Z3269 64),(R Z4672 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4737 u78 78) u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1129,(R Z5567 u112 112),Z1129,Z1129⟩,Z2010,Z3341⟩,⟨⟨Z270,(R Z4903 u78 78),Z270,Z270⟩,⟨(R Z1339 u122 122),Z5863,(R Z1339 u122 122),(R Z1339 u122 122)⟩,(R u111 Z2228 111),Z3594⟩,⟨⟨Z543,Z5086,Z543,Z543⟩,⟨(R u32 Z1514 32),(R Z7075 u16 16),(R u32 Z1514 32),(R u32 Z1514 32)⟩,(R u118 Z2605 118),Z3879⟩,⟨⟨(R (R Z859 u85 85) u113 113),Z5338,(R (R Z859 u85 85) u113 113),(R (R Z859 u85 85) u113 113)⟩,⟨Z1761,(R Z7429 u16 16),Z1761,Z1761⟩,(R u57 Z2917 57),Z4298⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4777 u78 78) u112 112),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1186,Z5660,Z1186,Z1186⟩,Z2062,Z3415⟩,⟨⟨(R Z333 u79 79),(R Z4952 u79 79),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R Z1389 u123 123),Z6770,(R Z1389 u123 123),(R Z1389 u123 123)⟩,(R Z2316 u47 47),Z3684⟩,⟨⟨(R u68 Z589 68),(R Z5158 u112 112),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1554 32),(R Z7198 u16 16),(R u32 Z1554 32),(R u32 Z1554 32)⟩,Z2695,(R Z4034 u78 78)⟩,⟨⟨Z935,Z5427,Z935,Z935⟩,⟨(R u4 Z1831 4),(R Z7454 u16 16),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u57 Z3015 57),(R Z4394 u112 112)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4822 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u57 Z1248 57),Z5704,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u121 (R u106 Z2119 106) 121),Z3491⟩,⟨⟨(R u68 Z378 68),(R (R Z5005 u79 79) u112 112),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1443 u96 96),Z6821,(R Z1443 u96 96),(R Z1443 u96 96)⟩,Z2358,Z3756⟩,⟨⟨(R Z651 u79 79),Z5188,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1571,(R Z7301 u16 16),Z1571,Z1571⟩,(R (R u53 Z2736 53) u54 54),(R Z4110 u79 79)⟩,⟨⟨(R u4 Z984 4),(R Z5490 u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1879 53),Z7490,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u64 Z3170 64),Z4638⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4879 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1302,(R Z5821 u112 112),Z1302,Z1302⟩,(R (R u106 Z2186 106) u122 122),Z3539⟩,⟨⟨Z440,(R Z5045 u79 79),Z440,Z440⟩,⟨(R (R Z1497 u85 85) u125 125),(R Z6940 u16 16),(R (R Z1497 u85 85) u125 125),(R (R Z1497 u85 85) u125 125)⟩,(R (R u111 (R Z2451 u79 79) 111) u112 112),Z3809⟩,⟨⟨Z719,Z5288,Z719,Z719⟩,⟨(R u64 (R u32 Z1621 32) 64),(R Z7402 u16 16),(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,(R u53 Z2819 53),Z4198⟩,⟨⟨Z1076,Z5530,Z1076,Z1076⟩,⟨Z1963,Z7719,Z1963,Z1963⟩,(R u64 (R u32 Z3273 32) 64),Z4690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4748 u78 78) u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1155,(R Z5571 u112 112),Z1155,Z1155⟩,Z2030,Z3355⟩,⟨⟨(R Z279 u78 78),(R Z4913 u79 79),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1347,Z5871,Z1347,Z1347⟩,Z2242,Z3614⟩,⟨⟨(R u4 Z548 4),Z5107,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1519,(R Z7080 u16 16),Z1519,Z1519⟩,Z2634,Z3885⟩,⟨⟨Z887,Z5369,Z887,Z887⟩,⟨Z1803,(R Z7435 u16 16),Z1803,Z1803⟩,(R u57 Z2927 57),Z4310⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4792 u78 78) u112 112),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1211,Z5678,Z1211,Z1211⟩,(R Z2077 u112 112),Z3422⟩,⟨⟨(R u4 Z341 4),(R Z4964 u79 79),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1393 u123 123),(R Z6783 u16 16),(R Z1393 u123 123),(R Z1393 u123 123)⟩,(R Z2321 u47 47),Z3718⟩,⟨⟨Z600,Z5168,Z600,Z600⟩,⟨(R u32 Z1558 32),Z7223,(R u32 Z1558 32),(R u32 Z1558 32)⟩,Z2703,(R Z4044 u78 78)⟩,⟨⟨Z947,(R Z5447 u112 112),Z947,Z947⟩,⟨(R u4 Z1837 4),(R Z7459 u16 16),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u64 Z3071 64),Z4414⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4838 u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u121 Z1268 121),(R Z5735 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u121 Z2126 121),Z3498⟩,⟨⟨(R u1 Z389 1),(R Z5027 u79 79),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1447,(R Z6886 u16 16),Z1447,Z1447⟩,Z2368,Z3775⟩,⟨⟨Z660,(R Z5215 u112 112),Z660,Z660⟩,⟨Z1592,Z7337,Z1592,Z1592⟩,(R u118 (R u117 Z2783 117) 118),Z4124⟩,⟨⟨(R u68 Z1002 68),Z5495,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1893,Z7515,Z1893,Z1893⟩,(R u118 Z3204 118),(R Z4654 u112 112)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4884 u78 78) u112 112),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1316,Z5834,Z1316,Z1316⟩,Z2198,Z3550⟩,⟨⟨(R Z466 u42 42),(R Z5053 u79 79),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u32 Z1501 32),Z6976,(R u32 Z1501 32),(R u32 Z1501 32)⟩,(R u64 Z2468 64),Z3830⟩,⟨⟨(R (R Z730 u16 16) u47 47),(R Z5295 u112 112),(R (R Z730 u16 16) u47 47),(R (R Z730 u16 16) u47 47)⟩,⟨(R u1 Z1663 1),(R Z7411 u16 16),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2859,Z4230⟩,⟨⟨Z1093,Z5540,Z1093,Z1093⟩,(R u118 Z1967 118),(R u64 (R u32 Z3277 32) 64),Z4709⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22072 ok22072)
