import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s35468 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522875) (lf 7010510426915794632724) (lf 90117)) (node (lf 88521357615255) (lf 917532) (lf 127558114476112) (lf 88521357615255)) (node (lf 69823216705583) (lf 119860458373196) (lf 69823216705583) (lf 69823216705583)) (node (lf 1810649) (lf 1022413883442593828) (lf 1810649) (lf 1810649))) (node (node (lf 1384601) (lf 3473779) (lf 7969840199041750106134) (lf 1384601)) (node (lf 127005338443943) (lf 102265185058846) (lf 127005338443943) (lf 127005338443943)) (node (lf 98531217821735768226848774) (lf 102262635085882) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 892971) (lf 7674485122781442850828) (lf 892971) (lf 892971))) (node (node (lf 11879456911) (lf 981879285692973100) (lf 6936723457217891975200) (lf 11879456911)) (node (lf 103915460010125) (lf 11543363628) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898132620) (lf 125352782102606) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 111830139851395718072385586) (lf 7674692288364302270476) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5973155865) (lf 9060728910) (lf 7231916401692590342182) (lf 5973155865)) (node (lf 93091568025196665124454420) (lf 95665967972398) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9003002017000365523092) (lf 1022418280012775438) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3514795) (lf 990883187016384526) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335429) (lf 3260743) (lf 7231970434992514236436) (lf 1335429)) (node (lf 1318945) (lf 1026932871938015260) (lf 1318945) (lf 1318945)) (node (lf 12685090993) (lf 117661971955796) (lf 12685090993) (lf 12685090993)) (node (lf 1859779) (lf 1130506872374657072) (lf 1859779) (lf 1859779))) (node (node (lf 11476885643) (lf 3539325) (lf 7969714100451206758426) (lf 11476885643)) (node (lf 12416524455) (lf 837756400163045406) (lf 12416524455) (lf 12416524455)) (node (lf 5973352521) (lf 981886981804605498) (lf 5973352521) (lf 5973352521)) (node (lf 1859787) (lf 1044916486805815308) (lf 1859787) (lf 1859787))) (node (node (lf 12013707411) (lf 13691297868) (lf 1044931881311010848) (lf 12013707411)) (node (lf 97318524510351) (lf 918828890037256236) (lf 97318524510351) (lf 97318524510351)) (node (lf 62127843418129) (lf 981902374564741206) (lf 62127843418129) (lf 62127843418129)) (node (lf 9224480056518695862450) (lf 990910674673270796) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 50031738740763) (lf 125353386295396) (lf 7674674293757002055728) (lf 50031738740763)) (node (lf 9002839869819446395028) (lf 117659824472116) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 972895731106496662) (lf 1022431474555158548) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3293455) (lf 7674737325460087685134) (lf 3293455) (lf 3293455)))) (node (node (node (lf 565253) (lf 3342681) (lf 127558113984532) (lf 565253)) (node (lf 11476983971) (lf 117655261069340) (lf 11476983971) (lf 11476983971)) (node (lf 14161584323) (lf 14630649946) (lf 14161584323) (lf 14161584323)) (node (lf 9003074085041039229092) (lf 936852083230507068) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 918813498284261508) (lf 8926117916) (lf 7010591495007622332442) (lf 918813498284261508)) (node (lf 3959775243) (lf 86869740732446) (lf 3959775243) (lf 3959775243)) (node (lf 6107553867) (lf 112158642389068) (lf 6107553867) (lf 6107553867)) (node (lf 7315497005) (lf 7969687071156861091852) (lf 7315497005) (lf 7315497005))) (node (node (lf 99516071190675) (lf 983045) (lf 7674701306558673305632) (lf 99516071190675)) (node (lf 62125695688721) (lf 981879285223211052) (lf 62125695688721) (lf 62125695688721)) (node (lf 14295916691) (lf 119855224127578) (lf 14295916691) (lf 14295916691)) (node (lf 2023543) (lf 6124994650483552600078) (lf 2023543) (lf 2023543))) (node (node (lf 33537319477275) (lf 810742494416699420) (lf 990906279042613296) (lf 33537319477275)) (node (lf 32439015923739) (lf 98964368638004) (lf 32439015923739) (lf 32439015923739)) (node (lf 14564384921) (lf 720660609418657818) (lf 14564384921) (lf 14564384921)) (node (lf 3211553) (lf 5903651739295679725588) (lf 3211553) (lf 3211553)))) (node (node (node (lf 598033) (lf 3408231) (lf 990879889018322966) (lf 598033)) (node (lf 99517413531813) (lf 8486276979910565527582) (lf 99517413531813) (lf 99517413531813)) (node (lf 125908377182403) (lf 1015928) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805189808295) (lf 124809335324742) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 783705509597364358) (lf 963857190736281630) (lf 990900780007997466) (lf 783705509597364358)) (node (lf 26941055082509) (lf 981871588641816606) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082829) (lf 963886874261880910) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040911023) (lf 990882087370522636) (lf 16040911023) (lf 16040911023))) (node (node (lf 118208171532435) (lf 963882479369502796) (lf 990910676015448096) (lf 118208171532435)) (node (lf 11289668610479358230546) (lf 11677925422) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 119311307530389) (lf 1022420478901846028) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056411) (lf 6936696425724523053070) (lf 2056411) (lf 2056411))) (node (node (lf 18144022421519) (lf 963869282075574300) (lf 127558114312252) (lf 18144022421519)) (node (lf 33539064504349) (lf 98964503134260) (lf 33539064504349) (lf 33539064504349)) (node (lf 14832804045) (lf 1022413883174158368) (lf 14832804045) (lf 14832804045)) (node (lf 3522861) (lf 7231844334202947633172) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 155655) (lf 3350935) (lf 6936768486617095995412) (lf 155655)) (node (lf 105014166282391) (lf 918836583665713180) (lf 105014166282391) (lf 105014166282391)) (node (lf 12819325103) (lf 13691191372) (lf 12819325103) (lf 12819325103)) (node (lf 1810593) (lf 1022431475628900388) (lf 1810593) (lf 1810593))) (node (node (lf 1138699) (lf 3408249) (lf 990896381692985366) (lf 1138699)) (node (lf 1035920284480454790) (lf 117658348077086) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 127008023060679) (lf 954865383100809274) (lf 127008023060679) (lf 127008023060679)) (node (lf 811051) (lf 5682263784414951669772) (lf 811051) (lf 811051))) (node (node (lf 14026940557) (lf 954858787440328750) (lf 7674593220167616217120) (lf 14026940557)) (node (lf 6936768500368374268044) (lf 126455380754476) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436465227) (lf 8322482254) (lf 5436465227) (lf 5436465227)) (node (lf 2007251) (lf 7231979437793722482700) (lf 2007251) (lf 2007251))) (node (node (lf 14563877015) (lf 1026938371710943318) (lf 7305739406784581795878) (lf 14563877015)) (node (lf 103915996995733) (lf 963865985822670894) (lf 103915996995733) (lf 103915996995733)) (node (lf 5973401671) (lf 1022431474152505358) (lf 5973401671) (lf 5973401671)) (node (lf 3227913) (lf 7674638246268285353998) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597575) (lf 3457359) (lf 1044938477575569428) (lf 1597575)) (node (lf 1297054836638023696) (lf 117653516173340) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 1548465) (lf 14227996756) (lf 1548465) (lf 1548465)) (node (lf 13134604257418382426148) (lf 127558583975984) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 42333143932939) (lf 3441023) (lf 990882088310046746) (lf 42333143932939)) (node (lf 15637749925) (lf 7896125284738862252062) (lf 15637749925) (lf 15637749925)) (node (lf 15638012103) (lf 1035930176930496570) (lf 15638012103) (lf 15638012103)) (node (lf 1663147) (lf 6493929530858903093260) (lf 1663147) (lf 1663147))) (node (node (lf 14161207443) (lf 638983) (lf 7969822190140798730272) (lf 14161207443)) (node (lf 105015105872015) (lf 981879282807193644) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027432081) (lf 1026938370838528086) (lf 14027432081) (lf 14027432081)) (node (lf 8121131093) (lf 5903624714399380570126) (lf 8121131093) (lf 8121131093))) (node (node (lf 120407194820747) (lf 126452293746693) (lf 7231970450385677025328) (lf 120407194820747)) (node (lf 66524279119913) (lf 12080611380) (lf 66524279119913) (lf 66524279119913)) (node (lf 1108003719927611542) (lf 127558583746580) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3227925) (lf 990906276760911886) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1613957) (lf 3473755) (lf 7305604289999667413014) (lf 1613957)) (node (lf 1351717) (lf 119854284357660) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 126459138850916) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 120958896332860) (lf 1892455) (lf 1892455))) (node (node (lf 1171471) (lf 783713205641134110) (lf 7674692296060883664922) (lf 1171471)) (node (lf 11611234443) (lf 954849990474891294) (lf 11611234443) (lf 11611234443)) (node (lf 14698520779) (lf 963882478765523020) (lf 14698520779) (lf 14698520779)) (node (lf 130307430383788) (lf 6493974566855176880140) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 954846693886673028) (lf 1089662) (lf 7305793446681575456800) (lf 954846693886673028)) (node (lf 11216124826914795094032) (lf 98967723868206) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14698569923) (lf 126452293894246) (lf 14698569923) (lf 14698569923)) (node (lf 8523800679) (lf 7969669057857863204878) (lf 8523800679) (lf 8523800679))) (node (node (lf 18143888187405) (lf 954857684640038940) (lf 7969840217733447778360) (lf 18143888187405)) (node (lf 94905178115550791936065562) (lf 954862085505450036) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1794139) (lf 1130500273828397082) (lf 1794139) (lf 1794139)) (node (lf 3178789) (lf 6936669407425293664276) (lf 3178789) (lf 3178789)))) (node (node (node (lf 79791760605869320014184452) (lf 3457387) (lf 6789149499130388987926) (lf 79791760605869320014184452)) (node (lf 6641602578041397330052) (lf 783713201815928862) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7822338331541218279556) (lf 7822338323837052616762) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9076843046387410583718) (lf 127558584238160) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1140973581) (lf 86870479208478) (lf 127558114033690) (lf 1140973581)) (node (lf 90673421238059478307651620) (lf 86869741076510) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121510062301381) (lf 1026938369496236110) (lf 121510062301381) (lf 121510062301381)) (node (lf 1657386792662171696) (lf 990883186882166796) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 963857191877664902) (lf 117653516173317) (lf 1044926384021225508) (lf 963857191877664902)) (node (lf 12550824099) (lf 837765196524503086) (lf 12550824099) (lf 12550824099)) (node (lf 121510599237781) (lf 1022435872064864268) (lf 121510599237781) (lf 121510599237781)) (node (lf 1711436586065756220) (lf 7969714093854136991758) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 2214846479) (lf 98963563118620) (lf 127558114328638) (lf 2214846479)) (node (lf 68723570860061) (lf 12482887738) (lf 68723570860061) (lf 68723570860061)) (node (lf 6107619359) (lf 1130506871300915232) (lf 6107619359) (lf 6107619359)) (node (lf 3162419) (lf 990879888884105236) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 286731) (lf 3195205) (lf 990888684977258516) (lf 286731)) (node (lf 105014032031887) (lf 981886979388424220) (lf 105014032031887) (lf 105014032031887)) (node (lf 105015844126878) (lf 14362001486) (lf 105015844126878) (lf 105015844126878)) (node (lf 1712289) (lf 1022420480646676518) (lf 1712289) (lf 1712289))) (node (node (lf 1812062219) (lf 3187075) (lf 6051252716781923729434) (lf 1812062219)) (node (lf 2751782949) (lf 10604118046) (lf 2751782949) (lf 2751782949)) (node (lf 8486466154191170060422) (lf 8412679170193105797178) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941731) (lf 6493920523659648335884) (lf 1941731) (lf 1941731))) (node (node (lf 7674638256168252850316) (lf 12080685108) (lf 6789194540624220913696) (lf 7674638256168252850316)) (node (lf 8707709974640019669132) (lf 11543756844) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5302181903) (lf 981901275053113428) (lf 5302181903) (lf 5302181903)) (node (lf 2023635) (lf 990899679556829196) (lf 2023635) (lf 2023635))) (node (node (lf 12416458905) (lf 117656200593415) (lf 7969840207837843128358) (lf 12416458905)) (node (lf 101716973625493) (lf 981880384600621102) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441748167) (lf 1022405086275698708) (lf 119311441748167) (lf 119311441748167)) (node (lf 3195149) (lf 7674692289463813898254) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335443) (lf 3342673) (lf 1044939577087213588) (lf 1335443)) (node (lf 1319071) (lf 8053702684) (lf 1319071) (lf 1319071)) (node (lf 1515681) (lf 119861129461846) (lf 1515681) (lf 1515681)) (node (lf 130307766132901) (lf 1022431476971077688) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 80999653353768227677749252) (lf 126452897726469) (lf 7969741122048971030554) (lf 80999653353768227677749252)) (node (lf 8560118009301034123428) (lf 918821193455861790) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14564335817) (lf 102263038017594) (lf 14564335817) (lf 14564335817)) (node (lf 8389533805) (lf 1044917586317459468) (lf 8389533805) (lf 8389533805))) (node (node (lf 1220629) (lf 14362386518) (lf 7231970441589584003104) (lf 1220629)) (node (lf 8781505959783715651750) (lf 954857687458938924) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107603027) (lf 117656200872022) (lf 6107603027) (lf 6107603027)) (node (lf 8389566517) (lf 6936642382528994508814) (lf 8389566517) (lf 8389566517))) (node (node (lf 837756402512576650) (lf 10603446300) (lf 990895283926171696) (lf 837756402512576650)) (node (lf 1405189058262794264) (lf 837768494254080052) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 66526426882073) (lf 1022408384944848918) (lf 66526426882073) (lf 66526426882073)) (node (lf 3162391) (lf 6493929535256949604372) (lf 3162391) (lf 3162391)))) (node (node (node (lf 581639) (lf 3277151) (lf 6493974572352735019030) (lf 581639)) (node (lf 88255274414891845003001860) (lf 8322416668) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 55531042054213) (lf 15301853284) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563297027211302) (lf 127558584074300) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 81605370651179753903570950) (lf 10604306462) (lf 7231979445490303877146) (lf 81605370651179753903570950)) (node (lf 12550758563) (lf 8412679154799943008286) (lf 12550758563) (lf 12550758563)) (node (lf 981896882577490058) (lf 1026932872743518284) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7584211023) (lf 7305631306099873546252) (lf 7584211023) (lf 7584211023))) (node (node (lf 1237015) (lf 963872583764852794) (lf 1044942876427452448) (lf 1237015)) (node (lf 11879702673) (lf 112161863598126) (lf 11879702673) (lf 11879702673)) (node (lf 48933972369429) (lf 8456732792) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577773782) (lf 6125012664882062114830) (lf 16577773782) (lf 16577773782))) (node (node (lf 10478020867438799962132) (lf 94566456066076) (lf 127558114279480) (lf 10478020867438799962132)) (node (lf 105015911211163) (lf 981883682330198068) (lf 105015911211163) (lf 105015911211163)) (node (lf 1126020867820241098) (lf 1022425977399590938) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3309861) (lf 990876590349172756) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1646727) (lf 3408241) (lf 1044926383081701398) (lf 1646727)) (node (lf 8412526040113757855876) (lf 783713205037154334) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8412670172896167501956) (lf 918836586887086138) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 128108541542600) (lf 5460875833932270125068) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 2214731789) (lf 86870479323166) (lf 6936714450018637217824) (lf 2214731789)) (node (lf 97318390292645) (lf 783720901215895596) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323533) (lf 117656066375758) (lf 130306155323533) (lf 130306155323533)) (node (lf 958547) (lf 7674638245168773726220) (lf 958547) (lf 958547))) (node (node (lf 2214797335) (lf 119855693643854) (lf 1044931881579446308) (lf 2214797335)) (node (lf 31339638579237) (lf 8412634127599762243630) (lf 31339638579237) (lf 31339638579237)) (node (lf 134705007206597) (lf 1022398488803180558) (lf 134705007206597) (lf 134705007206597)) (node (lf 8523800639) (lf 7305649321597894688782) (lf 8523800639) (lf 8523800639))) (node (node (lf 2080595991) (lf 12482723868) (lf 1044943978355015748) (lf 2080595991)) (node (lf 68723570745373) (lf 125356808634426) (lf 68723570745373) (lf 68723570745373)) (node (lf 8523538511) (lf 1022425977802244128) (lf 8523538511) (lf 8523538511)) (node (lf 3211577) (lf 6936714443421567451156) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 548899) (lf 3342661) (lf 7969822183543728963604) (lf 548899)) (node (lf 855771900802187414) (lf 102263037575196) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 12819308705) (lf 917582) (lf 12819308705) (lf 12819308705)) (node (lf 811075) (lf 1022418282294476848) (lf 811075) (lf 811075))) (node (node (lf 13624254603) (lf 3416479) (lf 6936696432321592819738) (lf 13624254603)) (node (lf 3825541157) (lf 837756397344473118) (lf 3825541157) (lf 3825541157)) (node (lf 5436416071) (lf 963872583295090746) (lf 5436416071) (lf 5436416071)) (node (lf 1958115) (lf 7231790286609372577804) (lf 1958115) (lf 1958115))) (node (node (lf 1812127763) (lf 981883683739484212) (lf 7305703374689027883040) (lf 1812127763)) (node (lf 34637904994343) (lf 837764097147093036) (lf 34637904994343) (lf 34637904994343)) (node (lf 62127843434573) (lf 116556689244244) (lf 62127843434573) (lf 62127843434573)) (node (lf 2056371) (lf 990900779068473356) (lf 2056371) (lf 2056371))) (node (node (lf 1269787) (lf 119855693889626) (lf 1044943976341749798) (lf 1269787)) (node (lf 134702322458773) (lf 95665968349230) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415255) (lf 846758100450377748) (lf 135804250415255) (lf 135804250415255)) (node (lf 3162383) (lf 990896381156114446) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1089541) (lf 3211609) (lf 1044942875622146068) (lf 1089541)) (node (lf 3422855203) (lf 116556286296092) (lf 3422855203) (lf 3422855203)) (node (lf 4765294659) (lf 14362312790) (lf 4765294659) (lf 4765294659)) (node (lf 134706081079461) (lf 882808887701962812) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 95117487743115) (lf 229381) (lf 7010555466210603302938) (lf 95117487743115)) (node (lf 3959791659) (lf 963857187447881758) (lf 3959791659) (lf 3959791659)) (node (lf 1663051) (lf 981896874993238092) (lf 1663051) (lf 1663051)) (node (lf 7315693645) (lf 6789095450437302304780) (lf 7315693645) (lf 7315693645))) (node (node (lf 83417800140907063963435012) (lf 15301910628) (lf 990895282852429856) (lf 83417800140907063963435012)) (node (lf 8781505959233624260750) (lf 8412697176895033917484) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6107586579) (lf 1026940570264436826) (lf 6107586579) (lf 6107586579)) (node (lf 16443547861) (lf 7969660050658608447502) (lf 16443547861) (lf 16443547861))) (node (node (lf 981886983751221386) (lf 963857187447488540) (lf 7969876242132420296752) (lf 981886983751221386)) (node (lf 1531963) (lf 963869282075787316) (lf 1531963) (lf 1531963)) (node (lf 103972048106303450790821912) (lf 1022431474689376278) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3293463) (lf 7305586274501646270484) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1630343) (lf 3391845) (lf 7231844335302459260950) (lf 1630343)) (node (lf 125905424130211) (lf 6641602572536254922782) (lf 125905424130211) (lf 125905424130211)) (node (lf 97926681115941660810297348) (lf 15436071014) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 135805324288199) (lf 1022425980218163268) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 96217938927759) (lf 86866653331463) (lf 990896381961420826) (lf 96217938927759)) (node (lf 26941055131685) (lf 963857190132301854) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827885064449117683724) (lf 112158642667596) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449927727) (lf 1044923083875680268) (lf 7449927727) (lf 7449927727))) (node (node (lf 10256777031044749778950) (lf 102263507779642) (lf 1044943975939096608) (lf 10256777031044749778950)) (node (lf 1466419) (lf 119858445107246) (lf 1466419) (lf 1466419)) (node (lf 12544308436063486623764) (lf 1022405085738827788) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1024123) (lf 990876589946519566) (lf 1024123) (lf 1024123))) (node (node (lf 18144022454295) (lf 837768490630152220) (lf 7674737350748855124028) (lf 18144022454295)) (node (lf 9224218816401005428890) (lf 1026919679543509044) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1126020317460381850) (lf 138003474497562) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3260711) (lf 6493974571253223391252) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1646725) (lf 3539313) (lf 7969822184643240591382) (lf 1646725)) (node (lf 10847144904496058220550) (lf 810734801861902366) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 56630687948871) (lf 981886979388588090) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108407095464) (lf 6789041407241773760524) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 5436088337) (lf 837764097616855084) (lf 990882088712699936) (lf 5436088337)) (node (lf 103915728511141) (lf 8043591158634331406380) (lf 103915728511141) (lf 103915728511141)) (node (lf 130306960629901) (lf 119854284357710) (lf 130306960629901) (lf 130306960629901)) (node (lf 974899) (lf 7969822179145682452492) (lf 974899) (lf 974899))) (node (node (lf 3825410069) (lf 8926462030) (lf 990895283120865316) (lf 3825410069)) (node (lf 31339638464533) (lf 981880382318821422) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834406084) (lf 1022405085873045518) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3195139) (lf 6936723447322287325198) (lf 3195139) (lf 3195139))) (node (node (lf 34636696838159) (lf 14362001436) (lf 990906280519008326) (lf 34636696838159)) (node (lf 12685058221) (lf 12483280954) (lf 12685058221) (lf 12685058221)) (node (lf 1576309353374924830) (lf 124809335013408) (lf 1576309353374924830) (lf 1576309353374924830)) (node (lf 3359035) (lf 1044925283435839508) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155653) (lf 3162431) (lf 7674593213570546450452) (lf 155653)) (node (lf 88521357615247) (lf 983068) (lf 127558114541656) (lf 88521357615247)) (node (lf 69823216705567) (lf 125358016593996) (lf 69823216705567) (lf 69823216705567)) (node (lf 14832836769) (lf 1022418281489170468) (lf 14832836769) (lf 14832836769))) (node (node (lf 1646745) (lf 3539315) (lf 990895282181341206) (lf 1646745)) (node (lf 127005338427555) (lf 112160789856286) (lf 127005338427555) (lf 127005338427555)) (node (lf 98531217821735768159698950) (lf 102262903521338) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 909411) (lf 7969633027961332547596) (lf 909411) (lf 909411))) (node (node (lf 14026940559) (lf 1035922479140667397) (lf 7010510433512864399392) (lf 14026940559)) (node (lf 130304812884133) (lf 117659287601196) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854107422429315212) (lf 126451354222670) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023669) (lf 7969840193544191967244) (lf 2023669) (lf 2023669))) (node (node (lf 10268893333) (lf 1035944469373550597) (lf 7674638259462424887334) (lf 10268893333)) (node (lf 101716973740197) (lf 954858786031042606) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002018649834291348) (lf 846754801915494414) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3383707) (lf 6936768483318561112078) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597573) (lf 3342663) (lf 7674692292762348781588) (lf 1597573)) (node (lf 10625473221738958618640) (lf 112157702848540) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 12685090977) (lf 119860995244116) (lf 12685090977) (lf 12685090977)) (node (lf 1859747) (lf 1022431476434206768) (lf 1859747) (lf 1859747))) (node (node (lf 13624369291) (lf 3359103) (lf 990879889286758426) (lf 13624369291)) (node (lf 15637749927) (lf 837756400431480862) (lf 15637749927) (lf 15637749927)) (node (lf 13490512069) (lf 1026922977138868282) (lf 13490512069) (lf 13490512069)) (node (lf 1859755) (lf 5682272791614206427148) (lf 1859755) (lf 1859755))) (node (node (lf 14161191059) (lf 13690830855) (lf 6936804522011184791584) (lf 14161191059)) (node (lf 97318524477583) (lf 918828890305691692) (lf 97318524477583) (lf 97318524477583)) (node (lf 12396576851988690042896) (lf 981902374833176662) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007157) (lf 1044953870201716748) (lf 2007157) (lf 2007157))) (node (node (lf 102815008776339) (lf 126451354222597) (lf 990893084902883376) (lf 102815008776339)) (node (lf 9002857884217955877012) (lf 125356405981236) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108004270019068054) (lf 1022435872601735188) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3326223) (lf 7969885230639977381902) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1155205) (lf 3359067) (lf 5903651740395191353366) (lf 1155205)) (node (lf 12013854883) (lf 117655797940252) (lf 12013854883) (lf 12013854883)) (node (lf 13624729795) (lf 14630715482) (lf 13624729795) (lf 13624729795)) (node (lf 8707908163813707907236) (lf 1022431477239513148) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 7527046280383705464964) (lf 119855693643804) (lf 7674674281662374150170) (lf 7527046280383705464964)) (node (lf 11745468587) (lf 86869874950174) (lf 11745468587) (lf 11745468587)) (node (lf 6107521091) (lf 954875279242330188) (lf 6107521091) (lf 6107521091)) (node (lf 15906676941) (lf 990876589812301836) (lf 15906676941) (lf 15906676941))) (node (node (lf 117110136283283) (lf 1089656) (lf 7969849211738563002400) (lf 117110136283283)) (node (lf 62125695672361) (lf 94566456623148) (lf 62125695672361) (lf 62125695672361)) (node (lf 14698602707) (lf 119855224160346) (lf 14698602707) (lf 14698602707)) (node (lf 8523817079) (lf 6936651389728249266190) (lf 8523817079) (lf 8523817079))) (node (node (lf 15944730714125) (lf 11543085084) (lf 1044949474571059248) (lf 15944730714125)) (node (lf 94905178124558541550665770) (lf 98964502855732) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564368585) (lf 1022405086678351898) (lf 14564368585) (lf 14564368585)) (node (lf 3244321) (lf 6125012668180596998164) (lf 3244321) (lf 3244321)))) (node (node (node (lf 335897) (lf 3424615) (lf 1044923084546768918) (lf 335897)) (node (lf 125905692598437) (lf 774706005648179230) (lf 125905692598437) (lf 125905692598437)) (node (lf 117111747322053) (lf 1032312) (lf 117111747322053) (lf 117111747322053)) (node (lf 9076870068535266394310) (lf 127558584156230) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 783713206245908614) (lf 981871589245796382) (lf 990906277566218266) (lf 783713206245908614)) (node (lf 33538393350157) (lf 1026907583976079390) (lf 33538393350157) (lf 33538393350157)) (node (lf 121509793849541) (lf 981901273039798350) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040902830) (lf 6936723446222775697420) (lf 16040902830) (lf 16040902830))) (node (node (lf 711652314142883974) (lf 981896877879017548) (lf 1044953871543894048) (lf 711652314142883974)) (node (lf 12550840499) (lf 11677958190) (lf 12550840499) (lf 12550840499)) (node (lf 121510330785989) (lf 1130506869958737932) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056379) (lf 7010483402019495477262) (lf 2056379) (lf 2056379))) (node (node (lf 34636831121431) (lf 981883680853491740) (lf 7969876249829001691198) (lf 34636831121431)) (node (lf 68723570860085) (lf 98964503199796) (lf 68723570860085) (lf 68723570860085)) (node (lf 121510666338508) (lf 1022418281220735008) (lf 121510666338508) (lf 121510666338508)) (node (lf 3244337) (lf 7305631310497920057364) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 286727) (lf 3547567) (lf 7010555462912068419604) (lf 286727)) (node (lf 105014166282383) (lf 102259816349724) (lf 105014166282383) (lf 105014166282383)) (node (lf 12819325087) (lf 13691224140) (lf 12819325087) (lf 12819325087)) (node (lf 1777873) (lf 124809335046180) (lf 1777873) (lf 1777873))) (node (node (lf 1006739467) (lf 3424633) (lf 7969876227838769135638) (lf 1006739467)) (node (lf 1035923583082487942) (lf 119857371365406) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 127008023044291) (lf 954865383637680186) (lf 127008023044291) (lf 127008023044291)) (node (lf 614443) (lf 5903624713299868942348) (lf 614443) (lf 614443))) (node (node (lf 11879587985) (lf 963865986695086126) (lf 7969741125347505913888) (lf 11879587985)) (node (lf 8707709976289488486564) (lf 11543642156) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436465223) (lf 8456699982) (lf 5436465223) (lf 5436465223)) (node (lf 2007219) (lf 7674701295563557027852) (lf 2007219) (lf 2007219))) (node (node (lf 10805780629) (lf 117656670634070) (lf 7674674288259443916838) (lf 10805780629)) (node (lf 99517816152213) (lf 963865986091106350) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973401623) (lf 1022435872199081998) (lf 5973401623) (lf 5973401623)) (node (lf 3260681) (lf 990888684574605326) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1204363) (lf 3178833) (lf 7231979442191768993812) (lf 1204363)) (node (lf 1297054836503805968) (lf 119852807864348) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 1548449) (lf 14228062292) (lf 1548449) (lf 1548449)) (node (lf 107598678076771388835266596) (lf 846777891659677752) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 24740957921293) (lf 3473791) (lf 6494001596149522546714) (lf 24740957921293)) (node (lf 12416589993) (lf 8043699237328807100446) (lf 12416589993) (lf 12416589993)) (node (lf 14027399365) (lf 1035930177198932026) (lf 14027399365) (lf 14027399365)) (node (lf 9224444023323630321834) (lf 6936651388628737638412) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 12013756563) (lf 14227767301) (lf 990893083829141536) (lf 12013756563)) (node (lf 131403384938639) (lf 1026915279751987244) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912656949392) (lf 1035945570495938646) (lf 114912656949392) (lf 114912656949392)) (node (lf 8121131061) (lf 6124985643284297842702) (lf 8121131061) (lf 8121131061))) (node (node (lf 120409073901723) (lf 126452293746695) (lf 7305757426680649449520) (lf 120409073901723)) (node (lf 66524279119897) (lf 12080627764) (lf 66524279119897) (lf 66524279119897)) (node (lf 1777753) (lf 1022401787874983958) (lf 1777753) (lf 1777753)) (node (lf 3277077) (lf 1044949472289357838) (lf 3277077) (lf 3277077)))) (node (node (node (lf 122887) (lf 3490139) (lf 990876590483390486) (lf 122887)) (node (lf 55528894341157) (lf 119855089664028) (lf 55528894341157) (lf 55528894341157)) (node (lf 55530505150531) (lf 15301738596) (lf 55530505150531) (lf 55530505150531)) (node (lf 13208400242012121219142) (lf 124809335242812) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 25840603766799) (lf 10603446277) (lf 7969840201240773361690) (lf 25840603766799)) (node (lf 11745452195) (lf 954849990743326750) (lf 11745452195) (lf 11745452195)) (node (lf 13758980235) (lf 963882478899740748) (lf 13758980235) (lf 13758980235)) (node (lf 1957999) (lf 6789122472035066576908) (lf 1957999) (lf 1957999))) (node (node (lf 7822230218758660702340) (lf 1032199) (lf 7674728328156437577760) (lf 7822230218758660702340)) (node (lf 11216124826914660876304) (lf 810743595673223214) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14698569875) (lf 126452293927014) (lf 14698569875) (lf 14698569875)) (node (lf 8523800663) (lf 990874390923231246) (lf 8523800663) (lf 8523800663))) (node (node (lf 33537319477269) (lf 981879282806915100) (lf 990895284463042616) (lf 33537319477269)) (node (lf 105016045559963) (lf 963869284357554228) (lf 105016045559963) (lf 105016045559963)) (node (lf 12765696388194831515674) (lf 846761398985261082) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3195173) (lf 7010456383720266088468) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1187975) (lf 3539307) (lf 7231871356900223533078) (lf 1187975)) (node (lf 8412490009117514285188) (lf 783713204097630238) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412634141899923931268) (lf 8412634134196832010298) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870067985174806694) (lf 124809335472216) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 2214731791) (lf 86870479306782) (lf 6125057710773940551712) (lf 2214731791)) (node (lf 90673421238059478307651596) (lf 86869875294238) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130306155323589) (lf 1035945568885194830) (lf 130306155323589) (lf 130306155323589)) (node (lf 13577312605488510795824) (lf 6789194529629104635916) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 963857191810515078) (lf 117656670355534) (lf 6936768495413189017636) (lf 963857191810515078)) (node (lf 12550824083) (lf 837765196658720814) (lf 12550824083) (lf 12550824083)) (node (lf 134704738771141) (lf 124809334849548) (lf 134704738771141) (lf 134704738771141)) (node (lf 1711436586065690684) (lf 990879888481452046) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 4228128799) (lf 98964099989532) (lf 7674737355146901635140) (lf 4228128799)) (node (lf 33538661785629) (lf 116560715481146) (lf 33538661785629) (lf 33538661785629)) (node (lf 8523571279) (lf 1022421579755667488) (lf 8523571279) (lf 8523571279)) (node (lf 3424565) (lf 1044923084412551188) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548875) (lf 3227973) (lf 1044931880505704468) (lf 548875)) (node (lf 105014031999119) (lf 1026922976333217820) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819341473) (lf 14630469710) (lf 12819341473) (lf 12819341473)) (node (lf 120960776274080) (lf 1022431475763118118) (lf 120960776274080) (lf 120960776274080))) (node (node (lf 9597722763) (lf 3219847) (lf 6125039693076896153626) (lf 9597722763)) (node (lf 3288670247) (lf 10604183582) (lf 3288670247) (lf 3288670247)) (node (lf 1035945575395639430) (lf 8486466146488078221370) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2056429) (lf 6789068428839538032652) (lf 2056429) (lf 2056429))) (node (node (lf 1204243) (lf 837768495663366196) (lf 6936768493214165762080) (lf 1204243)) (node (lf 8707709976289488437388) (lf 7896044227642150830124) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100949364581849158054887438) (lf 981901275455766612) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 2023603) (lf 1044942875085275148) (lf 2023603) (lf 2023603))) (node (node (lf 14563942553) (lf 117656804900950) (lf 990895283255083046) (lf 14563942553)) (node (lf 134702591025317) (lf 981880384734838830) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441748119) (lf 1022407285298987028) (lf 119311441748119) (lf 119311441748119)) (node (lf 3244301) (lf 7969840194643703595022) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597587) (lf 3424597) (lf 7305793440084505690132) (lf 1597587)) (node (lf 1319057) (lf 8322138140) (lf 1319057) (lf 1319057)) (node (lf 1450145) (lf 126458199326806) (lf 1450145) (lf 1450145)) (node (lf 134705812644037) (lf 1022435875017654328) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 81000833945388945089052676) (lf 98964972404764) (lf 990883187821690906) (lf 81000833945388945089052676)) (node (lf 1400875) (lf 918821193724297246) (lf 1400875) (lf 1400875)) (node (lf 15638077641) (lf 102263038083130) (lf 15638077641) (lf 15638077641)) (node (lf 7584194637) (lf 5903651734897633214476) (lf 7584194637) (lf 7584194637))) (node (node (lf 29139004497941) (lf 14362402902) (lf 7305757417884556427296) (lf 29139004497941)) (node (lf 8781442908838841073806) (lf 8043744281021662281772) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6107619411) (lf 117656200904790) (lf 6107619411) (lf 6107619411)) (node (lf 7852564565) (lf 7010429358823966933006) (lf 7852564565) (lf 7852564565))) (node (node (lf 981871590588432522) (lf 918821190502694940) (lf 1044938479454617648) (lf 981871590588432522)) (node (lf 12416622761) (lf 837768495059386420) (lf 12416622761) (lf 12416622761)) (node (lf 66526426865737) (lf 846759199962005526) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211543) (lf 6789077440436839301140) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1171591) (lf 3318163) (lf 6789122477532624715798) (lf 1171591)) (node (lf 88255274414894044227608580) (lf 8456634396) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 55531042086981) (lf 15435956326) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805726957799) (lf 1022431477373730878) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 81605370723237347941498886) (lf 837756401169678366) (lf 7305766421785276301338) (lf 81605370723237347941498886)) (node (lf 12550758539) (lf 963857189192777758) (lf 12550758539) (lf 12550758539)) (node (lf 1679437) (lf 1026932873548824652) (lf 1679437) (lf 1679437)) (node (lf 7584210991) (lf 7674566187574735667212) (lf 7584210991) (lf 7584210991))) (node (node (lf 10256524826167014998022) (lf 963872583899070522) (lf 7674737335355692335136) (lf 10256524826167014998022)) (node (lf 11879686313) (lf 11677581358) (lf 11879686313) (lf 11879686313)) (node (lf 48933972254741) (lf 138001326563388) (lf 48933972254741) (lf 48933972254741)) (node (lf 1693419988264583256) (lf 6493947546356924235790) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10478020867438799962124) (lf 11677319196) (lf 990896384243122236) (lf 10478020867438799962124)) (node (lf 9224227824150620029098) (lf 981883682867068980) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1126020867820241050) (lf 1022431474957811738) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3326245) (lf 1044919785877618708) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1187973) (lf 3441009) (lf 6936768487716607623190) (lf 1187973)) (node (lf 1368103) (lf 98966650126366) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 918836587021303866) (lf 1630279) (lf 1630279)) (node (lf 128108541542568) (lf 5903597691702104670220) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 3288473613) (lf 810742499852582956) (lf 7010501426313609642016) (lf 3288473613)) (node (lf 103915460059301) (lf 6862999537914772619308) (lf 103915460059301) (lf 103915460059301)) (node (lf 130306960629957) (lf 117656200593486) (lf 130306960629957) (lf 130306960629957)) (node (lf 958515) (lf 990888684440387596) (lf 958515) (lf 958515))) (node (node (lf 3825410071) (lf 125353251864654) (lf 7674674287159932289060) (lf 3825410071)) (node (lf 29140480991253) (lf 918829989951537198) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510330671253) (lf 1022399588314824718) (lf 121510330671253) (lf 121510330671253)) (node (lf 8523735103) (lf 1044925283033186318) (lf 8523735103) (lf 8523735103))) (node (node (lf 34636696870927) (lf 13690830876) (lf 1044949475913236548) (lf 34636696870927)) (node (lf 12685107381) (lf 12483166266) (lf 12685107381) (lf 12685107381)) (node (lf 5839118367) (lf 1022431475360464928) (lf 5839118367) (lf 5839118367)) (node (lf 3227961) (lf 7231862348601457147924) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 990893083023835156) (lf 77978150488493595035746308)) (node (lf 855771900802187406) (lf 112155421147164) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1564857) (lf 983118) (lf 1564857) (lf 1564857)) (node (lf 811043) (lf 846773493613166640) (lf 811043) (lf 811043))) (node (node (lf 10403045515) (lf 3441021) (lf 7010483408616565243930) (lf 10403045515)) (node (lf 3825606697) (lf 7896044219945569435678) (lf 3825606697) (lf 3825606697)) (node (lf 5973286983) (lf 8486484160886587736122) (lf 5973286983) (lf 5973286983)) (node (lf 2056431) (lf 7674512144379207122956) (lf 2056431) (lf 2056431))) (node (node (lf 3422773267) (lf 1035926877187244037) (lf 7674638256163890004000) (lf 3422773267)) (node (lf 26941189316623) (lf 918828887218683948) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843434569) (lf 116556689277012) (lf 62127843434569) (lf 62127843434569)) (node (lf 1859795) (lf 7969930265536739541004) (lf 1859795) (lf 1859795))) (node (node (lf 32437673631771) (lf 119855223881735) (lf 7969930279830390702118) (lf 32437673631771)) (node (lf 6936804533563976614036) (lf 102266661453876) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 118211661586583) (lf 1022420479438716948) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211535) (lf 7305793436785970806798) (lf 3211535) (lf 3211535)))) (node (node (node (lf 106501) (lf 3227993) (lf 990900779605344276) (lf 106501)) (node (lf 11208532131) (lf 116556688949276) (lf 11208532131) (lf 11208532131)) (node (lf 97322144410151951708749891) (lf 14362329174) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 130307497435301) (lf 1022424880169648188) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 112711552835723) (lf 1089564) (lf 7674638252865355120666) (lf 112711552835723)) (node (lf 3020251147) (lf 981871586225799198) (lf 3020251147) (lf 3020251147)) (node (lf 5302231115) (lf 112157702864972) (lf 5302231115) (lf 5302231115)) (node (lf 7315693613) (lf 6936669403027247153164) (lf 7315693613) (lf 7315693613))) (node (node (lf 83418980732527781374738436) (lf 15301927012) (lf 1044938478380875808) (lf 83418980732527781374738436)) (node (lf 1450033) (lf 981879284283686956) (lf 1450033) (lf 1450033)) (node (lf 14430150867) (lf 1035947769519194202) (lf 14430150867) (lf 14430150867)) (node (lf 16443547829) (lf 990873291411587086) (lf 16443547829) (lf 16443547829))) (node (node (lf 8043618172539877081226) (lf 86869471903772) (lf 1044942877501194288) (lf 8043618172539877081226)) (node (lf 34638710399003) (lf 981883680853704756) (lf 34638710399003) (lf 34638710399003)) (node (lf 14564384981) (lf 1022435872735952918) (lf 14564384981) (lf 14564384981)) (node (lf 3326231) (lf 7969669061156398088212) (lf 3326231) (lf 3326231)))) (node (node (node (lf 598023) (lf 3424613) (lf 7305631311597431685142) (lf 598023)) (node (lf 99517413499043) (lf 94568603549726) (lf 99517413499043) (lf 99517413499043)) (node (lf 97926681115943860034904068) (lf 983152) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 135805324288167) (lf 127558584139844) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 96217938911371) (lf 86870478929950) (lf 7969876230037792391194) (lf 96217938911371)) (node (lf 26941055131661) (lf 981871587702292510) (lf 26941055131661) (lf 26941055131661)) (node (lf 12249124497688531386380) (lf 112158508515404) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8523735119) (lf 6789140486433576091660) (lf 8523735119) (lf 8523735119))) (node (node (lf 87421443301523) (lf 102263037575175) (lf 7969930276531855818784) (lf 87421443301523)) (node (lf 3959857203) (lf 125356003328046) (lf 3959857203) (lf 3959857203)) (node (lf 12544308434414017740820) (lf 1022413881831981068) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1040507) (lf 6125039686479826386958) (lf 1040507) (lf 1040507))) (node (node (lf 18144022454287) (lf 918833285130780700) (lf 7969885255928744820796) (lf 18144022454287)) (node (lf 9224227823600260169882) (lf 1035926878664048692) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832853205) (lf 127558583795738) (lf 14832853205) (lf 14832853205)) (node (lf 3309863) (lf 6789122476433113088020) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1253521) (lf 3359091) (lf 7010609507207108591638) (lf 1253521)) (node (lf 10847144907794660253702) (lf 810734802398773278) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 98530627489893313900199942) (lf 1026922976333381690) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909421) (lf 6936615359831718608908) (lf 909421) (lf 909421))) (node (node (lf 5436219409) (lf 94566926106668) (lf 1044925284241145888) (lf 5436219409)) (node (lf 97318390243469) (lf 810742499248603180) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898132676) (lf 119854821228622) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 811091) (lf 990893082486964236) (lf 811091) (lf 811091))) (node (node (lf 5972893717) (lf 8456355845) (lf 990906278237306916) (lf 5972893717)) (node (lf 33538661720085) (lf 95665028448302) (lf 33538661720085) (lf 33538661720085)) (node (lf 8117540287063797563540) (lf 1022407284896333838) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3260675) (lf 7231871352502177021966) (lf 3260675) (lf 3260675))) (node (node (lf 2080563215) (lf 14630469660) (lf 1044949476047454278) (lf 2080563215)) (node (lf 103916332548268) (lf 13690847308) (lf 103916332548268) (lf 103916332548268)) (node (lf 1576329144852725790) (lf 138003474546720) (lf 1576329144852725790) (lf 1576329144852725790)) (node (lf 3391803) (lf 6494001592850987663380) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 548869) (lf 3244351) (lf 990883187419037716) (lf 548869)) (node (lf 105014166282395) (lf 1015836) (lf 105014166282395) (lf 105014166282395)) (node (lf 69823216607263) (lf 126457528238156) (lf 69823216607263) (lf 69823216607263)) (node (lf 1810641) (lf 846766896543399972) (lf 1810641) (lf 1810641))) (node (node (lf 1646761) (lf 3252619) (lf 1044938477709787158) (lf 1646761)) (node (lf 783718705347707014) (lf 10603839518) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 118210990497987) (lf 102263037739066) (lf 118210990497987) (lf 118210990497987)) (node (lf 909387) (lf 990869992742436876) (lf 909387) (lf 909387))) (node (node (lf 10805715085) (lf 11678031918) (lf 7231871362397781671968) (lf 10805715085)) (node (lf 130303739076749) (lf 119858310889516) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898083468) (lf 126452293746766) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056437) (lf 990895281510252556) (lf 2056437) (lf 2056437))) (node (node (lf 10805780631) (lf 981902375437156438) (lf 990888686185218086) (lf 10805780631)) (node (lf 101716973740181) (lf 954858786970566702) (lf 101716973740181) (lf 101716973740181)) (node (lf 1761367) (lf 1022420479036063758) (lf 1761367) (lf 1761367)) (node (lf 3178761) (lf 7010555459613533536270) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1138823) (lf 3440973) (lf 7969840197942238478356) (lf 1138823)) (node (lf 10625473221738958618640) (lf 112158508154908) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1548473) (lf 125358553464916) (lf 1548473) (lf 1548473)) (node (lf 1876069) (lf 124809335144496) (lf 1876069) (lf 1876069))) (node (node (lf 7453250302387237781643) (lf 3383707) (lf 1044923084815204378) (lf 7453250302387237781643)) (node (lf 11879653541) (lf 837756400565698590) (lf 11879653541) (lf 11879653541)) (node (lf 14027399367) (lf 1026922977675739194) (lf 14027399367) (lf 14027399367)) (node (lf 2056395) (lf 5903633720499123699724) (lf 2056395) (lf 2056395))) (node (node (lf 10403111059) (lf 638981) (lf 7010591498306157215776) (lf 10403111059)) (node (lf 105015240155279) (lf 918828890439909420) (lf 105015240155279) (lf 105015240155279)) (node (lf 12396716465226405969936) (lf 981902374967394390) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8389599349) (lf 127558113918988) (lf 8389599349) (lf 8389599349))) (node (node (lf 120407194820755) (lf 126451891093509) (lf 1044936280431329328) (lf 120407194820755)) (node (lf 9002857885867424645268) (lf 126455917625396) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076770979996205891734) (lf 124809334915092) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3178773) (lf 990900779202691086) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1220741) (lf 3391835) (lf 6936669408524805292054) (lf 1220741)) (node (lf 12013887651) (lf 117656200593436) (lf 12013887651) (lf 12013887651)) (node (lf 14161600707) (lf 14630748250) (lf 14161600707) (lf 14161600707)) (node (lf 9003056068993060733092) (lf 972880880249536572) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 918828891447050372) (lf 126450682527749) (lf 990893083426488346) (lf 918828891447050372)) (node (lf 11611234467) (lf 8043735266125826129950) (lf 11611234467) (lf 11611234467)) (node (lf 6107521035) (lf 954875279644983372) (lf 6107521035) (lf 6107521035)) (node (lf 15906676909) (lf 1044919785340747788) (lf 15906676909) (lf 15906676909))) (node (node (lf 117110136316053) (lf 1089660) (lf 990896382364074016) (lf 117110136316053)) (node (lf 62125695672337) (lf 94566456688684) (lf 62125695672337) (lf 62125695672337)) (node (lf 14430134467) (lf 125352782200932) (lf 14430134467) (lf 14430134467)) (node (lf 8121147495) (lf 7010438366023221690382) (lf 8121147495) (lf 8121147495))) (node (node (lf 33537051025429) (lf 837764092583575580) (lf 127558114213936) (lf 33537051025429)) (node (lf 94905178124558541550665754) (lf 954862085102796852) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564368537) (lf 1130491477735243802) (lf 14564368537) (lf 14564368537)) (node (lf 3277089) (lf 6493947549655459119124) (lf 3277089) (lf 3277089)))) (node (node (node (lf 598041) (lf 3457383) (lf 6125057705276382412822) (lf 598041)) (node (lf 125906229469349) (lf 774706005782396958) (lf 125906229469349) (lf 125906229469349)) (node (lf 125907840344261) (lf 1032316) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870068535266394278) (lf 1022435876628267088) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 783713206178758790) (lf 1035914782559158277) (lf 990910675612794906) (lf 783713206178758790)) (node (lf 59926403915789) (lf 86869741010974) (lf 59926403915789) (lf 59926403915789)) (node (lf 112713566560397) (lf 116556688949326) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856716849) (lf 7010510422517748121612) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7895918115861830975622) (lf 1035940071326973957) (lf 127558114082848) (lf 7895918115861830975622)) (node (lf 12148170915) (lf 11677974574) (lf 12148170915) (lf 12148170915)) (node (lf 121510599237829) (lf 1022425976460066828) (lf 121510599237829) (lf 121510599237829)) (node (lf 1711436586065756268) (lf 7305631307199385174030) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 2214846487) (lf 1026919677798285340) (lf 7969930293024530235454) (lf 2214846487)) (node (lf 33539064438813) (lf 98964503232564) (lf 33539064438813) (lf 33539064438813)) (node (lf 6107619407) (lf 846764697520144416) (lf 6107619407) (lf 6107619407)) (node (lf 3260721) (lf 7674566191972782178324) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 548871) (lf 3424579) (lf 7305703368091958116372) (lf 548871)) (node (lf 87421577519247) (lf 954865381221548060) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819226783) (lf 13691240524) (lf 12819226783) (lf 12819226783)) (node (lf 14564335777) (lf 127558583877668) (lf 14564335777) (lf 14564335777))) (node (node (lf 1812045835) (lf 3449251) (lf 990906277297782806) (lf 1812045835)) (node (lf 1035923583015338118) (lf 125354929586206) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 963880284776317062) (lf 954865384040333370) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 109412288176133264657432618) (lf 6051198665889813790732) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14027071633) (lf 981880385204600878) (lf 990883188224344096) (lf 14027071633)) (node (lf 8707655931444491223180) (lf 11543707692) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535523106831) (lf 8456732750) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056439) (lf 990896381021896716) (lf 2056439) (lf 2056439))) (node (node (lf 12416393365) (lf 117656200593413) (lf 1044936279760240678) (lf 12416393365)) (node (lf 103916265447589) (lf 963865986225324078) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106488855) (lf 127558583697422) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293449) (lf 7010609502809062080526) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335435) (lf 3244369) (lf 7674701299961603538964) (lf 1335435)) (node (lf 10805829785) (lf 125351037091868) (lf 10805829785) (lf 10805829785)) (node (lf 12416589985) (lf 14228095060) (lf 12416589985) (lf 12416589985)) (node (lf 134706081112293) (lf 1022420481854636088) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 42333143965709) (lf 1089543) (lf 6789149501329412243482) (lf 42333143965709)) (node (lf 15637815465) (lf 8486421095098641645598) (lf 15637815465) (lf 15637815465)) (node (lf 14564270277) (lf 1035930177333149754) (lf 14564270277) (lf 14564270277)) (node (lf 1941613) (lf 7010438364923710062604) (lf 1941613) (lf 1941613))) (node (node (lf 14161240211) (lf 14228168788) (lf 1044936279357587488) (lf 14161240211)) (node (lf 131404458745999) (lf 94566053691436) (lf 131404458745999) (lf 131404458745999)) (node (lf 1728595) (lf 117656200806486) (lf 1728595) (lf 1728595)) (node (lf 8389566565) (lf 6493920524759159963662) (lf 8389566565) (lf 8389566565))) (node (node (lf 120409073868947) (lf 8456634373) (lf 7674692308155511570480) (lf 120409073868947)) (node (lf 1405154423310975000) (lf 837768491972378676) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 66526426882133) (lf 1130488178931875862) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293461) (lf 127558113935374) (lf 3293461) (lf 3293461)))) (node (node (node (lf 188423) (lf 3162463) (lf 1044919786011836438) (lf 188423)) (node (lf 88253503491431971867082756) (lf 119855223881756) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 46734412161093) (lf 15301804132) (lf 46734412161093) (lf 46734412161093)) (node (lf 13208400242012121219110) (lf 138003474776124) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 43432789811215) (lf 10604290078) (lf 990895282449776666) (lf 43432789811215)) (node (lf 12550791339) (lf 954849990877544478) (lf 12550791339) (lf 12550791339)) (node (lf 14698504387) (lf 981896877275037772) (lf 14698504387) (lf 14698504387)) (node (lf 7584211047) (lf 6936696424625011425292) (lf 7584211047) (lf 7584211047))) (node (node (lf 954862087049461892) (lf 918836587491065914) (lf 7969876233336327274528) (lf 954862087049461892)) (node (lf 11879702701) (lf 810743598491795502) (lf 11879702701) (lf 11879702701)) (node (lf 1744981) (lf 8322482288) (lf 1744981) (lf 1744981)) (node (lf 7986798679) (lf 1044917586451677198) (lf 7986798679) (lf 7986798679))) (node (node (lf 33537319477261) (lf 1035922479140667420) (lf 7674728341350577111096) (lf 33537319477261)) (node (lf 103916399648923) (lf 963869284625989684) (lf 103916399648923) (lf 103916399648923)) (node (lf 121510733439131) (lf 1022420479841370138) (lf 121510733439131) (lf 121510733439131)) (node (lf 3227941) (lf 7674539170375017906196) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1253511) (lf 3285391) (lf 7305658333195195957270) (lf 1253511)) (node (lf 8412526037914533249156) (lf 783713204634501150) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412670170696942895236) (lf 8486421110491804434490) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108608659657) (lf 127558584303704) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 3288473615) (lf 86870345105438) (lf 6493992592248802672672) (lf 3288473615)) (node (lf 90673421238057828838834188) (lf 86869875327006) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912724033677) (lf 117655261069390) (lf 114912724033677) (lf 114912724033677)) (node (lf 974965) (lf 6936768482219049484300) (lf 974965) (lf 974965))) (node (node (lf 1253401) (lf 117653516173319) (lf 7674638258362913259556) (lf 1253401)) (node (lf 837768498751226002) (lf 918829986730311726) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 119311307415701) (lf 138003474382860) (lf 119311307415701) (lf 119311307415701)) (node (lf 14020088513050675347516) (lf 1044923084009897998) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 17044242358287) (lf 98964368424988) (lf 7969885260326791331908) (lf 17044242358287)) (node (lf 68723570810925) (lf 117660227125306) (lf 68723570810925) (lf 68723570810925)) (node (lf 6107553823) (lf 1130507970812559392) (lf 6107553823) (lf 6107553823)) (node (lf 3522869) (lf 6125057704176870785044) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 286739) (lf 3260741) (lf 6936804515414115024916) (lf 286739)) (node (lf 7010483411371519295630) (lf 102262098051100) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1564861) (lf 15301640270) (lf 1564861) (lf 1564861)) (node (lf 827491) (lf 124809335062566) (lf 827491) (lf 827491))) (node (node (lf 10403029131) (lf 3375485) (lf 6493974574551758274586) (lf 10403029131)) (node (lf 3825541159) (lf 10604216350) (lf 3825541159) (lf 3825541159)) (node (lf 1646665) (lf 963872582355566650) (lf 1646665) (lf 1646665)) (node (lf 1941707) (lf 6936642381429482881036) (lf 1941707) (lf 1941707))) (node (node (lf 1543675923) (lf 954862085975212084) (lf 7010555469509138186272) (lf 1543675923)) (node (lf 1433647) (lf 837764096744439852) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 1035944470984310868) (lf 1712209) (lf 1712209)) (node (lf 2056419) (lf 7674737324360576057356) (lf 2056419) (lf 2056419))) (node (node (lf 14564139161) (lf 1026940570734198874) (lf 7674701309857208188966) (lf 14564139161)) (node (lf 134702591025301) (lf 1026916380605972526) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804250415303) (lf 1130500273425743892) (lf 135804250415303) (lf 135804250415303)) (node (lf 3260685) (lf 990895281644470286) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597603) (lf 3490133) (lf 7674728321559367811092) (lf 1597603)) (node (lf 1335331) (lf 8456355868) (lf 1335331) (lf 1335331)) (node (lf 855787295642878112) (lf 14362214486) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 134705812644005) (lf 127558584041528) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 81000834017446539126980612) (lf 98959536390151) (lf 1044926383350136858) (lf 81000834017446539126980612)) (node (lf 3154485291) (lf 918821193858514974) (lf 3154485291) (lf 3154485291)) (node (lf 15638143177) (lf 102263038115898) (lf 15638143177) (lf 15638143177)) (node (lf 7584194605) (lf 6125012663782550487052) (lf 7584194605) (lf 7584194605))) (node (node (lf 46731190542357) (lf 14630821978) (lf 7674692299359418548256) (lf 46731190542357)) (node (lf 8781505959783715651726) (lf 963864886579478572) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5839151171) (lf 1026940569324912730) (lf 5839151171) (lf 5839151171)) (node (lf 7852564533) (lf 7231790287708884205582) (lf 7852564533) (lf 7852564533))) (node (node (lf 981886983952621714) (lf 86866653331484) (lf 990896383437815856) (lf 981886983952621714)) (node (lf 12416622745) (lf 837768495193604148) (lf 12416622745) (lf 12416622745)) (node (lf 66526426865689) (lf 1022420479572934678) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227927) (lf 6936651393026784149524) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1237127) (lf 3342687) (lf 6936696430122569564182) (lf 1237127)) (node (lf 95119098552483) (lf 8456699932) (lf 95119098552483) (lf 95119098552483)) (node (lf 97926090784102505085681668) (lf 15436021862) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407277777095) (lf 124809335259198) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 81605370723245044590043142) (lf 918821190502694917) (lf 7674701303260138422298) (lf 81605370723245044590043142)) (node (lf 6862972516324592599178) (lf 963857189729648670) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388872717) (lf 1026932873683042380) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735143) (lf 7969714092754625363980) (lf 8523735143) (lf 8523735143))) (node (node (lf 84023517438318590189256710) (lf 981886979388424199) (lf 7969885240535582031904) (lf 84023517438318590189256710)) (node (lf 11879686289) (lf 116559910174766) (lf 11879686289) (lf 11879686289)) (node (lf 64327403610133) (lf 1022398488668962828) (lf 64327403610133) (lf 64327403610133)) (node (lf 1693419988264583224) (lf 6936669404126758780942) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 10478020865789331144716) (lf 1026916379263352860) (lf 7674728343549600366652) (lf 10478020865789331144716)) (node (lf 9224227824150620029082) (lf 981883683135504436) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1126020867820175514) (lf 1022435873004388378) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3162407) (lf 6051252713483388846100) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1253509) (lf 3457393) (lf 7674638250666331865110) (lf 1253509)) (node (lf 10846892702916925472774) (lf 7527082316872943042590) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 56630151028807) (lf 954865381221711930) (lf 56630151028807) (lf 56630151028807)) (node (lf 1049465172316979368) (lf 6124958620587021942796) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5435957261) (lf 11543814188) (lf 7674584212968361459744) (lf 5435957261)) (node (lf 95119232770189) (lf 810742496161595436) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793800333) (lf 1026940568519524430) (lf 121509793800333) (lf 121509793800333)) (node (lf 974947) (lf 1044931879968833548) (lf 974947) (lf 974947))) (node (node (lf 5972893719) (lf 126450682937349) (lf 990893084097576996) (lf 5972893719)) (node (lf 33538930286629) (lf 954858784151945262) (lf 33538930286629) (lf 33538930286629)) (node (lf 134705007206549) (lf 1022401787338113038) (lf 134705007206549) (lf 134705007206549)) (node (lf 14093884496544902529086) (lf 6494001589552452780046) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2080595983) (lf 639004) (lf 1044953873959813188) (lf 2080595983)) (node (lf 12685107373) (lf 12483231802) (lf 12685107373) (lf 12685107373)) (node (lf 8523538463) (lf 1022435873407041568) (lf 8523538463) (lf 8523538463)) (node (lf 3277113) (lf 7305649324896429572116) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1138821) (lf 3211591) (lf 1044936278552281108) (lf 1138821)) (node (lf 855771900802154638) (lf 963882476215304220) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1564849) (lf 1015886) (lf 1564849) (lf 1564849)) (node (lf 1876195) (lf 1022420481317765168) (lf 1876195) (lf 1876195))) (node (node (lf 11476787339) (lf 3473789) (lf 7231844337501482516506) (lf 11476787339)) (node (lf 11342766245) (lf 8043618172535514284062) (lf 11342766245) (lf 11342766245)) (node (lf 5436416069) (lf 981886981401952314) (lf 5436416069) (lf 5436416069)) (node (lf 1958091) (lf 7969660049559096819724) (lf 1958091) (lf 1958091))) (node (node (lf 10134659219) (lf 12483338298) (lf 7969786161343779700768) (lf 10134659219)) (node (lf 34637904994319) (lf 8412634126500250615852) (lf 34637904994319) (lf 34637904994319)) (node (lf 62127843434513) (lf 8486484176279750525014) (lf 62127843434513) (lf 62127843434513)) (node (lf 1859763) (lf 990906276626694156) (lf 1859763) (lf 1859763))) (node (node (lf 50029859676187) (lf 1035953265466703877) (lf 127558114132006) (lf 50029859676187)) (node (lf 9002857885867424759972) (lf 112162266251316) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116066455) (lf 1130506870495608852) (lf 135804116066455) (lf 135804116066455)) (node (lf 3244303) (lf 7674728318260832927758) (lf 3244303) (lf 3244303)))) (node (node (node (lf 172037) (lf 3277145) (lf 990906277163565076) (lf 172037)) (node (lf 11476967587) (lf 981902372551442460) (lf 11476967587) (lf 11476967587)) (node (lf 13356277955) (lf 125358956118106) (lf 13356277955) (lf 13356277955)) (node (lf 134705543946405) (lf 891816086956720188) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 112711552868493) (lf 229383) (lf 990888685379911706) (lf 112711552868493)) (node (lf 3959808043) (lf 86868935426078) (lf 3959808043) (lf 3959808043)) (node (lf 5167996995) (lf 112158239735884) (lf 5167996995) (lf 5167996995)) (node (lf 8389501005) (lf 7010456379322219577356) (lf 8389501005) (lf 8389501005))) (node (node (lf 83418980840614172431630340) (lf 15436128358) (lf 7231979448788838760480) (lf 83418980840614172431630340)) (node (lf 62125695688749) (lf 981879284820557868) (lf 62125695688749) (lf 62125695688749)) (node (lf 14698586323) (lf 119855224062042) (lf 14698586323) (lf 14698586323)) (node (lf 16443416757) (lf 5682272792713718054926) (lf 16443416757) (lf 16443416757))) (node (node (lf 18143888236565) (lf 86869740339228) (lf 990900781484392496) (lf 18143888236565)) (node (lf 33539064487963) (lf 98963563331636) (lf 33539064487963) (lf 33539064487963)) (node (lf 119311441764553) (lf 124809334931478) (lf 119311441764553) (lf 119311441764553)) (node (lf 3490077) (lf 990874391325884436) (lf 3490077) (lf 3490077)))) (node (node (node (lf 204817) (lf 3457381) (lf 7674566193072293806102) (lf 204817)) (node (lf 125905692565667) (lf 774706002561171486) (lf 125905692565667) (lf 125905692565667)) (node (lf 117111747289283) (lf 1015920) (lf 117111747289283) (lf 117111747289283)) (node (lf 128108608413863) (lf 1022431477910601798) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 6420178585566483398790) (lf 963857190602063902) (lf 990899680496353306) (lf 6420178585566483398790)) (node (lf 24741897609229) (lf 981871588239163422) (lf 24741897609229) (lf 24741897609229)) (node (lf 12249124496039062568972) (lf 112158642733132) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8523735087) (lf 6936714439023520940044) (lf 8523735087) (lf 8523735087))) (node (node (lf 118207768879251) (lf 112159112151116) (lf 990906277968871456) (lf 118207768879251)) (node (lf 3959840803) (lf 126455514972206) (lf 3959840803) (lf 3959840803)) (node (lf 121510599237843) (lf 1022418279878557708) (lf 121510599237843) (lf 121510599237843)) (node (lf 1007707) (lf 6493974567954688507918) (lf 1007707) (lf 1007707))) (node (node (lf 34636831121435) (lf 98961281417244) (lf 990906279847919676) (lf 34636831121435)) (node (lf 1548349) (lf 1035926878798266420) (lf 1548349) (lf 1548349)) (node (lf 14832853197) (lf 1022407286104293408) (lf 14832853197) (lf 14832853197)) (node (lf 3375405) (lf 6936696429023057936404) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1384593) (lf 3391859) (lf 7305757412386998288406) (lf 1384593)) (node (lf 96218610196643) (lf 810734802667208734) (lf 96218610196643) (lf 96218610196643)) (node (lf 98531217785703672605851654) (lf 1035930175722340410) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 893027) (lf 7010402336126691033100) (lf 893027) (lf 893027))) (node (node (lf 9731956877) (lf 954857687928700972) (lf 6494001599448057430048) (lf 9731956877)) (node (lf 130304007577765) (lf 810742499382820908) (lf 130304007577765) (lf 130304007577765)) (node (lf 8117504253868195217548) (lf 119855089664078) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 811059) (lf 7010609501709550452748) (lf 811059) (lf 811059))) (node (node (lf 3825475609) (lf 8926511182) (lf 127558114115620) (lf 3825475609)) (node (lf 93091568025198314593337380) (lf 95665565319214) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9003002018649834406036) (lf 1022408384407977998) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3293443) (lf 7305658328797149446158) (lf 3293443) (lf 3293443))) (node (node (lf 4228112407) (lf 15301640220) (lf 127558114394182) (lf 4228112407)) (node (lf 1564735) (lf 116561923440716) (lf 1564735) (lf 1564735)) (node (lf 1576329144584224798) (lf 127558583844896) (lf 1576329144584224798) (lf 1576329144584224798)) (node (lf 3473723) (lf 6789149498030877360148) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 90119) (lf 3277119) (lf 6789194534027151147028) (lf 90119)) (node (lf 88521357582479) (lf 1032220) (lf 88521357582479) (lf 88521357582479)) (node (lf 1432179320012783646) (lf 13691125836) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 14832771233) (lf 1022420480512458788) (lf 14832771233) (lf 14832771233))) (node (node (lf 7379454317793767374980) (lf 3375481) (lf 7674701301061115166742) (lf 7379454317793767374980)) (node (lf 8486285992611741450374) (lf 116558836432926) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127007083520195) (lf 8412670162993851039802) (lf 127007083520195) (lf 127007083520195)) (node (lf 909355) (lf 1044913188270882828) (lf 909355) (lf 909355))) (node (node (lf 11879456909) (lf 11677319175) (lf 7305658338692754096160) (lf 11879456909)) (node (lf 130304812884109) (lf 125355869110316) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535523139655) (lf 8456634446) (lf 44535523139655) (lf 44535523139655)) (node (lf 2007267) (lf 1044938477038698508) (lf 2007267) (lf 2007267))) (node (node (lf 12416393367) (lf 981902375571374166) (lf 1044931881713664038) (lf 12416393367)) (node (lf 103915996995749) (lf 8043744282121173909550) (lf 103915996995749) (lf 103915996995749)) (node (lf 48934106587207) (lf 1022421578547707918) (lf 48934106587207) (lf 48934106587207)) (node (lf 3211529) (lf 7305703364793423233038) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204359) (lf 3457357) (lf 990895282047123476) (lf 1204359)) (node (lf 1297054836638056472) (lf 112158642372636) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 12685025441) (lf 126458065109076) (lf 12685025441) (lf 12685025441)) (node (lf 13134604257418382426180) (lf 138003474677808) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 1155085) (lf 3408255) (lf 6789140494130157486106) (lf 1155085)) (node (lf 12416524453) (lf 918821190637289502) (lf 12416524453) (lf 12416524453)) (node (lf 14564270279) (lf 1035930176393625658) (lf 14564270279) (lf 14564270279)) (node (lf 2056363) (lf 6124994649384040972300) (lf 2056363) (lf 2056363))) (node (node (lf 12013723795) (lf 1089614) (lf 7674674284960909033504) (lf 12013723795)) (node (lf 96218744414351) (lf 963864884029276204) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027432137) (lf 1026938370301657174) (lf 14027432137) (lf 14027432137)) (node (lf 8121131109) (lf 5682263785514463297550) (lf 8121131109) (lf 8121131109))) (node (node (lf 102815008776331) (lf 126452159528965) (lf 7010609521500759752752) (lf 102815008776331)) (node (lf 1515577) (lf 12080513076) (lf 1515577) (lf 1515577)) (node (lf 1108004270018969750) (lf 138003474448404) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3195157) (lf 1044943974731137038) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1351813) (lf 3440987) (lf 7010456384819777716246) (lf 1351813)) (node (lf 8338730055520019054755) (lf 1026940568519524380) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8338874188302428700867) (lf 14630764634) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074083391570215076) (lf 1022435875286089788) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 918828891648401540) (lf 774706006386376734) (lf 7010609509406131847194) (lf 918828891648401540)) (node (lf 12550774955) (lf 954849989938020382) (lf 12550774955) (lf 12550774955)) (node (lf 13758980291) (lf 8043744298613848326220) (lf 13758980291) (lf 13758980291)) (node (lf 15906480301) (lf 6125039685380314759180) (lf 15906480301) (lf 15906480301))) (node (node (lf 810731505810817156) (lf 1032197) (lf 1044939577892519968) (lf 810731505810817156)) (node (lf 11215841098488869093392) (lf 94566456721452) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14430134419) (lf 126452293828710) (lf 14430134419) (lf 14430134419)) (node (lf 8121147479) (lf 7305586271203111387150) (lf 8121147479) (lf 8121147479))) (node (node (lf 33537051025421) (lf 94563234840604) (lf 7674692312553558081592) (lf 33537051025421)) (node (lf 94905178124558541550600218) (lf 954862085371232308) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 977398781112287384) (lf 1022413882771505178) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3326241) (lf 6789095454835348815892) (lf 3326241) (lf 3326241)))) (node (node (node (lf 598057) (lf 3359083) (lf 6494001593950499291158) (lf 598057)) (node (lf 125906229502117) (lf 95668115193886) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377247941) (lf 918836583800078394) (lf 125908377247941) (lf 125908377247941)) (node (lf 8781695141208057757862) (lf 124809335406672) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1187857) (lf 1035914782559158279) (lf 1044953871141240858) (lf 1187857)) (node (lf 90671650296583557193433100) (lf 86869875228702) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 121509793849485) (lf 981902372551442510) (lf 121509793849485) (lf 121509793849485)) (node (lf 1657386792662171728) (lf 7969741114352389636108) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 963853893275631750) (lf 112158642372615) (lf 6936723459416915230756) (lf 963853893275631750)) (node (lf 12148170899) (lf 837765196256067630) (lf 12148170899) (lf 12148170899)) (node (lf 134705007239381) (lf 1022431474018287628) (lf 134705007239381) (lf 134705007239381)) (node (lf 14020088513050675347516) (lf 7674566188674247294990) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 34636831121423) (lf 1035926877187244060) (lf 1044949475510583358) (lf 34636831121423)) (node (lf 68723570860077) (lf 112162668904506) (lf 68723570860077) (lf 68723570860077)) (node (lf 8523571287) (lf 1022420480244023328) (lf 8523571287) (lf 8523571287)) (node (lf 3309873) (lf 7969714097152671875092) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 155659) (lf 3178821) (lf 7674638249566820237332) (lf 155659)) (node (lf 105014032031895) (lf 963872580610506780) (lf 105014032031895) (lf 105014032031895)) (node (lf 105015911243935) (lf 14227767374) (lf 105015911243935) (lf 105015911243935)) (node (lf 1777825) (lf 846767996055027750) (lf 1777825) (lf 1777825))) (node (node (lf 5033271307) (lf 3473785) (lf 127558114000918) (lf 5033271307)) (node (lf 1384489) (lf 126454441230366) (lf 1384489) (lf 1384489)) (node (lf 1035937878814244998) (lf 8043744288718243676218) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1958125) (lf 6124985642184786214924) (lf 1958125) (lf 1958125))) (node (node (lf 14027202705) (lf 1035923578652311557) (lf 1044926383752790048) (lf 14027202705)) (node (lf 8707709976289488486540) (lf 11543740460) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436465167) (lf 963886876946251860) (lf 5436465167) (lf 5436465167)) (node (lf 2023651) (lf 1044939576550342668) (lf 2023651) (lf 2023651))) (node (node (lf 14563877013) (lf 117656670683222) (lf 7674692302657953431590) (lf 14563877013)) (node (lf 103916265447573) (lf 981880384332185646) (lf 103916265447573) (lf 103916265447573)) (node (lf 5839052823) (lf 1022401787740766228) (lf 5839052823) (lf 5839052823)) (node (lf 3326217) (lf 7305757407988951777294) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597579) (lf 3260753) (lf 990896381558767636) (lf 1597579)) (node (lf 10805829777) (lf 7516831772) (lf 10805829777) (lf 10805829777)) (node (lf 1515697) (lf 14228111444) (lf 1515697) (lf 1515697)) (node (lf 130307766132933) (lf 1022424879901212728) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 42334217805837) (lf 119855693643783) (lf 7010510430214329516058) (lf 42334217805837)) (node (lf 15637881001) (lf 918821192918990878) (lf 15637881001) (lf 15637881001)) (node (lf 15638012101) (lf 102262903799866) (lf 15638012101) (lf 15638012101)) (node (lf 7584194661) (lf 990874390789013516) (lf 7584194661) (lf 7584194661))) (node (node (lf 7748434236364146507923) (lf 14227767303) (lf 7010609512704666730528) (lf 7748434236364146507923)) (node (lf 7010555477762724118670) (lf 94566456344620) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5839167571) (lf 117656066654294) (lf 5839167571) (lf 5839167571)) (node (lf 8389566549) (lf 6789068429939049660430) (lf 8389566549) (lf 8389566549))) (node (node (lf 120409073868939) (lf 8456634375) (lf 7969840213335401267248) (lf 120409073868939)) (node (lf 11511308765289616048152) (lf 8043618184630142189620) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526426882121) (lf 1022405086409916438) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326229) (lf 5903633724897170210836) (lf 3326229) (lf 3326229)))) (node (node (node (lf 319495) (lf 3244383) (lf 6125039690877872898070) (lf 319495)) (node (lf 88255274378863047984037892) (lf 126452159528988) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 55530505183301) (lf 15301836900) (lf 55530505183301) (lf 55530505183301)) (node (lf 13208400238163494748198) (lf 127555966099516) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 81604190059559036492267526) (lf 10603446279) (lf 1044938477978222618) (lf 81604190059559036492267526)) (node (lf 11745452171) (lf 8043744273325080887326) (lf 11745452171) (lf 11745452171)) (node (lf 14698504331) (lf 981896877409255500) (lf 14698504331) (lf 14698504331)) (node (lf 8523751535) (lf 7010483400919983849484) (lf 8523751535) (lf 8523751535))) (node (node (lf 954862087250813060) (lf 102263641718842) (lf 990899680899006496) (lf 954862087250813060)) (node (lf 11879702697) (lf 102266258800686) (lf 11879702697) (lf 11879702697)) (node (lf 48933972369477) (lf 8456732784) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577781975) (lf 5903651735997144842254) (lf 16577781975) (lf 16577781975))) (node (node (lf 33537050976269) (lf 94566321848348) (lf 990906279579484216) (lf 33537050976269)) (node (lf 103916399583387) (lf 963869284760207412) (lf 103916399583387) (lf 103916399583387)) (node (lf 121510733373595) (lf 1130507970409906202) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260709) (lf 7969687075554907602964) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1384583) (lf 3375473) (lf 7674593214670058078230) (lf 1384583)) (node (lf 8412526040113556504708) (lf 783713204902936606) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670172895966150788) (lf 918836586081779770) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108608659625) (lf 15571116252) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 5435957263) (lf 86869874556935) (lf 6789140497428692369440) (lf 5435957263)) (node (lf 90673421238059478307602444) (lf 95669054717996) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121510062301325) (lf 117655797940302) (lf 121510062301325) (lf 121510062301325)) (node (lf 958563) (lf 7010555458514021908492) (lf 958563) (lf 958563))) (node (node (lf 1677910037) (lf 117656804573262) (lf 990888686051000356) (lf 1677910037)) (node (lf 1482805) (lf 7822338317239982850094) (lf 1482805) (lf 1482805)) (node (lf 134704738771093) (lf 127558583681036) (lf 134704738771093) (lf 134704738771093)) (node (lf 1711436585663037500) (lf 6125057700878335901710) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 34636696870935) (lf 98964502642716) (lf 990900782826569796) (lf 34636696870935)) (node (lf 68723570810909) (lf 119859250413626) (lf 68723570810909) (lf 68723570810909)) (node (lf 8523571231) (lf 1022424878290599968) (lf 8523571231) (lf 8523571231)) (node (lf 3178809) (lf 6789140490831622602772) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 548883) (lf 3293509) (lf 7674674278363839266836) (lf 548883)) (node (lf 720663361889681550) (lf 102262903357468) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 12819308721) (lf 15435874382) (lf 12819308721) (lf 12819308721)) (node (lf 843875) (lf 127558583894054) (lf 843875) (lf 843875))) (node (node (lf 11476770955) (lf 3391869) (lf 6789122479731647971354) (lf 11476770955)) (node (lf 3288670245) (lf 10604232734) (lf 3288670245) (lf 3288670245)) (node (lf 4899528773) (lf 963872582892437562) (lf 4899528773) (lf 4899528773)) (node (lf 1941675) (lf 7010429357724455305228) (lf 1941675) (lf 1941675))) (node (node (lf 1812111379) (lf 963869285229969460) (lf 7231916398394055458848) (lf 1812111379)) (node (lf 26941189349391) (lf 837764097012875308) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535523156041) (lf 116556689178708) (lf 44535523156041) (lf 44535523156041)) (node (lf 2056403) (lf 7969885229540465754124) (lf 2056403) (lf 2056403))) (node (node (lf 7969822190145161576596) (lf 1035947767908483077) (lf 990896382766727206) (lf 7969822190145161576596)) (node (lf 103915996881045) (lf 95665968316462) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441649815) (lf 1022418280415428628) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293453) (lf 1044938477172916238) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7158066364012550996100) (lf 3178841) (lf 7969876226739257507860) (lf 7158066364012550996100)) (node (lf 2617548835) (lf 116555749425180) (lf 2617548835) (lf 2617548835)) (node (lf 1597507) (lf 14362280022) (lf 1597507) (lf 1597507)) (node (lf 128108474179749) (lf 855787289937690684) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 81000834017453136398098436) (lf 98965106622492) (lf 6936768489915630878746) (lf 81000834017453136398098436)) (node (lf 3020251171) (lf 954849988058923038) (lf 3020251171) (lf 3020251171)) (node (lf 8560262142083443769540) (lf 963882476215320652) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8389501029) (lf 6493947545257412608012) (lf 8389501029) (lf 8389501029))) (node (node (lf 46732801187861) (lf 15301640197) (lf 7969840204539308245024) (lf 46732801187861)) (node (lf 8781505959783715618958) (lf 963864886713696300) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6107586627) (lf 1026940569861783642) (lf 6107586627) (lf 6107586627)) (node (lf 7852433461) (lf 7305577264003856629774) (lf 7852433461) (lf 7852433461))) (node (node (lf 981886983952621706) (lf 954849988058529820) (lf 7674728336952530599984) (lf 981886983952621706)) (node (lf 101716906541208) (lf 918833288486420532) (lf 101716906541208) (lf 101716906541208)) (node (lf 12691760790363645214744) (lf 1022425977131155478) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3277079) (lf 7010438369321756573716) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1368199) (lf 3514795) (lf 7010483406417541988374) (lf 1368199)) (node (lf 99517145063587) (lf 8456732700) (lf 99517145063587) (lf 99517145063587)) (node (lf 97926681079912863791333380) (lf 15436054630) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407277777063) (lf 127558584090686) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 96216999387275) (lf 86866653331461) (lf 7969849208440028119066) (lf 96216999387275)) (node (lf 1417261) (lf 963857189998084126) (lf 1417261) (lf 1417261)) (node (lf 12249124497688531386436) (lf 112158240014412) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7449927759) (lf 990879888347234316) (lf 7449927759) (lf 7449927759))) (node (node (lf 10256777027746147745798) (lf 1026922978548154426) (lf 990900780410650656) (lf 10256777027746147745798)) (node (lf 797232803100295312) (lf 117659421818926) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12544308436063486623812) (lf 1022401787203895308) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 13872496543863466033208) (lf 7010456380421731205134) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1302559) (lf 12080021532) (lf 7969876248729490063420) (lf 1302559)) (node (lf 9224227824150619963546) (lf 981883683269722164) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224362949183415074970) (lf 124809334964250) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227943) (lf 6125039689778361270292) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1384581) (lf 3482023) (lf 7969786155846221561878) (lf 1384581)) (node (lf 88859811084653856798556166) (lf 810734799580200990) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 56630687899719) (lf 963872580610670650) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108541313192) (lf 6493893502061884063756) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 3288604689) (lf 11543085063) (lf 7969732118148251156512) (lf 3288604689)) (node (lf 103915460059277) (lf 7896017206044386557996) (lf 103915460059277) (lf 103915460059277)) (node (lf 130305886822541) (lf 1035947767908483150) (lf 130305886822541) (lf 130305886822541)) (node (lf 974931) (lf 6936804511016068513804) (lf 974931) (lf 974931))) (node (node (lf 2214797333) (lf 7516831751) (lf 1044936279626022948) (lf 2214797333)) (node (lf 33538930286613) (lf 963865983540903982) (lf 33538930286613) (lf 33538930286613)) (node (lf 134704470204565) (lf 1130488178395004942) (lf 134704470204565) (lf 134704470204565)) (node (lf 3162371) (lf 6789149494732342476814) (lf 3162371) (lf 3162371))) (node (node (lf 4228112411) (lf 14227767324) (lf 127558114377796) (lf 4228112411)) (node (lf 103916399665325) (lf 12483264570) (lf 103916399665325) (lf 103916399665325)) (node (lf 8523472927) (lf 120957017284640) (lf 8523472927) (lf 8523472927)) (node (lf 3309881) (lf 990882087907393556) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1204357) (lf 3227975) (lf 7010609506107596963860) (lf 1204357)) (node (lf 855771350710796430) (lf 981896874993221660) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564833) (lf 1032270) (lf 1564833) (lf 1564833)) (node (lf 1892579) (lf 846773495223779376) (lf 1892579) (lf 1892579))) (node (node (lf 13624270987) (lf 3506557) (lf 7674566195271317061658) (lf 13624270987)) (node (lf 11879653543) (lf 837756399626174494) (lf 11879653543) (lf 11879653543)) (node (lf 5973286981) (lf 981886981670387770) (lf 5973286981) (lf 5973286981)) (node (lf 1958059) (lf 990873291277369356) (lf 1958059) (lf 1958059))) (node (node (lf 10403094675) (lf 13690830853) (lf 990888685782564896) (lf 10403094675)) (node (lf 34637770711055) (lf 918828889500385324) (lf 34637770711055) (lf 34637770711055)) (node (lf 62127843418185) (lf 981902374027870294) (lf 62127843418185) (lf 62127843418185)) (node (lf 1728691) (lf 1044949472155140108) (lf 1728691) (lf 1728691))) (node (node (lf 50031738724379) (lf 125353252077668) (lf 6936804530807277813808) (lf 50031738724379)) (node (lf 9002857885867424759956) (lf 12080234548) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108004270019068102) (lf 1022425976996937748) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3260687) (lf 1044942875219492878) (lf 3260687) (lf 3260687)))) (node (node (node (lf 303109) (lf 3293529) (lf 1044953870738587668) (lf 303109)) (node (lf 12013838499) (lf 1026938369496236060) (lf 12013838499) (lf 12013838499)) (node (lf 13624713411) (lf 126458467762266) (lf 13624713411) (lf 13624713411)) (node (lf 9003074085041039229124) (lf 1022425979681292348) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 774698310208405636) (lf 1105948) (lf 6936804518712649908250) (lf 774698310208405636)) (node (lf 3959775267) (lf 86869472296990) (lf 3959775267) (lf 3959775267)) (node (lf 6107537483) (lf 112158508171340) (lf 6107537483) (lf 6107537483)) (node (lf 8389500973) (lf 7674539165976971395084) (lf 8389500973) (lf 8389500973))) (node (node (lf 83418980840616371656237060) (lf 1089648) (lf 7305766425083811184672) (lf 83418980840616371656237060)) (node (lf 62125695688745) (lf 981879285088993324) (lf 62125695688745) (lf 62125695688745)) (node (lf 14295916739) (lf 119855089909850) (lf 14295916739) (lf 14295916739)) (node (lf 134705476960436) (lf 5903633721598635327502) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 18143888236557) (lf 86869874556956) (lf 7969930285327948841008) (lf 18143888236557)) (node (lf 34638576115755) (lf 98964100202548) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564384969) (lf 127558583762966) (lf 14564384969) (lf 14564384969)) (node (lf 3178785) (lf 1044917586854330388) (lf 3178785) (lf 3178785)))) (node (node (node (lf 335889) (lf 3359079) (lf 7969714098252183502870) (lf 335889)) (node (lf 125906229436579) (lf 7895981169550786134046) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907840311491) (lf 1032304) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143297191) (lf 1022435875957178438) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 711647915559436422) (lf 963857187447488519) (lf 1044942876024799258) (lf 711647915559436422)) (node (lf 33538393350181) (lf 981871588507598878) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912724082885) (lf 112158642765900) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449731119) (lf 7231862344203410636812) (lf 7449731119) (lf 7449731119))) (node (node (lf 118208171548823) (lf 954875276826345479) (lf 1044949473497317408) (lf 118208171548823)) (node (lf 3959840787) (lf 11677859886) (lf 3959840787) (lf 3959840787)) (node (lf 119311307530437) (lf 846753702403866636) (lf 119311307530437) (lf 119311307530437)) (node (lf 1007675) (lf 6789122473134578204686) (lf 1007675) (lf 1007675))) (node (node (lf 2214846491) (lf 954862082686615580) (lf 990910677894496316) (lf 2214846491)) (node (lf 33539064504365) (lf 98964368916532) (lf 33539064504365) (lf 33539064504365)) (node (lf 121510733455565) (lf 1022408385615937568) (lf 121510733455565) (lf 121510733455565)) (node (lf 3457325) (lf 7010483405318030360596) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1646737) (lf 3424627) (lf 7674692293861860409366) (lf 1646737)) (node (lf 127004935774371) (lf 810734802801426462) (lf 127004935774371) (lf 127004935774371)) (node (lf 98531217821732469624815622) (lf 102262098214970) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 893003) (lf 7305550241306580729868) (lf 893003) (lf 893003))) (node (node (lf 10805715087) (lf 963864887183458348) (lf 6789149504627947126816) (lf 10805715087)) (node (lf 103915728511117) (lf 102266124582956) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707800064226900869260) (lf 119855223881806) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 679987) (lf 7231970430594467725324) (lf 679987) (lf 679987))) (node (node (lf 5972959257) (lf 8456355847) (lf 6936768496512700645414) (lf 5972959257)) (node (lf 93091568007182266614972436) (lf 95665833754670) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9002984002601856041108) (lf 1022413881966198798) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3416479) (lf 7969741115451901263886) (lf 3416479) (lf 3416479))) (node (node (lf 4228112399) (lf 15435874332) (lf 1044953874765119568) (lf 4228112399)) (node (lf 34638576082975) (lf 117661435084876) (lf 34638576082975) (lf 34638576082975)) (node (lf 14832836817) (lf 138004279853088) (lf 14832836817) (lf 14832836817)) (node (lf 3506491) (lf 6936723450620822208532) (lf 3506491) (lf 3506491)))))))
set_option maxRecDepth 524288 in
private def p35468 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5aa0b4c05502d1038e02980e281bb014c06e40df80a6037a061c0430185031e02180c6829701140a5416380aa058a0a7c045029d190630e86408c8b187432246698c3e19a2333c61f0ccd199630f86648cc7187c3314269808e09a2138c04704e109b6023826c84df011c137446b809211aa234c04908d111be024846e88db01242364471809211c21e9c76307a50f563b183d487af1d8c1eb43d98ec60f6290cc7592431190e30e86428c8f1874323531d8eb24c72904c7612411219e02b88668eef1ddc00d532f813e1aaa996c4910c421114390532b9d4a3ebc0e19042a6531a8c16982d10e4215162a28547006d4c9e35186a1014a4a82992c6d50c994c8e221848ea643027c06f531f8d76092c174531d8eba1d6c6a1531b80b2168298cc53b0afd4c5e786902f0392451298ac1bd03923b0a7f1cfe51e5214347f15313a27e3d8c28691408edb1d643b6502b8eb240aa93fc72d0d6e1d9e3ac87668fbf21dc3ef52138386370a856d0951fb2070c76447698eb21da2849c2bd24253b1e8498ec703863f5a818d0ad1ffa06f487f502b8ece1dd693f8774905321dc4144f0fa0623c3c0e491469e1301140218049205644f40e48f089d771fe476681c321311fe60de81c91d751db63b687f8a6231644390530f86da1c82986c24b1c0d4c2e1488e16a5ef4bdc034530980d24bdc05b485d90ee2172983c6d50c951e26442878900d14c16418822510121f1a96cd2d900d14b7603492dd04994c0e42d888d11354c060c38086a5ff165c10e52fd906e1ec644887b090fb226443e8700a5f70894975d2eb0f694be641c87a791261e9a97bd2e70f0d4bd63e1822a8f431f9c42987a0a5e704540aa52758312058a3c8d2750f214b8e5fb92e318c94bc639a887f911a21fc380483b910a20ea977c7bf0f3322443cc52ed90764bae44287c2a5ab4bac96a8d22a5d7179c974c5f119f94b9e4498790a5cb064c0858086a5c710045b148f387ce0f8c47952e1821a021a96fc5e70bd633a296ec7cb0f0d1e2e034878b10794b6696c8788a5b720ec96cc88510594b5e025803b011603a4067825113431e743e6c8850f99267e4cf89a1010d06de0818086836b06dc01581b4a5ab17ac67845838a861114246457b8af61c242c152d3888a10f42bc52d186d60da49535231821e021a451c75f033e48c2400c80b1001219643b88648eeb228c3fc875b0eea1be41e152cfa44a2252966d2a10d554b2e08080de88f311e432552c98e160da42bc845d006d4b1e81781cb22894b162578086a413132429e85df0bad48163b1920507b248241b4836b25554b0e3e292c18f1601a2902c7630d520b4416992048fe722143f947f790a61fda95cc5bb25714afe32e867490d321a434652a98ec61c7c1b4836b255217625e2c549006d225e3978bc48eff1dfc44b52bd8a321baa95dc763059a10241eb52b98a76168a95bc70b0e3e15f2421c8a51085488e3b181af099e488c95ac76305a606bc1ec52b3824a06ca958c12502d54a7e1d3833b08694a2629f8541006d2efe3b1929e94f72efc53d45a78ec64a222d0c5a70e221682957c75b0e921b543ba46518c2e19425dfc5f7177d1dbe397876ea55b0a8c14e864090cf187c31182868f071e0c433868c90971a3444a88a510cd1e063c0884a908b226442252ab899e4aa62668036a54f132c2638036a54b00cc0d952a390c622a2950c6210c4600da94fc40b07b54a7694c929b913a209e43b8826a5331ad428c84bb015e136a94bc6e9252b225c44c8870a527482c43752538d8e494a948c6cf251f1d6c3ba528d859a0cd2945c61d0d8a494a944c1ab241d4a1e93f88a290c7223443152858d1a212443b8868a5071ac43b2c7590ec94a06421927f914a225293ec2850dc20a2293dc057050a1b8491a478b90da1e2a93cc43d091d0e96023829d047609b21cdc39b0e160e9205fc04305fe02fa93bc7a724eb224c3e052738a86174a938c0f1044549be09181210e4149b61b183d2a4d7129429552698e261c7c2cf5265a4ca455424c915aa25b448414d912ca4cf458c250915ea4cb126c2509152a4c701140c68086a48f19742549246a4c3187c32f86aaa4bf1cec1cf525d847609aa92dc39f07361cec1548674a4b30e7c39e863308d9495e14f829d061545268a48499092e452a8a4d153093a452292ad159092e4542929c763058e1aaa928c195096a493a923c057248d493e02b82a1010d493608f8146a4970a6c1d65249823e06340a35247851200d4248524580b212a40435243825a010c0a492418a7a06ca91fc301247148f608f8391028d48ee91c80c10d8e0c2a91cc043017d1f2e44987caa46b0a7491a5237883210b421191a6a46b015c11d82889037224440d52338a4e021a3b6c783112a1db2918c3c90dfe172a917c4b3010d48b60d5922b88164882914c1a5035200da913c5430ec21764266848ea44b22943fc52238e3e1762339c6730bb148863b182c707ea0f5a90ac6c12429487e1b183a28c7f187431f521d88be00da90dc2670c3a119c32352198e621afc1f68766a42f229c3fdc8990ff5485605782eca4270d6c1e15211895e19da20bc30b082e0e72415c799112220aa907c5430bb1483639286bd0ecd482e45288a2a413175c38f83d8a40f02bc0e952058bae19ce2a4854b006d19c633880850ce5) (ReplayFast.packedGroup 6 0x128c448540d858a1aaaa05c2370499502617d826aa80f1afc3b55405831e053aa01c2c707ad50061b583d8a7ff06140b453fd81fe038a9fdc09503654fe604d81b2a7ef07b47b153f58e4a1da29f9c3f126731cbc99c53cd8d724f329f8c7950f554fbe16683daa7db12fc26e53eb8d7a1daa9f4c12502c94f9e39e8720a7cb02bc09b81d4a7c701ec0a453e1896a19e29efc13714a51cd612587350c514f761f1886aa7b70fd49c853d98e5e1da29ebc74510fd4f56161830ea7a70b0c19a53d185861aaa9e7c45f09fd2c7e35e8b1ea79b114c31553cb84ce0e8a994c363265249b29e4c3cd0e414cf639d933ca78f4ca41ec53c58e9e1c829e1c73b0c7d4f060498036a77f1afc3b253b388124eca9aec7250ec92f46398935c96771da43b293b107ba0fc435686b717a22cec69a8363058e1cec20bc267082e0f4a2abc5ad0aad4ef634f937aa777060c0b153b984ce190258fc6bf163d4ede1b183d4a76b0b4c1eb521b8e72486a9d9c2cd26f54ec61f787310ed11e363c68894a75f1bec42a52c3a586088a9d6c7890f394eae21e857ea7531c9497953a78d520c3a5efc18902d12ec65d88bdf07c232ba5d8c3ef07d22ec2966c2a105150f460d781ad07a24b329d2c07f08d54e8e2be857b0e7211aa9d0c53b0af94e7e39e839ea73b11742bc539b86c60e7a9ccc3030d554e5e0c2816295232a4462f85f718314e5613386c50c8d19fe33f8764a7270ae41e35391858e0f4a9c7c3630e414e3615c83c8a7171adc9c4c72d0ec94e1e04e80e4a70b0b1c9bd538385a64a229c0c09724714dfe12d830aa4871324921537d913e1ef40e9537b87e649b29bcc44108d14dde2049344a6eb202c4165373805a0db29b8c77f0ec94dbe09b81d0a6db14f42bc5287a50e1d9a9b5c23f04d120d641a889ea6d31b243555367887a12329b2c767259e0f129b1c53b0af1035e16780d706694d861518284a6bf48ec2d0535d87de1d9a9adc72f25e54d6622a881900d1221e23c8753105e221a232c6c308ca18fa9abc09b01b94d563bf8888a6a704949a8c18702c54d3e019848ea69b0abc33b534b866a0cdc1658288a6931f9c3c35347831a051a9a2c2cd07a54d0e04d80e4a68349bc0a3533f8f0e1f9c1a448a58d72229299ec26707394cee9408766a6731afc3b353378ef21e6a99ac15726671ec43bd44678bc2119c29d85bb0e7215e2998c09b25954c9604d80dea61304940d8530786a20d3c04345df8bbe14f42e852f38d7a1d92964d2cf078d496608180e2a48717742e8523d86aa0d4c043523b824a058a913c5a10b3e151c0b150938a861742452c4530c4d228e30e863f0c861c1439d82a50d560bc41344899855a19da449c10101c5224621e8490911b15942e3488b8b5a1d4a442c36b2591220e01d93089103012492c487b897e228a339c7610ce521de021923a88f31d3423c487580b2489a436c61726491fe60e587f890d71d7c8494869809a4bca42fc617260d216e0c6923c90b30254921464f8c2e193a1e3c75f078d189e30a8626827300f409c464b8c2e192a127c03f049d094601f8250849b00fc12644578082115a22ac04108a911660208458816b00ec05a40b1807602c2059c03b016502de01d80b682af01340ab4155809a05520acc04d02b1054e0268152827b00f409e40cf8096033a069c04b01a5034602580d081ab012c06a4277809e09da13cc04f04f109d60278274827f00f409f445b8082116a129c03f04a509ee027827a827700f409d447d80a211f223fc05108fd11ee028847a89070144241448180a2120242bc89910b11e36452878c905f229442f401b90da006a40ac86d10291f6643687d88f9f21b43e7479590da1e523f2c86d0fc91e7e436879e904321b4417481f90da2082409c88510251f5e44287d68f6b22143da47a9910a1ea2405c885103d1fb640587ec8fc3202c3f0483590ae20d23dec8570f79215643b886890a721dc43a443b911a10ea426c88d11151fae44687ea906722344194841911a216a404c80910a920664048818906320244204823901220c2408c80910451f9e42987e68fb7214c3ed47d190a61f423bcc8930ef12036449881086c322441b0477791221dda401c89110991fa644888028fab22443ea470191061c023c7c8810e011e3643d87008d1b21ac346443b901a10ea1b0c7e906c101a63c780688f0f1e3403447858f0e01a23bdc78500d1006e3bd801a8efb1df400d47798ef2006a326c6170c990f0e3af83c2878b1d7c1e243c98ebe0f223b5c7590ed548363ac920c8b971d742e546298c2a18a2315c6150c554c8e02c9322a643014c990527580aa49d2965c0532595160e02c8582a4f70a7493d527d80ae49f205fc107017d4ab630e92aca4f3016493c52b180aa4ac2907c761241d49ce3b09272a4db1d8c936525d853a4972924c0452491491e1519246a49b0114926428580ae0a12143c057050d0a2602b8288851b015c146449180b21242249c0590925123e02c848e891b0164246428b80ae0a2a135c04704d517563b085d48ba71d842e943db8ec60f6a2ecc7610bb117463b085d08baf1d842eb40c580860312060c0430181091e3118246888f1884223414d808a05320a4c0450291051e022814681c3014c07040e580a60392335c61f0cd5059602a816482cf01540b3416b80aa)) (q (ReplayFast.packedGroup 6 0x8ea299143004644fc24c9446804712540118ecf0f2e51748a0849d227a10f423484f5228922460958095079a06e23cbd453228651748a0849d28950e1e1b383b680531f5413b4023a28e0e1c01190f3008e510c24a82a928d644f4a138591005210f4a3280868b2318dc236455f82561c822aec03309190e1e1c39146888b045409d4387a8a6450c1c3856722890e1ea299143070e44fc24b944a870f1e5ca299143070e1c4432c8595112218042c04387804643cc1549443008e49142a69453228612546f58ded0abe516489e849d2282040c7b1855d088a1c841c3831506360a148814445888a1644246438786de1e5c7ef802321e601941c3912f039e50fc09f87a90fc5157e01190f30552514c8a18deb1bda51ac89e855f0c6e1c84446c23f04d9157601190f328a6450c6f58ded047e1c842ae91448f2f514c8a19469004643cca299143288612546f58ded0f2e44f424b9147227e22340a48399855200c49378399134318d4136488d8b2a171a3cbc0230f2e43ca3e6c29d05091e5e24a9147055206ee31b8678804751b48a382e1111a008c7ef81bb0546440c11b9453228615b4a21806100ce12540a4814f0066047c1b7846921360934269808d0f9a4fc20ddc04528a6450ca218495248a021c89f8027092e44f42b681488047451c44682e128a6450ca2184950f2e45140e781c3225e426c0119103046e51ac89e8f090aca06ec7b1808b063626849228087227e00a424c846909d245024d0d4532286018403382af0bfe44948a08379286e09344d080d28377514c8a1856528860184033849500a6026c96282af224a0de412687c90f9a1ec43c985ff2282126489f843d0ad611a426981bb001e02d29f8c7930169008ea21849500ae0a8c04380231e12125c89f865d091d1e5e8a3888d28861e5c11b910300ae0a8c962946c8f2f4fc48a3888d05c2510c3cb8379224a0abca35913d28c24b123cbc06500c2019c12687d10f5a1e5ca33c139001e02c2a30c06100ce125402980291ec611b4045862528c14fc6170854d27e2519c89f849728b244f29f8c06500c2004400a93f0a8cf22348a3944300b20b84a3892c5227a0194a3987ab28cd51ce03080670f2a1f3c05b844f049d51c6032806705460abc8819125046e0de409f9451049951be2cb8166911b451c446946da27a51ae24e945d228151a62b49144a877196433a488d85c2510c0308067092a50ec044800f0022022c0468f632136040c8a08499227e10f4a2c846d08d21894269824f0f921f343d88793016e2234a2fc11f0291223624a9453228610f42b58fdf228a073c89781bb892a10f423494532286510c0328deb1bda22342c285970b2216542ee90570e4205541e6812b03ae06eaa1dd453228650eca2f5467827e0dbc1bc83b72249517ea2f849508da11c421e9465a27e12642949140a8bf01f4170806100ce1254312945f09a602d43c987cd049e08dc88185292282126489f94638cba19daa2fd459092a11a421e913f28be12647b1810322815186058824f0fa21e5aa2fc33b014e0324088945da8a6450c2ff9144a8b3514ca1d9142a7e302c49f8813aa8a7127c89e84a1228212548a284e928a63d8c081852aa8a7127c89e84a1228245142749147093e44f424d913f087a1254235863721e61894250914100ce123c29586490cba042408791031d9e445411b831b05c209dca29824ea89302540605443a892450c24f913d288651642b19144a8b351248a18495228e127c89e944328b20204a2d857d2892450c25086052281516e3198678a8b3510ca249143093e44f42b99144a8af02840d95443a892450c24f913d093644fc21e849508d251248a1849f227a1284a21545584f2514e3ea87c8a8a31f443d6544f846e09e2a26d2e70f35512ea1d913ca8931704a2294478c164502a22c4950932127489f93672279510e8a084e92289510604580d2a87f018403382e3068d50f6045806500c216142cb905703f603443ce87b502aa21a40898fdf287315a40a45437892a37ac6f684990a2e128489f9143228e016493c843d091a196432a85850b22165c82b850f1ec615ac390943728720864072809f013a1aac317846d287715948a25439809201940309343013604ac0eb80e1006e01ec08080fd06ca08fc88a8ecf21e60b8405a87930f6a21a47ef856d029550de6f68deb093244fc2509143092a10f42468591228e49e432c856b0e42165c82b85850caa197402c804900ca019c18a94392136026c0958037046a0b2ca1b83310fb6040496582ad0f72075c0438869031e3f7a2b5c6330ad611b2a1cc499227e12848a18495087a12342cb9057228e49e432e91030b0a19240328067023207c40aa87b90fb609eaa1bc495093244fc8a392790c92197413b9102a86b024c07e80de8deb1bd437e9433a51e50c690b83c2a85f025ca16c109018150ae152826ca52f4a5c3b25429854e09aa962c0492589005e96080690f6e20440ab801708f5509e31b8470a84b21343aa54238e7a4a242bf54218cf64a3aa0fc11902a5507607680eb2235506e04880d0a83303e40778f5ca373128424e91b8a82f00f4020803f1fe53cd601e80411e6950562508e6897932f245f187371a312f26394872b1791504e40487baa82315142d152a38e924abc951885ea81f1c4c38f85a29123) (q (ReplayFast.packedGroup 6 0x1c943b34441888211baaccc49500fe203ca1f84d30181565e2c68154a8c7045c1bc81388d030b8405a42ef8102020ca3142e785ce1a0417741bb895e06ea976d2ed0b6d565631a83a4ab27013cac8c7872b1f1fdc1d6555f82e2557a97cd2f90b6d563614c83acab1700bc0705439831e50e2ac4c291046e0942ac3c2af054e1902ac2c81f2582001423d551581ee5452190c09d0642038293bc22524ee04ea9b3c4a326cd48be087922eab07010424f92c0ab0312ac274857308d13a2604880ce8ff31fe474481c11d295576aae81cd0382355aabfc6a30c3a188caac80c100fa041c136830aaafb16346df557b881e06caabcc09b2541556635195589b27364c7018e2d06f6365aabbc0eb1b1155661889559061d55d66c8817b1be955ce18c8346aae305bcab7c11502a555b672d849d1cd14c2e9858e0caad70054126556986f6502a6d1c17f02ee368aab3d2c12acb1eac09d556381fa024c06e556182fa557e08c81d904461efc3d88152aabb37340df8d60aab707346b74d5d9c5a07346ae55598c3a188ca15555781f603b46c44d9b830604740a44d93aaae366c1ba8d92aaaf0ddc1bc8e06aaab0204130814eaaa710e49ba555189de030296ec23725b9553eaa781cb0382363aaa7cd9b037a3732aa6c0f101f2359aa33c7a728cd552e2b984f508dd54fea9f8d610392366aa9fc1cb2a7d5526012806b018154e6387871b0b3e36446f98df11bea37bca9c5547872238c2aa2d5310291550e027804b1af9550604980e0a4af495c144553f839a3552a9ece290526385aa9dcdf3037a374a3fec8550ffa0f22a9cc50b0b123382a9bc18b029d54d60ba858b2a67055497ed2fd0b6d4dd62c49374aa1b047c0a654f7830653da718c61d0c465432717ce311c5e13546ae553180560302a97c17102a954b640a87b6aa5701440268db6aa5303040158146aa4f1c3c38d861f0c42123c2d255258c3e188c1444def9bde154c6fa48b78c3a18842b2846c916722cc45b8086aa4713a4a90c4ab08d554260229508aa3f38346d483791c6954760c6814e93bf542c4ef551b914e1fec1e255199bf235ac0e481bf1b4a534c6eb551785120cc2a8ac78929d5544e9a48346aa230e94198550f83520694950550d854e09b2a85cde31bba0de46c85509823e025495055078ad25012a82c6cf0e864a3a9dcc73b27714afe25492be8f171e2c2db53758942142c23d93750a45540e3c387f7249554063478697066916e624d84390aa611fc2dc94ff903e20f2a7ec24306d953ee1d294e529f31b1431f546f831251baa7bc11d028d53d60c48597094e171a95fc2a3257d53ce21e846ca9e316dc22c94ef902a20f2330c661051153b62cd859d0e4153ae3e18228a9d30a8414454e7823a060c0b354e5847609a2a71c1072471538613683a505521992a6fc36905a20f4aa6ec66b26c2198aa6dc647055218faa6cc6c308be191aa6bc6c7062153560d793b4a9a7063c92654d18e4e189aa67c0ff26ad087e02a8053043d532e0d592a929952f1635482d1178a1742a66c4c90bba1752a65c1ab29920f6a954c71f2551532635482d105a619caa63c74f2651531630f874f27cd530e2bf84f50af94f9e29d93e688f3185c23c54c1a502172a9aac76526aa1d4aa5fc0310509221e3688617110d52f60c38168905f20bc44a54bb913a214c37354b980f6058a954c5d9099e4aa2a5bc5430b3d52d612d8b4ca9671d3c2cf52f58f124bd2a58c6c5061d52be2d381ab0d520f6aa56c09507ad52ae0d583d4a937526c3a954a9a51e1a1c1e154a78e9e198aa52c7830fb91e3e42a878ea9470aa413854a185720f0aa4fc33b0dd14e26185831106aa03029c1c71f28e24e0c1ec521b8d8e486a5b3c4c9099a11aa20bc6b12712105c358949707d21d943928b66a92f1ac43b544178d62525c20b4b4d86c6487c1ce818d0291105e358876b0eca0fc43918725082e2d325cac6370afd2bc613386c50615105e1b18af1172a0b1c362841690af215c438549d8c52526c3aa4b4d8e4a1cc45a6549b90ae2222a4cd20b251d525e1ee876a90f31f8443c549586260c3c12d82c9006d524e39883e30ecd4ee636293b8a6531d8c99454918e5e1d92a47c03100560574a08548d863e09d2a45c379049952260b394878252049c390548588f6520e40887a2901703bc05987931016143423d5481859651fe141947d8dc20cc2a3dc1b127660372a3cc56928d951de2a99475822a04f2282c68f0d3a13fa27ec5050d2a13f2a39c4f909ce1aaa982c0f9260a148aa38c36905a20f629f8c497087204ec9f88454a8db062c0a4546b893e0de4a1f824d0fa2205aa34c32b27a151963628640827f03c401d8177027e1eac3ca92c1000e02caa30c7b10faa054c13a81d7062a0372a2ec03b01ea1dea317c62f09d611aaa2cc655091d514e32c85950921512e0e4813aa88f045c0de813aa88b1cec323544390221eeaa1fc55308721152014c0290f9150f60a9801504e9177e26485dea86f1c0c388857ca7a31b1c9e853f190321eba94bc12524e944fe3589296a27b0ecc21a44f189e214aa784c2af27c11e5e0bd81150b1a055a011c023222a1e5c0879141093a44f40838ecf02023d8c0459437093244fca29914328865114a1e91448f2f51b4011911528860124a2e9141093244fc8a382ad2489) (ReplayFast.packedGroup 6 0x45ac8d98f090b2246a4804829522fe088c83980630c9219748d587bb235e585c2c683a90b711eee019855d233e0a648b591b31e1216448d4829522fe19748d5843900620a3c9cf865b0c922684804822320e6017c70e8e210f76171c0c991132abe1c840968b94aabf088c839805f02562e5685b81bd2abd1eee2ae919f23660a648b58031051e09b431889a104d20a548bf822320e6019c03181130056009c00f8e1d1c4216142a2847f172a1c84408830f02561eec85b815503b2444cae6c1932b3d4e7e019855d233e0a648b591b31e1216448d49009052a45fc111907306de0d9c92d865d2356585c8d792ed8c0246c2784c55d1e120d9c9cf4f09804e007c018802b251215748cf91b3053245ac147826d134218dc2b4857e972b00c416182848abb46cc013801f006200ac2ae9289051e00cc70e8e2125da402478491ab095249bc8bf829122d6573439e83830cb2514c5ca8674ab9b57dc13689a117294bb60a1960e9e13088c839828f1e120dbcafb91af0b1a0a3c2ae854d044641cc033806300be57dc8d783b703224bb48894f09826215742a6822320e6019c031828f022604f43d788311e1246a41c391af0b1a16da1c3c4af006638840ca92370ad657dc1c383a3298a18dc33a4f098226018c2ae854d027a1eac40a822320e6019c1478e210872585c22c91af0c4a065491b84b52bee19d41c394c48abb088c839806300be0a3c08980330aba46acb01836f06ce46ccae690091e120e8c2c891a92c2e46bc0ca9237096a1614ae38233222656d4b0ed2eb2c093c26ae690092366580c1b7855d2356088c83980330e7657cc8d496171e1246baae6d1b32c060d9c14780311c3a388409183952b9a1c84b0dd17f2c33196c14456178b1a019c03194770aa64be2b0ac2032869519e11594670f81584e30191b0ac2313d48d856038aba580ab07c18d076d53bea7785b6ac07088c83991ab051e57dc8d7806300be044c01583b700f606340c89009222658143df87b12b2e58060eb95eb2bf557de0ca83b6ab3b11fcace8458a4df197414446618b0a12322aed6030cc240242ae95f68cc30a3c0188e1d1c42063493783b72b9a19848bf455d851e00c42ae917f051219748d9455dac0246bc2ae8585044641cc033806300be00cc14891b322d616448d4855325db4bb4b02560d895246ca2aec22320e6018c02f828f2c0a1f043d3855d0106128c1db91a906de51dab04c4a50919580eb00828f2c060edc04196090ab9582e142917eac131c2438182230b45581e9928f82ac0b08ac11481c92b9e3bb2b01c7090e06387471083830e7645ac148917f257e46cab00c22320e6018c02f828f0226009c00f8195094e021c2e382330b0a444c0f295b52bff4bac11455f58386578aaf9c4af08d948de2b49236abe309a4a7c826cabb3070c77681052b2b13d40605237832a12d42e34223851e48dc8cf818704454f8608280c0a46f46cc1478031052a45fc144865d235600cc14c916b1c3a388432d94872b2a1cf42c891a908720dbc324811d2012019c0318113246e46bc2a9813d0f4a206c2c4847ea46f0a648b591b31c3a38841478031052a45fc144865b290e18d49f047a9837a444a111c3b7030e46ccaf8836f023a402409290b702520a3c0898027003e3874710822322fe0a448b583830e9e05a4af995f5010e08bc889422386de04748048125216e018c02f828f022600c414287a9222606f409c87a70f82088caf581dd2bb23e0a3d4c28f006249f4142836f005648dc20c87a9040e57f607f80de8f530c5408e9009024a42dc031805f022600ac7c193d303e63a243ce87a90272070c77695f9820a48e2af8d1b306de0474804806700c60a3c089802b1c3a3884afc94870e7657c433a55fb81be3e0aafcc36f023a402409290b7024e044c381839f2bea57de2189112abeb018c02f81bd02721e9c3e081df044557ce0338063022600acaf8c07f095212cc25a84af235646b48d791a90aa604f43d58815287e134c26a95ef81823bb2af6c1290062521c1c189a0abd707840ed9073024a42daaf4c54d0aa611a48d455e7887a128c23455e581ea135405955e3811a02caaf0c431233d577e24c847aabbb05c40ec92fb02a9576e3fb87b8abb30ca48d355cf83ae07849f4d4351f0515a6ae7860f222616ec2e2854d27d246c42b485ff201246b407c956f20e6575c85b81bd022e49daaebc12502cd55be88982290f7e1ec4ab755d5812603f406055d38b1e11eaae8c2a924894fa60eb81df03ca4fa2ae7c60f222616ec2e2817702e24024839811d02cd4fa683993e9216d23c629e85d291db23c44768086ab9b0a54148919f072245aaae5c09510ed572608f9438ab8f007c0138086ab8b08fc1b655c3803a00940434393a4de05221c1c39307061c82ae0c4990a16148aa33d2e728cd56fe02681d9258556f621f846aab7713d42b28468ab73014421c9358ab6f0e0c136414b82960e141ca8720ab6b0794a97544782ee511aad9c09701321aaa004c03d04561f043e187a70f12002409d55b18c6e11aaad7c50f03d203422c8c4af0b21539618f80ce853b0a74a7255ad8a1a0342ad5c1ed2835559e01e9566ab5300f40bd84a12acd569e1039434ab4b08449ab55a38116135405a53e983124fa2ad0c0fd2471567e0218105010d5676406881cab37)))) (q (q (ReplayFast.packedGroup 6 0x171c2c295b4826b032c8b59009027e04d409b824d0f523bb40e190b723620494096812b20e60c4c1cc804d0a9a00f411180310066387471085532bd246a4274846d235a189431980f509421c843c287cb2b12586a3d4c02b004e0414060844d235e154cb0891a8889b12d4ae6424d826a00f4111802b0066444c0de81c9216e3bb48d881250f5241cc0268399032246bcadd91a9049a46b424e8880849b0424277942f10ed06462a995e909ea46a209fc0cb22d64024015813f089a41cc0c89113037a072485b8eed236209348d787a91342128424f91ad235213a4a1649a182de013401e822311034b043e296048f53039c07c944909de46b2126d1132b9e05bc089824d2abe06543d9919f0f4e0de409e424d82de571c073956e8323402409f844d20e6032c8b591b10322571c12683138c0646ba126c10d235a039c0b7804d007a088c08984a125821eac09e83792bc1064680480cb027e113483987a91dda46c40b7804d22d600f411181130062064c0c891af233e0de409e87ab0f9e0c4c126940b003245fc3dd926f23551eee24d88808627088c05592c10942181c8d6430986121a5c18947a982de45ac11181130056009c018959f020a48e40c8887705ae467c1618379027a1eac3e7940b2c1511360138125216e06f40e191131dda0614acf413f80fe125425484b3096a12bc8d591ad235e46a40bd839920e6049409f87a9216d0e6625a91af02f612bc8d484a9235610e425991ad092a01fc089802b0b1a0e6440d87b12bbe056eacb850d0f7504fe01e82230056049485b81c31dda569c0608f8309a6497a065d009007a088c0158027019641cc09290b7089a04fc88981851342496c0ad81c31dda46c4acf81052b4e030427795d909523e0c26991ad235246ac92fc0ef2b71496e019854d0b2246a42a98f09ac2646ba0add009019641cc4d08387027e444c0c2844d0446044c0158027003e056cab391a901ce021c92284b3235646b49f880f509a657ba4d0ce1d1c4205ec0bc91af233e57b4240c599246d0e1e018925a82b7032c839813f2226061422690090446044c0138e1d1c423c2496291ab01ce0144ab3413f889a032c8398125216e04a48048223006200cc0de815b235212bc2c886372b620e1c2a6826d09a60dbc39e813f29863bb20add009019641cc09290b7037a05dc22682230226009c00f8031134212048d684b3010e06240ad91af0aa6496cab380f101d64fa4776525b80a2013c8d5926f22fd12064d0844d019641cc09290b7201203e492d91af031212d4240525b81f206f40bb8223022600ac2a9956724ee012c3dd49a1a012032c8398125216e06f40bb844d022601fc03d80e724be46b424091af0aa6077c93b4481a01205dc2b480cb20e63874710844d024e402401e8223006253d42e391ab0b0a166402894872bda1dec4d0925b0a16206c3248480a4bf039c09290b7037a05dc111811302063e0c02595670f2f154c8d785ff2361113606590730066387471084950f2e46ac78491a9093e46bc066c5970919032e8048e1d1c4203348d58f092352032c24f91af022612748d684a90706444ca1d81e5093a46b4030816f020604247c18eed0392022c22687c1044911360e4806125ce1e9c059844d28950e0e0c9810d2b8d032e7108e1d019a46ac78491a9095240240b7804d007a088c01380310066032ca29943b00f6039c3bd87890f621e4c1c1952d2226567c08680ff1dda46b47c195a305ae09a4135836724bd0e0e0158027003e00c470e8e21246e15141c183b6a877007c019943b2489557e0c991132a5b044c0f28152a87712a42e0848c8197388470e80cd23563c248d484a9201246bc0658625287618942a984a902de044c019952d08b6203c3d8848d0b0a055aa96c02b09a6030477684d5236218148d6543b8aa605bc026803d0446044c01380e70ef601a4ab387b11032116c2a3911303923bb4a11d5cf02a54e7e03d83b68a8f01ecacf810d1dda13548d640cb9c42387406691ab1e1246a4254900902de01340a8803d0446044c018826d06de0d9ca3b87a50f561ec43ea92c101ce151c92d839f0c921974384917f025e054c13d81d70196581a2a3c03104da12a40198e1d1c4219d432c83830a8e1232976c02b004e007c01894229e1312a40158027003e00c401985910c6e4a2413683670e7a50ec39040cda01205bc026803d0446044c0158027003e00c4019879725da46bc06691a9095e164431b95b10a9a4a24136836f0e7a04f42be94c30f5613a477692c1172b03d48d640cd8b1a05bc026803d0446044c01580310872154c440947706de09b43128459101e203440d87b1019a1e12440c58d009a088c089802b0f4a1eac40d87b12582033623d959701ce03343ddc1d72bf51e5e24d8497235e0e1c8d445b989de46c22aed44308fd0e1e25a80310066164431b826d06ce0e1c440439982de0134111802b096612bc8d691a928ba5664776422380620a3c033822320e615748cf829922d646cc2dc84a9096a12bc8d591af23520e64804961706de09b43128796873315748cf91b3053245ac14a917f051e00c470e8e21073116e62ae919f23660a648b5829522fe0a3c0188e1d1c4216e41ccd619073116e62ae919f052a45fc14780310b720a223cbc55308721e5ca9684588b7300cc2ae919f0532) (ReplayFast.packedGroup 6 0x46b41c191af1342042477681bf110616e47c1811d20e6044c019866101d657721c1c88302b6444c2dc8f8301d60e1c8d6808f023a41cc0b8811f216e07640268223022600cc44091ab236256048d495830f6e0e0a440c15b222616e47c180eb011e04748398171023e42dc0ec804d0446044cacb87b72b0622048d4488382b6444c2dc8f8301d60e1c8d6808f023a41cc0b8811f216e076402682230226129425884ab235646bc8d495972b061eda2dcc387235a040c4418eed0b725752441c08f023a41cc0ad911302e2047c85b81d901e206fc44182249343009c00f818f0962021a441c88123520104047811d20e6056c8898171009a088c3e187c50f12560c24a91af031e571a440c387235a023c019880bab0246c21c3c38723651eee25380868a4b0244ad643878066023c09081230626056c88980f9023a41cc0b8811f216e07640268223022614943bd87b1070e05548d585852b2e46bc0c784b50875149604780310066010401f91a922d6164431b814304d90e1e2548113011e047c85b811d20e6056c889803302e207641c34313892a12648d98313235511360df803b01f205c4adf43139c3a388424e84a1235211348d7415b811e048c090802700663874710818b0a4a46b40ad95c72b3e3bb4189849d094212648d991a9235e46ac226c56b28a61c82189c11f216e047483980ff1f0607b4046803b01ce0134111844d235656b43ce91b10f1205d4189444d823e42dc08e907303da00ec0268223022600ccb0991af02ea11320adcf0902b658348d5415b811e0474839817500fe14948d6811f216e044c015815b0f62565c3d4c1d703da57ea0adc15b235204748398175092a01fc026822300565174240415b823a41cc2c68175092a01fc089802b08721ea440d87b102b611ea3d4c43900820474839858d02ea013411181130ef651740778eed1f0650d40eb850b2b2e510caef408f811e46ca3c7c1f32b5915a602892f48aab16248d541918a9a154c8d491b10946579c0c884e9172a3bb22a8c4e92361151e43481d703f657ea29ad1ad0a4b181c8d844bd89da0302240ceed089f56548d8444d8ef60e1e3d883838cc205520aec1d702b90b960e48eed23620656084955082bb00acaf58f83026b040c06f40cb811a5792047d009004e023c065817702f6444c22691ae8197023c1c38135019645ac804803d0446009c00f815d235e12d42269113032a021c21d80e701fa04242c28f83235a57ac97d886920e604942cb90b72356024424c93ad2b5909363df8224832b009c2268189032a41cc8cf8379022604e43d287b12846444a0aec08f026a40241118113006604fc09d87a50f561f5440a815d09a658448d4849f287e116c22a91ab0c4a006425492bf0cea45fc324827882bb402409a8387011e00cc09f95310446044c07381092b5246b209fc54d0aa646a48d884af09ea11a2047d009026a0e1c776808f027e09348d7817b089e044c09d8703044600cc1c1815d05ca559c24d8373891a46aa172d5c7235e05ec07880e922263e0c0c282e506e646aa227c223022612542598b952acd05762c28eed011e04d40899009027e09348d7817b02761e943d883832b8e05740ab90728707044c0bd813b0f560e1c11180e72b06516c8d4424d870e088c0898027003e00cc25a856b23520934839816f02761e943d8844f010e10ec07385852ace12748d683832b6a444a227c16f2abd10ee2b485c6849b12d41c382230226009c00f8189010e039c1269567092e46ac1ccc56929e9093609290b7011a007c25a80270312021c032817702f2444c8cf83830a8e03fc91b91ad1f0616142cb91ab0872202a09fd0091c3a388409f816f02f605e483991af233e1204a43413f9dda023c09a90090226009c00f80330276093407380f101ea03a488991ad1f0612cc1c18087235e06141b991ab027e0b921b9d0730f4a1ec4089802b2b2e075c06f42e5804e007c019948f09190936776808f026a044c804813b0f561e543d287b1070e032c8b5803d044600ac013801f006200cc70d8e1d1c42559c24a824d09a60dccad4849f093646a48d58469251204fca43872120e604ac85b926f011a45fc058823705ca006c25e84d7104a10ec29a815686e74024065916b026a3bb4047824d09a60e1c08982232ace125409d87a50f6200cc8d78373235211a42b291b086e712540198e1d1c42125c24e91ab235a514c1c19487222654b483942dd89a61254312844f08d646a2126c3870226088cab3849502761eb43fb87ab0f2a009c00f80331c3a38840598013011a022c85b8f83024a04b409590730e4209348d79453235612648d68103010e06548cf83792b19093608982232ace125409d803d00661eec8d5813f8cb2123a047c387026a032c8b59009007a088c08980331c3e386c70e8e210a9a04fc8d7817b0aa615542a891a9236212bc23684690c66134c27491ad01ea128496087850f12220c3d592e7105a0b9416e813901660dcc046808f216e04b409587210e821e3c29286d10a4504fe2a68135019645ac80491b1096a00cc70e8e21027e41cc0928189216e171c30194f50b3217fc88991ab290e46b40bb856b0a16077c24c91a909aa4c1209fc16f096a044c301911301e2093409c8379233e0654b0e813e849b12d408987a50f62557c09fc6032226)) (q (ReplayFast.packedGroup 6 0x18a43aa83750ecd4f76a4992cf27b952861ad83df294100260bb8008a8d70a64a354003809a000a9e3c763278d0f463b183d0910b1c7c4424535893e14d2a47c2992b1d49de0bb9276829706340a54bc585a62f12a3bc0512b094cb602c932ca4bf1cec92f4e2189423882a31c1712b191e3e077878ea8b71a44abf545980ea523a9ddc11d27751bd634186f482af05d40ab455180aa1542a29c17928c5149607785248d0303cc340544b81de56b2a21c0ef2b5d51060ba9596a87f03bcad1543b852255a2a17c177289550b60ba9476a5db0a64a4544f1821213c28d9c189236518be259862e8c5712ac315414382864bb2a13c2a72b6d06ee15481baa4df0a8c937540b8522502aa11c6af29a150763489558a83312a4a2c44798dae11e22b5c4af0ad550260749440a7e30a94a0453e981de50729e1c0fb28312c7e3588b1e90db1d24436486982de21a242fc74910bd216e022885aa75b024cad053958316517a190c10106414e3e25194f2a60b03f4aa048b7895a22da97dc73b27294be62529322a4f708ec93d5279894649e292ec04724b918ee1b3863aa5c3072480a525f84ce4e5427a94d6a4b720044508768a46f0a94134522f855a19e28d9c59902cd0e560c6814f072a0e4a0aec46902ba11b28d5c4a101f61dea8d4c109018d467e39c864482af163408c8156a2ff083499246698b1219a4a7f85b68cd31624285847a802f1d3c3344003802e561400187b702ad45ae13493c304d5034e00980d29f07143c0fd80d49e1312bca134e218a1e148a70fc1810f112e5602088130f12003422a49a1820e04fa443c10126ad220e074808b0a1e56bc440c82b0a45202e08484ef28911f36347869f06151ea63f287c48f2f040c0704795855a48ba337c0a301421aaa274c4e90aca579a25ec1090979198695682888c770d9401b462b89d618ec23545b984761f322afc673035a00da2aac6bd097e135a2a8c18525c114d6a778454888b1d8c9c7443b8976135a1ccd2950dd50dce310861f0e361c3c2cf8337894a123a197c32f15b22b0c2f28ae0865f0cbc67985ed1a490cbe2f985e919fd0c4e19b869f065d0b96161834d2a020c3a16ec89d10ba18aa113c6210c3a11b2111c0ff264906463818713073d056e082813f812a48e2090c74d0b5a221a061c49d0872142cae9408f82de111200cc08f010a020400c85850cc200642aa80190b0a157a00cc2e5024241cc08e9009011e044c00c91ab018646cc15482af02b645ac8cf91af06f204fc97c813c827f023c8d982a322fe013c00c91ab02b646bc06182e5024241cc08e9009007a049485b8085044600cc0c8813f2bd21e1477684d325ce57d2094c0330199030e8d98033024241cc0948127062646b403082e5023a402409290b7011e01f4111811300560a8c15482af22fe45ac8cf837902b646bc2a8813d0f561e543e7940b2b120b5c16e95f5093e3bb48d484ed0185056e090839920e500660909073011e020404280331c3a388400c849b092e46bc8d491b30ad610ec2cc94868033023c0ad8051011e01f401580191f06037c172812120e60474804803d024a42dc11181d7040e444c0de91b12586444c047807d005603e407885b923590066288812120e60144172811d201200f41118227003211ec40d877b01d603bc29a9112844f0144172812120e60474804803d024a42dc047807d044600ac337847b087246cc8d482a9055e45ac8cf837325821e1c3d587d128c6089c0e18eec86e7023c03e802b01de03a41b9466f824241cc09290b701220144172811d201200f4047807d0446044c015881d10361de43bd843901de03a48d48373a35a12f477642e5824241cc08e9009011e05e4172919e8243048404780850b0a02041b98661887646ba2afc08f006602142464481825a157a1b9c1210b0a023c04280330b1a0dca09dc08b09010486090813b0c22444a2a8c08f010a00cc2a995e90aa246a22dcd5511dd9120607480b2824346b40908173233e023c172c2af23650576361864082430134047807d0446044c015803302ba402408f8121024642dc18982e50b7205543db87b10706517424091a88b73023c03e802b0f51151e17a86aa82b7056c8bf42e581de3e0c07a8eed011e01f401592392a820b0c43b82a923650576047807d010a088c089803305ca03d40778eed1f0650d4aa081d7062a05543dc87b70fb6207c0ae917f04f609d43248019091e46ac227c50b2bbd0b96026808f00fa00ac2a387b30f6e1e9c01e822307064b048d4808f010a044c0198499236646ac15482af091e45ac8cf866f06f257cc2a6813c844f0de4a0582d724710576047815b854646ca09dc04d011e01f4111802b006605c40ad90b7025a04ac08f9009007a04ec8d680f906264b043db960110d104ee0ad90b7023e40240b8811300560574172952f0f661e9c09d854d0f2e46a4047808500661544234415b82e2013408981d92a5e1edc3d887bf02b605c41134387846e09d21c1c041093a4b020adc08f00fa088c0158033037a06fc8048eed23620484091844f018246a42778041235a03e418992c0811f088c0898033011e047c08e90b720e601340ad911303b205c41c391ad0b723e0c0758383235e26840848eed007619848d5858f2a5e1edc9608497101646a2330c15b2226023c08f90b7070e) (q (ReplayFast.packedGroup 6 0x4e2ab71c05500a60852b69c34d2da55b866cd85a0adbf0d94955848b24514f162a193c4ab630d34ad856dd82be08b492d56db806206c2b6cc2a306255a46a43816a85970b2cb48537191164dc444456d78a3252eab6ac18702cd5b4e1618af08a9f1ca42a7549ba936508ab14d50d029a0dac1ea54af8ebe0ae425d9628a8431ca445252a985460a2a43fc1ab255252ba43ec75910fa21fc453889b284119be33781b88dfb0f9415c86b50df95b4690b9504ad9f02549f056cd880a4a3aa19c4010dba0af4a1956cb8cde06c2a8dc19b0806546c94743718c520dc43aa47f590421fd2b64c54f10fd5b1e28c91e6ad8b07a47c6568989825a22b61c01b0f895b0634f830e8ab3226c4198558a84350843b256bf88be111a1d5c7290b6a0eac3ab552da9fe54b42e8566787f610d2a54d20b244a52a2422c6172ccd194636a86508cff21143bf867f2b6d5af69648768ad770d6cb5cc2bd0791540e14d9502ad6f0fa43b456b586121b1413656b3ace64a7c374533987ce4ce2435c3e310d5565e44d938aab1b09a4ac69596ad470ffc9ee47dd8c2e1f72af7c7070c3a49741ce541384ba0c32220d5ef088217622fdd4130bf557b6b5195ecad3b150c3b085a3041e5a7490756b1837a4092b57c047008a0e8aaacc1832ab15ab60d5957e8d131d6c34454998dba4a3a400c89524165412380c6cf0d624a1a37ad49911291a26344870110fe200445494a88d131a2437a525b843a086404d80e090d7496c43556ab811603a405a566f8cde59bab2cc66f2cb15aa60e78eb2ad4f5774a6e56a5891e1682b51c049008e191aaf6d5ed2c75591e2979646ad433b3489a84d522614f5e11d830c8efb1df413a48a18c2e4f5a3f6c7ed11415a7e02c854529da04baad9d5b3018911b6280846d0a055a76955969b8d421c82b4cc1ab29991bf637e83c8ad2f1774b2a52ab86ca4aaab4ac63b0e415a4e28a8612834306840cd8a4cad230a0caaf568f83863b5ab46c1ab07ad103e166840f07ad5a2e25d8854ad131b7c42a56878a16192ab42c19f2c85153e3a9854f28455a0e354830cad0309d43ec87b6acff1b343744287810a0a1ab3ec6cd0e8a1932b3dc85d2cb959e625d85128d0b148407886eb0d0a136ab3bc03d0082156ab3ac82d1026115ab39c7450ea9202636186428f8f20243e356498c2e5922b38c07b2a611df63ed877ca61f00cc01a930e8877146421d566f890206c2b36c55322c1036606c8110acd70ae417556698a861c82b33c6d70f0559962e08196acc71d3c97c5661806a117cac0488b8e52222a345c5cb0d160f1a2abc52f0aad597e368965289a3027c268565d88a6508a00cc019037a072485b8eed2cb702540dc5021a2620724810488b8e8e222a43cc8790dd5596624081b8acaf020c0408678acab5334a7f9228aca7146437356518da21abc229851910af508c42b86e6ac9f06f4862564da18a543480d564b833e2b82ad8c2c32b7256c493d830aaad31994ab4866aac931d3443f54ef86ca53bab23c5ad0ab159162568468ac8714c426085caac833db40fd9062a9df0b14a77563f85960a0c123563d808e010c184563ba88a58dc3205639805e00cc0d8446d8a4e11b2b1bc4af08d1334e35986af19a54f2e39d93ca8dfb1bf442a56358f7a0752b19d3ad04350bae05786c105d558c625d84dcac5f0e6c1cf82a50e7609aab16d0271e0a072489c562b8b5a34cab14c6c110a9589e12d8310ac4b417c0fd8f68ac473d840fd9054ac43073c89c561f887e1342b0ecf6b03f64182b0dc1e503d23d0ab0bc18d28bd584e0e29096ac230b1c1b183f707b14af636892bcac1f0b341eb54c9a9924aa41ec463f83be42da27bc73b0c7d139627284f70d5558362989604ac17431489581bf1df55276357949cac0f072c0e68ea0ac0b12fc2e55603ab660302b00c1cb039a3a4aafdd4f3036557de9c48095062157d608380c6abdf10fc237521d8da61ba231fc6c30c7e487432055ed84be00daaf2d5e522254a9601792a4abd710fc23455e9a12a071c76455e59dda06fc85b55e180d2208c29155dfa23e40440de90bcabbb01642458036abb30a841435285a50a172aae7c109027d573603f80e0ab7f01fc24755bb8146025428055b9861e575418955b78a62172aad8c30f2baa4f4aad7c05500a60872ad6d5e70c7e56a625494daa7bf4f7c5f055a39a82342c2f28d30ab431794696559f86624b2c19c5599a4d249d42d455978cee1902a6dd4db0cee18faac6d581010a12bc1348640ab131904908864682431ca40905585a9924aa41ed521d84be4872ac0c64729b609a2abfc2cd081e0f6a346c4bf0d1a2154400884910f555be04a80c4a8530d8cab7811f243e50a41cf556f86c62d341358081054e05241cf5569895219e29bfc2c526fd557e370949f0661556608e8164aaa352f40b48183073d550635b872d0c514aae38f8367255617622a5c5d30baa152ca96c4cf006d53fe2a484cd0ba153be12d8246a46714a491947fda9de51c23eec2bd0db21d7c3fe46b98d72185412582b507d61e0c3ee9214a9eb12a424654f38a86490aa15c6c729ae50ac18754ef805a00c40d954a5867a0ad4a5282eaa9a300b41629388a95b02bc1f58edc812f031404b94ac8fc31f844505287a50e4a3aa49c6b10e621d0ca8288ab1152229c42e884d0efe) (ReplayFast.packedGroup 6 0x127c0c085212a0531ae1de8c6b24fd31a63b9873d0e12490c63483bd0d6e1cf49c5889d10a631d4b298c889a6b308c2f58c0e98d70fa46354d2792762faa176c2ed01e60ba2684c2992a811bd637a888899b7101454a4cd7880a26c2668cbef27662d62648c7090e06167a63dc3e5161d31ae39e89f6984b0fc41f38a0c96e34ecc4e94b398bee100c5f44b2b8d6e524258ec2bd2d112b8e2fb8d08948f092405383f9069a0c22510c76d251d1be61f4819b250e1be49b248258e7a30ac5108c430e12490c412493b87e652aa412c93b077a2094452d35b113a2174452493b997a0ef441287092716227442e893b2486229466b493b8e120ef449d92431811209651083bd0e12353469f86af2486336c2298d090876209442088a492771abc229893b26b528866318a138bd6306a4eac10f0a5524ee94d843a8cfb5a1c37343bd8e7631341de873d0e7630921ded66b0e762d6c1de8895241659acbaa87432ea21cec36e928f07fa10142008bf10e761c2c38183f307a6537c1ea8a8d127624e434f82d329ba532c0d195dd25be30f21dec3bd26124d6c39d867d163a4fcc510467d8e764c24391975516565c0459c93f3148d0ef6b3597550e864c2439d872315c62dc41de966119450ef650989d5148e1b7420083bd0cf92dc6984873b0e464e14b0883fd03321d9433d86b1251e229c33f8d3495c74c249ad873b0e462b8c3b286b119a12b8e39d93092eaa2dc4b0881ab0e4653cc3b286b11a4e17d45714b718e764c24baa966b26b62dc4a79975918f617c46484b7198d628843ba8b70965717ac9df8b2aacd74eccbaa873b2cd61034badd75d151959aebad97552cd60e9c39187430ea95d762fb8c14acd71cec625975526121cec38486b12eba227444a88270fbe214c905966b2ea730f42f58c14a5030664940566baa0a5d4c3589243180659acb7a8c7aacd708c44fe83e92cd610d41fc8b0725323052b35c33b069a59ac583575da6121c8c3b2575ba6121cec39188890efe4a0c625560d89520aa433c55698b720984ab45281ac1a4a049ad47758dba0af420083e90eea5982328c051009e1942bacd66113f9328e3b286b1194552ae20594aa877b0ef4947575787e60f5204cc0990bb15d5639d8c50aea31cecba88c48aea72a342018bf0aea34c2439d893718954d563a286b126a94cfe358967d105e1d92984c73b189d32b636886d3170124de35887230eca20bc49b4cab93e6490c4fd49378e8a1b34325967d0d621c8c3b2913f113a226c42e8853109a1b9c3aa875301f612642da8293009e1cec1b795932a8224dca814ca981364c22653c09b0361324e99f829b0ea931b66368cac98fb14f42ed85d098db31f463685f11925326e39c864098db329c65586b1195631b43928ca898db32b4ba88ca70eca22744299753193653cc636965318f95d4e2f58c7caea3329c3678caca87b00b401881b8a5bb0a4496e47b58f6a1f5ca1e574f8116033a17fc2ff13415d3639084810b9a06e217cc2f9053923c62ed88f10c265d2e0c5924cae930dac1ed5747818a55bc16983d8ae8b00ac03d81468cd3126c33457438d9a192a04cc09901895d06aa0973fa6064e2ab69c49f09421552b5bc4bf10a900a61488028abdf1c74af756618e5e5adab10c1c92c41516636196609c4303bc7104f8381de3e0a3c7c0910f1d4f360369458a78b0fe4b694cd38ec24f12399c733279919463a48650914b1ccc45247358d62334a35dc6bb0e69509e11f9426ab2700fcac9573987665ce2b90c34d2e415cf603e8678ae77496c080821cae730aa41cd573381065cca92fc3f924bd1a1607b8684adaf1b44b6b573790a6594ab9ad56f018a133c907573380f614aa95ec6b325795cc621e846aae5f1b3c3734b238d662c8aa99c1752a65527ea4f8af0828b1cf42bc857d08c60512b96c53d0bb6174ab84c1cb1f795a2e2be85810b8611aaac3c6bd2d15529eac383b6a4bf497c13394a7059253642179708ae57508cb9384490b5615e2b94d145039a3c32b93c7270ea55c9629685d8ae4712b42c04145828a021ab90c2c306155c7e2fa8d22ae3b1d3c93c571b8a7616ec2d085a30e061d3c93c857e805308dc0148250ae331bec2e55717833e5812b8ac5eb145d5c4e2068218ae231d3c3708664a73f01f49cf570f8e9e12242cf42f185e20bf4355570d8dd21b9c8d58752ae17085c10c840d26095c2631d933cae0f17c463c529f8d621d9444d884d0eaa4a7c89f57058bd6320ab81c5eb18fd5a4e3a986e70b565a4ab77c6c3254e5bbc01b57018e12490aa58c2c729615bfe40191aaadfb17d42fb8cf096ff4ecc5bf56fb8e9e168ab7cd3b316f55bde28c86b30dcd5bd63679652ade71d3c2a194ff091618042cf56df8a861d843a793c52dbe167ab59c6cd2d655b7603d96dca6e31ac49b856f19136213444556ef88be13eab76c3eb2dd70ad419e82eaa5930fa4b5b819b25910ef6453877f0cfe0ef43b455ed8e7657b2b64c84d0e521854b64467d8a6219f29e2c61f2789529e13392fb09ea0c2243ec6e1294d1db645386f58efe4e2a341c12702d50f0e3b683c28cfb21f433e86830dea1d92a4dc72908a6526a2a7c6b10eb21ca43b296e5113a226c42e884d0a9d5ba6aee866aac8f1ca4b2356e780f60d5a5a6c3630746047c5a6562f885e58bab72c6150f1a))))) (q (q (q (ReplayFast.packedGroup 6 0x14f4016952ca6ab1c949aa454ba9fe48a42a547ed87de1ffa1c0c3ef27621fb41c05491808e5742094c4a7025251ba768ced11d4a51bc76a4015827a0054128493b86c624eaa2ac6c504ba5342a18c05500b216a2a00d40115212af6a1885f50be22af2a18cad30bee33b29dfc7132b3123c629e972d0bb631f42dd88f10afa15ec39c93bea8032fcc0d59401043e24fca65540188162fca99bd33701a14fceb78935aa7970d3418648f18b7653cca7b924d11e2168403d926aa77f16ec93994f30a8656f404184a3249a32442be4549a5421d8408d87210a9214f4a5a8036870b0e14a6247bb80b21eea9d4c0ff27274e7c21a537d86c65d5a984c20f252d20461f2939281a701a43c488110f3a034c23e46dd87ce0ae420083c98dba3bfa1e1c3c90f020f9498497170ee60f0a984c2b907ca1d74b8b86c10df61a32981c6bf07e21d9a96fc1c91df94b3e06e935727694b2644a88432c0921e635986d3067a21e4175529f8e9e19da90dc11b0ec21a842679694a33f1d84b4d85d88d1314bc3a58688a057133caf6484b8c2a1adc425927ea043187c30e86749dff40ac77f86f328613bfe94786ed20551ffe358876687930f9c35f82b90ffe227c0cf87670de60f226a6c66b0cca110ca7a4d0988c21ce41349581233e1a5433b84a9088d32be3ef889d0ed532ae08d85b9050a0a841ce4c89855209aa168c36905a20f6a641d37d243131c6230858096f713342234b2b829a5434a004a478d7a2f42452d20b252120961fb961106c64f2c99e921b2c2d1a1e04a80368cf71d84b3443c38dfe1bc4343867b078518a631487668feb086404d821c8e7b046c023804507411bd608d83632d5e531a314d2cf0791189e11b94552815114602792dc8783114431343bf90e21dfc9d443bd84925d0208dc73d02360efc617436180fa037216cc23d05a908e6b9f862682370efc62f87f5077a1bd41de87f52b2e0ef43fa938b0e460ef43fa86b7108218a44129423008222243ac83bf0c2a1c2444e889510860b64b648755047234241de88250fea222435b8759077e18541b787230e12252c6069243188e307c3a985b510a61b4426096432e1a215408d83c106c10b6644a8843113a214c3ac86f7181a490c60f8c470da2130437488550b960b640cc8b112c22281c0cf8bf88feb0efc632476d87e60f62399c7090e0617040af85a28447080c111467f8da6142619e913e877f1c2433f83bf24861424399876d08064ecc5f3476d8e6619fc38483bf248617dc50d87330a12209494f867f0e120efc92185f70e860ef4391938b112a482c947868725924ecc63347338eda4a7c45283bc8a13209494f83bd0eda0efc2fb87430a124d6c4448895241631ac5bd45098cfe209494f83bd0e120efc92185f70e8632245b644dda0423bfa1dfcb2b0e1619fc49d876d104a0ef438483bf248613746388c832ca232ba26ec67f0e12490c385893b0eda20941de8be711122fca1dfc8250cfe17243b687430eb60ef430a836f0e461c24921929f0d6e32ac6a6889d112a214c90584dd0d9e153c3fa86e72a0a0efc28444dd904e21741de86b70cfe1c24921876d0c2a30646038b5f0db6114c25d94af0e6613745238b0aa53f19fc3849243104a1db41de8c1d1816594462e4d4da6b659844f94cab8eb61b742008775057a4a3c4fa8cab2b0e22aa69ac23104311fd69c5889b109a2274429885d0fe9349e54485f1150931a62008a6e965719fc3b68825077a1c2454a8b2b113a2174a109243150519fe33f8c6919a317ac2f78a8498f317dc63c4c698cfe2a2c5bfc5f7182519fe3b688250e861d6c1de861506de1c8c33f8b7f0d6e3344693927f113a226c42e8853109a310463486cf2d921b9c1df87f50a13142442a4d2787d227ea668c3bd16fe20943b6938b113a226c426885310ba1c8c2f5836f0fea3062634c82516fe0ef435b87430e464a1c3678c4096ff311449bc5eb183919fe33f893716fe327c9d98b9096ff19fc49b97050bd62dfa49bc76d104a0ef41b78723126e31a42f5938b113a226c42e8853109a1fd463f4c698cfe334249bc67f126e3342510c5f116f124de391836f077a20943b685eb2716227442e885311362134b7c87f58d6e1d0c367888928461ba437397272a821d54228829701f616d429187f507592226b2e930326b519fe36e8825077a19fc44483fd17de17ac64187431441222633f82310dba20943a1872317e6222419e8aff07f24a7c5fb48898dba44fc5fb467f8dba20943a1872307e6102c33f85e70462310494f8c448cff19fc1f9840b0e16537c1ea81a3034e4dec34f892f062a1db44128703188a24d4b538c3f126e310233fc73d104a0fcc205870b29be4e141ea81a3033208c44978c690e861c8cb178435074e19fc44487548cff17ac3b687230cfe3072634c7090e06366c0a485c10b4524be618892b8bd630423b6c92f18d224ac39e8d3516aa20943a183bd0e7a1c2c36e876d251e10046934d358e7a2a1c4128c6912561d0c1de873d0bee2dd4644c76d18d71b74b664c698e7a30b2495c73d185a24ac497c73d1a6924ae49593b30e7a2fac41283bd0d6e1d0c39e8723181e1b6c94383e913ed24ae41293b318d21dcc3a183bd0e7a0dbc391870918d6227444d885d10a62134497892b24862ff461486b7227e508cb9387550dce) (ReplayFast.packedGroup 6 0x37d445b8501012600dc089813d291e1eb242bc04f1bc203ec6c8803d0b561284a61885725b9118e310861d08c50bfe6ee88671bbe08dc089809301fa364438d86a30e3a1c1c6d7812f05fe51846f383a307a61e943e4837b287604e41f28b9a90af187431182d719125aba415c61d0c4212bcb2e95f28f3f188c3108053012600dc38d871d040e080c09746b798b62b546948b891a5e2f2c64b86af2d4507b64a381ed0f3e1ada3d1c6af10ad1e7e30f894724f21844a26476d9cd2143473146b78c3e49e42888df08ab7126c70f41ed83da1874516823914650816297855a83db251c10281ed0d6e37e430e8621116e552ca618dfc8d6f18743108d592426118e6fc85732be637f20f6c205128e1adc30480c90092187c93c846300e212bc2569581264e044c08e808508665494a9e81ed1bad118e350861d0d22188423585010c1a089c2a6861f24f21c6c02580c900921c1c2be846300de0a3c9938113023a07b46ea8d571ba236ac24d803b01d2175e0ba858d0f1507b60258e611ad639ac6de803b01d2126c0f6817526665102231c71b044e1a44350861d0c4211ac280810d0f3e187c93c85d70092154423180872a4e375c7308e6b1b7a16343b68987033e254a3cfc0490e3618743108083010201b403d8193044e1e7c23546b7928e187c93c82050d6d1e7e0a284638e361c1c231857d0316571c0a3476d8d461c743b646b7928e1adc3cf861d0c423694ae8954b1bae1e8c26989470c3a1884b2547a38e361c3c2cf87a31cba397c6cf882b1c411e8e73381f50a4a1e8c4118e211cd536963048dd71b4a07142158e4a9b3f03bca0d95ab03ae55646de479f8d6e1874310879f1ba610ac72181c51b42552c733479f8c3e49e42868dd10c3a18843cf954b1cc11e7e6cf81c5085638fa35bc61d0c4212acb354205928e187cadd86b71b6e025425e9279289a1c3c6db96cd0e36187c4a38095097a49e42d4975f00920814730858f1b7908164b78da51cce36f40fd886915721edc10297590f3e395463b8f8308020ef26dbc9470d421c6c30e86910c421c1c3049581044e11ac2be860d0a0133a667485890b1636da674ce5f0b1e36ea35bc9470e1e1c6c30e861f2d0e37cc93c850f1be237e445b8df50b3e16246748cf104731adc3968238aebf1874310809509ea4e94aca56cd80aa04943435687aa4637e2a61c71b0c3a188438384af298657caaddc947023e59a42b98df90c22047cb3485730c3e49e4a2695baacd3089c0418148ab77574438d870f0c3e49e42cf811f0092187434886211cd639842c4896f254256ecb25c46b095e39baa26c50f0a223972058d44d01614f0602993c0ab4b124c25b5541823a4a82986d23909fd4a561dd89f0a4ff00aca364e5b80a6592a343c6230c42010c3434867853e0c8c4334e57811a03cc0584e2d864a56920b1c02b02c5252e18093ac817f024c05f4947aea2396a420c0eb01ee35fa36cd68703b2076c6b9464f841a0f6a326c6e9252a1ffa1decc5f077a5d8c214861f18b219345b286d90c3a314463286b706765d8438e87070dd221cc43888410efe550493f8249073a5d52326c3bd2ec21c74383834d16225be42149763073a5d5430e8c512ec21c74383839d1c590ef6ba8861f18b2251c4a5861d18a25d843118c650e5a193463187451c6a38a41de8273051a48d418a8e5707ba10ac93f8dfd113a226c0be80f710ca2134649864f09361d4a326cc650c3e31641de864d0e8a318a1ded7511c520ef41fe86990d460cc4baf8e168c9b187c62c86cd0c3a314413992350c9a395c43083dd2d990ef630e861f0ce20ef272bc61d18a25d84351871d0d221c1cb344e2da61a2eaa1dec61d18a2319472b8415077a38b2b34c30b073a2c44b348baaaecb187c311829f05115a1e6d781ed1af1592e02286230c42026c08f8036ab331ac435b8d4483430684b2589be8e7b1c7430e86230e0e1cf41ce839f27e2566265ad68707de0f8465a568794ae0f8c50c4e2daec2395c20e96869abb38b46f181cb1aba54246cb57638d461c7420e842907a55d86351841b0d3210bcbae83312ea2385c7148e572ebf0c645b25415a82a39b2a91c61d0c42548a16ec6b70e5a0b749c5575d8c3e188ca744def9bde3642bacc1a3034e4a82babc17f25e95d566328bab07c62fe2ba8c61f0c3a19c2b9fd705168e5c364e883e916315c16b828cb507e22862b82c3e707ca295a909d2131b1f07240df8d8eae030ab481056f98c3a188cacb56cd8efe49fa33ac61d0c3e0abc33a54c3a98611aa71dcd611c7613547214675895e19d2b57cd591bc20b846ee569b9b5635d40f08dc2ad2b37746f183751bcd484e9098d90ad0f1a44351830b2d0e38a2700c29905363802b44c4490afd5a1e383871d073a38d47068e5106ea0b7c57e566b89da11aaae8c56d2ba159a61f6930cacbb1784235565187f209aa72cc6cd0da234126b2ce5d1cb213546b2437d86b60f8c1be56438546219ab17c6cd0e5a44faae8c4ad044d566608e9326ab2f0a9413555818d421c6c30e86910c421c1c25584ad0a0215f42375579824a55e2a7acd8d1cae0c74714517986ee0de48bc53dfa7be345aa68ca5517c604dc68c54c797ca295c09b8d1aa653046cb579328836f12c40db422f8462496a06cc22f01b152d635e872529764bcaa55c1b50362)) (q (ReplayFast.packedGroup 6 0x25aa471d2c1100d22de1a6963c9083183c872482b808a01242dd857a8f9f015c02986a90d3a0ce23e4c7c911c217c446d47c98bea17dc4b747ad91b617ac47147a9820649aa3cfc7a9045115be2519730850f0384017802d013a027c9308287091d158608184a52b16123a2aed2ed28a2514a216c31b068d109e0f98e88877749f49e98284864b501408d839285ff15842b78720817f144428791ea80c304e405f8daf00c2002422486a10d2218446dc80ef1ae6109caea40bf817e184417f8433017d0bfe17f80bf00c2010c192879f28690bfe03080bf05fe0eec073802b0d221a8400484490182109e30484fa8777062c38e861d0c461c1c2808147064a4fc4213839c85ff02fc03082ff0a0210b4192d5571afe03bc71142ffaa8e02fc03080e70d4600ac211842d10ed02fe030813901ce0024224870f0d421c6c351871d0c3a1a4431187c905fe370c08c855d1be603bc07d8d791bc2014c04985012baa4eb49f880bf025e13ec16b8de707b21eb4a838df50f9e0aac9318dfd064a12a46f58df10b4a0eec2c68bec8f9f379cb4a8b9b07d2275a2aec13900c21f3c09c855d00c10bfe09c806105fe20ac6f942ff80c204e402e805f01ce187431182fe8f93018409c805d00be039c30e86230f9221046f982ff81de03ec6bc8de10a02396c9f88e2d05fd210603087c9027220ae4058df88f93018409c87c9105615762808d7901da1572415c7c9027201843e7c02b032a37e23e4c1391b860184351871d1be603bc07d8d791bc202fc6f383d9064a37ac1dd8bf68f5b04e46ee88671bbe08dc1b7940b0f5a1f22280c0430c4618849e0446f8e1e1c6c28085a480c311bc09c80610f9e18342ff8df88f9f03d409c860f1be50186387871b0b4611bc03080f3027218442aecde1105637f2030c7cf08de03a407a813900121124350869109fe37cc6dc8e5d1b1239942c680610d421c6c351871d0416080c1ed8dd30bb22fb44fc819f1861018603080e70aba4c946e947cf8c3e1884249455d8b16002430e811903e254cc568845315511406252952688df11bc6b380fb1ab604e42198d5888df04e46ac86071ad504e6078846f027255344158d6e88431574434413988de03e42108501017e014c4338e431c2604e43e786230c3a4fc470495091b4250ec16b89a08f9f03e4210846f0a0202fc72186a30e3a374c1ec81c1064a4a547294325864a4c1209cc0f90842188c237861d27e2382428088671c2608dc029804301264a8408980bf00ba017c07387c90f9e1eac09c94611b7104e672180432d9a28b4aa78da106f604e23d6c05d00be039ca30442181d61084237882b1b191086210846f0126039c070834d13411e9630f8621066d1086237809301ce038418a87ad00a6010c950811310ce20ac311861d27e2017402f8dbf1c2e376c7068a2d1b5206f421081390f4a1f541c344219b52188c30e93f11c1a0deca8f84211ca120ae25997008f5b11bc049805300864a84311861d27e2044c0ca87ac88f710e423d47ad88de219c02e805f01ce382c70a8dd7046e076407083150ad35a040a9446f81ee03e442089531c46024c0ca8e2480135d4400444638c3e188c14782892a7900264a38009116e39ba1c6c0f7045507b624c92c08013251c5c4882b001104ee30e86232a7a4fc4985400988de04ec031805f051e00240f6861d0c4636a42318e3104d60dbc1c682d71ca2072c2b494671add1e460808e2c8ad3002409d84630c3a188c9f8975d2a7911be09d80092a8e118ebae930a827704ec7364227837e578a0b2c1bd1a5d04ee4a3861f24f207b44a38b892a4639a407c817f282a18743108e6300a215a46b7803b0f221e143c492e70f8608940eb8165044e11bc03f84d3016604ec04480df1b1905960f6817f128e2e24a9185691ade1e4473480f9282a398c028803b0f121f0c11281d70f0a1e9c004854d0ae61e2c6d4858508c650bc0c3811302c915a6731805103da251c5c495231cd203e40bf94150c3a1884aa584f51b5211bc01e854d1af900264a38b892a4650540f6861d0c421eb42b480091cda39a46b780f92a9613d46d4846f08d600f42a684a31cc601446bec78b0f0a118c3d396cd288e376a697c1172acd15a6147861f0c4638d414a82891c2d00260f680f10f5a251c5c49523282a1e442b4854d0ae600246d4456983da03c401d89470c3a4e3c2b48e628f2307b44a381c9037e36a46ed8573023e59a205bc791016d34a614b829b1c1a551c71a4bcb855e4b125c4d7511cdd28b602a9540930f128429192db0b6d1ea63d4834692a703dc0788d5a90af05fc0b88dba8f5b05fc33ac17d1c65140607c957688c739b4abe8e6283db07b4737860908c507b64a381ed08c6140425797011afe187434c86a3083e361c19a96431afa0c645b1823916b514064a384af2e021874310846b08c6012434c86a10d461a4402980ff0f5a215c4a988b703261404962879f01260a8c33a80dc92a7251c23187ad10ae187431095f30e361c1c304857c90af03fc02984af2e021874310846b2be61a843518691031615cc9628501275a0aa4215830a8f5b18442314675883e0cc2231c9471bfa12bcb8086752d0e251c0f68d7908c637f425790211bc637cc6c881790c421874af9854d095e11ac02980490d421a4431182a30552377c6ee950b10ae) (q (ReplayFast.packedGroup 6 0xbfc19240cd895a10f40664905852e0c641c349018872125c22c48ff89aa1a0247ec03b01ea1e1a47dc1e9044923e601d80e90ef5065625e81950af523d63b18363298923ce03f807d0ced2376392872f1a21225e3928731112d23362f885f7159d230ea6695d4844f03c411348c1893a47c245dc03d00763a2a45bc0fb0f1522ceaed8158915f0c7418d91968a833e2c7c083191f310d162a0924085d30d349e9831324f61f32173c6b5056a0cf417440ab81560d1417348ad805e00cc0dc482b82360fdc1ce48018d8e0b2405d830c8eb7083c9a946e9812a57eca2446bb82ea0552346c41b27b5193e00e80552601159e077850d01a91426397933b2b6d0f2602084d5093a4d6200ec01d12910f06347869f06210d06392913e867f39dc0e48f2c85db3db418d910e817f1aa427f407986f243b203bc1c9037a3ada03ac0bf1f3a142c7cd40738eba1a32023d00b1dde072488a401d803a2512021c11b243d00e61ad94328043173c0dc401d803a241403980210086193c01c801d00ea242447e89150e62011a03ac01d0e5e23d44828047927e1b3c28440438086011c16383f529ad008601c807500ee01e41fe8405125a2484466802111ea48b49109281126900869ad889d0fbe193c48883ed0041092e3f096ec80f324fc03c8921128620049ad4079807224b203bc01d120901d600e890500e7247449f86b1008a0fa445d4049826e591a022c401078100e61e48039008a17842b38962808b01144158946808b1ce449f80450092176c2bd882b0b5601cc03b4039927e00e403a80778e464a0a03ac039127e23fc03a85e725061c944cc407592024bcc392898a807324fc44a920b00721c8c3768731120223fc94880750802092c4a8864f122d01d600e890b0bce243201cc04500920f2439c8dbb0072176c2bd882b0b5601ce4b0889b109a01d4039807700f21d0cb9382ec8073226c426889d10a6153449f86b10d9e007401c890d133222bc4a987430b0a1ba437387530eaa0cfc1a0851f03021e2a1e4c90111fe251a1e0c2bd07910bae1f38efe8043007448282b500ee00841428045008622ec1e080af05d60c64747464f808a011c08d83f3243d0f0645d813712210eae36786e885db25c44c4424b8be2249a00ec01d125a193c4a288b30d7e25244a187250e860c5401c88ad0d7624741f39339113a226c42e87df109a0f04125893f0d9e5c9c3aa913f0302230a125c3c1109a0ae43a1875b06b6092c98f83ab2d920bb464946bb8c9e22cc4a293b31222486444e885d0d75193e49c807700ea23741db88c1112a489444e8853128a22cc35f82d71292193c1dc891129420ff420188cd127e1b3c37482310676599a327c8dd003a011c024864f0c8a190c38586970d8624b448888c1113e1ef4459894507da2474490840907b606649f288ba8c9f230444d884d129225144a187250e8600743a9864f0b5a24b2327c8c1113621344a289430e4a25243a187530b56227442988b711661afc03a8021123a24f449882cd08121b843a7893f0d9e1ba4aaf833b24de0cd493485a10c9e489a46ec8c11136213444e8853128a22cc35f894912861c943a1801d06de1d543a98181007224b4456893f0b661b3c37488c3868a540a460c94511661afc9ae8942916f251445986bf12861c943b2889d10a621944a489450daa22cc35f885f124e142c373893e9167007449688b31afa23d2459c8b307ba22dc47a48b3928a250c3928043008e22cc47c82c3069a256418687ff0d8e1b1444e894d2cf6255a459c949128a250c39287430eb6010c02388f5058622dc1a6893f07f20c343ff89110d8a227444d835b12722174b6443c3815e04dc74f401d928a25ac39c811b11f60b5c4ae8043008e00741fd83c313e2255c6d58912878723742ed896b023623ec4ae894900ea01cc03b8079118224641e188b29183252446e85db003a23ec16b896b02360fec4ae87390086011c46089951b56230a460c5eb0786230246ec8fb12ba25ac08d801d0e7220ac4a482d70eb6249c36d84bb0be225444c482b911e6212a00ec01d129225ac39c811b0e461c2c4ae88fb0d824ddc1ee8767113a21744bc85db2d5a20ac49385f10bee23724bcc9190d76265200ec2cd12d61c2c3848703004201dc2e489790b76007420483db1a5e168c1068429003f0cd493e8312803b0b3400f801d268a55ec1ec497992d61c8c4a4895d25e6227442e85e70e72046c47d89170d7626224b5c96b11fe24d24b5c949120217ac2f3896a92030114024853b0b7615fa47fc045009214f42ed858091f725244bc8db91202176c47d882b0be223fa6dcc043008e0b0c1a6830d0d2a31f449a49799b7625224b0c98b0be225e24aec045008601246dc895c928f251c4a9495d9292258c2dd8961129217c44ae4963808a01242bd85db12c617ac4ae4dbb8bd6249a6dcc5e10af6182c27e4db78c2a4bc26d5c24b29593696381857e9b3f3f9c76a8d87838642826bfc2892b3d35f61fa88b69ae707c479f4d6ba1de0dec8914d678e061c442c04d5b8e3e15fa697c2cd003e00740d983da95a3426c9fb9056933f3fa4b4790a2931f453cb368fe8930b3a547ee81bf1f9125f60be901892e742842a98fc08163022c07480b12e9d25c64cf85f112e5254e4c285f112e1251e4a385e70bca25f24a3c98f0bd6) (ReplayFast.packedGroup 6 0x56c294ac5f113e94a065018a05140e10044e988bf25020d941b3871f06b21c9494489fb1be2375470589f30332176c97989f7112a222491289fd278a270c1f3938ca513281c942c5eb13e94a0692f89b10806281a92fc36313e12dee0dc8b7b006d49466889252a49f0b0c922c61d0d8a1aaa175c2b905d5212e26086d110951b7635f86dc8b7b14ec2de857ea483047c9fd41b780a606da91ec4992ba508f617a823d04d148ce0bd817f03023f6a3c7c50d0f1e520c23e52318136028419a401582f20de400a522989ea5122913c49d2cea148a90fc1152b69487604096e69f973f2c84d81c91d7940be8a2902f037a43627c1cf8315fd090e1218288a4373d9c884831b223548660d08aa4a1ab0d6c5d54e6b8106051c73550d1a1a2435426a8ebca42b10046065209838606fc7ef422d845a065a902c101010d47c63fa81b8a32f015c1518086816705f4059518b89021c849b981b8a31317bc2fb8a2a9e37179c2f58a289ddf3bbc767912f039e3f7a777cf1b03963bba805c04d022a4cd27fac07f010a0d5a039c3e500e53fce5a4840514e53e0e7c18b109dbf010401f803b1dbd3f261ff8bf9080a2a021ffc40107fe2a5a7ced12521e60de47ef4f8bab86571c0dc46c1842e5c4c070407385721b040394f8388022bba7c0c3e100713c6e96f901e9e2f0d941354f1581ca038c016807d05090f1e15e8401078d22862668e528b0f1d1c431884d1142192c2c387529e270dac0d183d49dff12a433b4eef9fbe073474b4e89839e3b2a43cc75d25090ad615a88788e6f4ab414246898e6e0d6c3444e6f85520abc1d04e6bae4615f2733c38f29ed398e15582a70611377e1ce836505092586276846882af01340ab849b26651ed611492eb12d515a61f98960801f0a4c3da879d019e003c0088568995f078c0ac49a98a1e03524d3c2a507390f1637f83c4934b0604ac849a3897e5304979499d8cb648d24cbc6bd07e232bc90a4983867a48724bac75d2d6d2596263844692370314063802b27c5243e01d80411e25240e01d803f008200f47fb8e8d09ea3fca1c0c6bd0701239625581090a55231604a81b0916312ac2954825ae66184a374c08329b5136601d804109761acc28c84d88c6f00fc020803d1fea18dc81946df80f61ba2272c40b1bb90e0601d804127d90b764d3897505ba265c2f589a885bb0b7448186bf118a0fc401d83810ece227444f87bd113620cc4138975007a398c0ea89650332132490489832e4a59da1c0c72513490dfe36282c707ee584413388252bed0b76462837f18da139401f8041007a0b744ce93c512361cc41ad838086ff13941a6803f007a0fd49d98409268a4aec48d82e906b2088c3988435074e0dfc3f5889b13461fb446244e5935222c44b286bd11ca25d448786df0bd6265c9168c6d057a10042728efe91631b8c4d486c711ca22c402080091cce265c3b084c90bba50346ef48e591ca25d42fb89a89ccf17ac4ba4e6380760104b1844e587d22312235c035047a13942354e6183de05cc4b595db2495395e079829325ee395a516c28b051a021401a848e803b007451641b7803a06da72fc01d2af1395600e97588a9300742a44e53803a486a3ddc01d0f75392e00e95849c7f0074a55454b803a152a0a2c01d028938ce00e96a69c5b0074b744e25803a5b7a711c01d2ddd387e00e94c89c2b007492f4e13803a48a2705c01d2a5921fe00e887e9c130074b4e4df9803a5a7a6f8c01d2d2d37ae00e95dc89ef007427b4ddf803a59526eec01d2995375e00e92329bab00749554551803a154231dc01d0c75157e00e855e978b00745e24795803a1e526e9c01d2a1d374600e94949b7b00749c14dbb803a4f1a6dcc01d2821151600e85449b57007498343d1803a0f426bec01d2479353600e92d0910b00744424d2f803a4812688c01d254d32b600e9288992700749504673803a19ca641c01d249d2d3600e9250963b00749224037803a00da043c01d010d2666149829b23152656149829b1eed262e149829b2311262618782c9058e06c24bccb6108022fd24b8c71b0e221c5c384969089630074258923092d705cc0a9496387de320a49ec10127511a1635986848033072c00c46d38da624f20f6c05103d90c960c783248ab701442ad496186c64ca2425c7591095257638f93be8cff1c9433f4451807e11424acc6af2cbd255e3ae8b1c926b1cb449a437d8e620df21a8c69d1a9903661a880d88fdb1cc43f645578e52155a313c2910c4d254e392933e88f7125c23d482b86c620aa4a8c2a32c310e1e1488386929b1b3c656494981d25d3a4a3c11b2735111608d8444873b046c1ce43a382360e8a1cfc11b073d1cfe08d873e8407080ca6749458272558237ec75f0df9250e16195b8927f046ca14493d8d6a529249cc2972b2524d63ac96e49263046caa8492d8eb2561a493c11b169921ae398886a8e4f1c9ca4e473b8e7658ea21dc6b30875248600e84b5055a4b9247dd44325de23ea17cc39705f102ce14d9514802713545ca87930166001c00983c8923b0bec4d041ed81f207b2113c4d5044d24661f883ed13dd245e1f496bc885b0a4c9a4842c922b3b5c8ae84d5229d244e0bf817d0ead244609294b926ad0e8608d83a0921b06f4a29490b92163c6c24d8f14921712642508f169213024c9f042ff831e)))) (q (q (ReplayFast.packedGroup 6 0xbdc355407780ee42b236cc6d92d354cfe07b933ea6e7070c0e28f04a39f1b1c162830c95a32b449b95185a01e4fdc98391a0a05307040de90289e3b43a40df8f249b4306fc78e499fa2f6473c81e4985930a267a457d53b1b4115064578541230a46d2a19c44528653c2e8ae903d03923c72776cf0b039240b2764d1b12a1e447a748cec91dda3a440e690089d93444c76481cf1fb1549617090f49e9b07a40f28f4caa4753fc95254ad82e6003a776c1c903963bb2a55cdb5227502fe34b80bea85f0cd4a8080bea5b70d8cba35213a956484c78281bf2199484e0e094ac848748d412183a0a0e741040e48f24a023404488f4f079e0e50ba762cd571d8a3f4a03bd21300ee06fc7484ec583923b1279dd11303ca41ca75fc1bd03923afa742ce851e75404677981c920213c5e78b839e862f344496d8316a5ef537c78992f69e2f3c5c1cd550f839a3bcaa83c7ab2361461618f9184a78f1c7438d93c6a9f7071485154cf8c760e7aa66d4df006d532e1cf839b0e3a151aa64c18f28bd3d1e0268f46a78312b4af5531586ca0e828ddc051009a416a7c4d1871f121e22778cef10392403a16dc08b05b53aee9e091bb2349261698a8fd1037e3a7a3b6c76d1b191fe63fc89851d765aa47e0521380ee3f1275cceb903923f1a783d6071e0e07248144d8f87c20fbc5fb4d57837a06fc7504d55a42635646c78d55037a355aa60d4c105fd530e36294daa9830e24a1954b9855a07caa56c1cd1d8552ae89c8ed7038e428a7deceaf03923ef205bc0b724e15296830914503de428a457c8af0a8152863c487e3068e0c6418e8f5aa93b072478c4345812a0d12a4ac6910d460c42a47c6910d460c3aa33c025036147868b28f25039a4782a32d023037a4322a31d16523c2072c82053a78d2a4e9aa30c68f2d8131c66568c70a8a75184a298fe8a8c358b40e681cb1d3d514eb108ed6a85f44ec7f581cf1db148168ae942f21c53ece7d99204a8a30b2407054419fd63b640e190a4a7330bcc9cc543b83863b4aa19c18f268150be0de903c9d0b07247425429abae087272cc6cf1cb131c639c8c71006d505639c94648a8f0c142a351958d2a5a0a18bc037195a111a16dc0cf06360c748ca40b185b60c5c058541180a2012c7c3437786ee3f547ed83751fb950360c495d6a39f0de48e753e5a7ca3f9203ccfd900f24442a04cf670a22454a9fbd00f23420de48b64b238d621ad459153e98d6252ec9df53e5a24e0de487a53bf8e621ffa7bec051009e012c7be4e99807a010401d8e98a22b57c444693be9cef39dc88a51fb918247ec24b91f29e8f01447a34fef85360a5c7f75205a40a3ebc0b98fdaa6d3112400495bd26d14f8e147828b230d4f068dd93c0a7c3187c3388dfca3a3013c026904e9cef03dc73b51159cee03ec0798ed29d1b00f401f803b1d19413688a81fd20a140d61a6973a9b6b077c0f2904c9ad707946da48d7854e0eda0fccf6d20c607e48a348c1893223020f3cd6b23a1076e0f381da91ab00f4020903489b3235426c88d6a1ff0a6c14990fea78f04bc649530f8c424c3a7a0c04d1e8141b60f48f3ca03b010407c906c9f13013480e4ad181ee3e220edcad103b63d3c0fc9042a6e74dcc7c44fb382ee3eca129c37904a543be14b829b21dd4dce07d9372826b026c09a51bb852e0a6c8dd9176a2fb45f48e153c1a37645c29dfc6230e4146ee14794fb230d45f624e91baa2e30a648b8506d893a4bd247cc8f90f32502280ec051009e41b27a0c04f00963d026b5c29922f90dde6b5837706f243c27fcd01d05323fe29dac25f074525f6919897ca753022ca21520582f205dc0b7905283e7014c90241e783b607cc0f381e31e793d7613083b307353a0615282ab073539de73b80f101f23bc273bcec901ea446a074ce771eba03a476440eb81d63a0407a80ef1ce53a0676980e91ecd03ae07880f901d63a0212bc25707413ece0be81711f65403602980fd010d3e269f493c31f113cb67968511201939de07880eb1ced193635887250c994e6e1b283670c7637ac223538d813648c418982a324f94e0e3709230a65f1c944d14fbb82ee3eea167c2cf265e0cca9b9c0ed1ecd4d7602c84a3010d4d6608c81f12a694d26121923507453d1e0258f46a67f03b40798e72a6770c7405845d7809a175a7ddc17b02de417a730c17102fe3eea40ac319063a3caa3d5c1191cc1115621e803682cb05dca2381650f56003440a8454a67310045ac45258d221a8427f447b8a1a1494a41847aa66b3b540e390a0a34715b46cd438b82360e2c390518d809e012c7ad510780a2013c883516fa2de468c14b9174a2df0a6414d916ea30f461c99a829323194cd68d29187852a0a6c8c353298096143424c80d2a64f0c8c98fc29f05094c2e14c94630fde1fc43d887cb2ad6054a983c16f2ae24c06aed83aca5ef4ed401b495d86d62572978ca83080a2d42975c6e30d551fe64c281cd0ff14b9605793eca5bf537c20587fc9d7707140e38e8a930b3aec4c241f3a08e426c0f08f5683b7076c0f981dd03de3cfa0edcad103b607647a2400f8636003a96ec1df1ae74b740fa8d72a5bb3d3c0fd9042a0d30a4c14d90688027127400952db88ba00da940c363250227c2968c15f04594ab633884a924f2536a955c4610c894a9e0b38214a5034a0450052a187f2) (ReplayFast.packedGroup 6 0xf1a65fd4290435205640a81c9197d52b638e8dd3233d23e602588f8a34b03b4a5640d7a4fa035a13ec27d0625407e863901f03863bf28bbd17122ee0a5c8d2560387b60fea264c7610d2a1a742649602ac9742640f89054a0b7162c2c4905aac87586c84d81fd208559067b081f5213158f67308fbb1fcd58eea4b93d9158d58c6383871b2d120022177c4a905de465a292c00908921492b16d12b1fd20de487c4e95807a00ec74a502d8ade40b49ae560f854e09a2a88d60f259d45ce92782c32a21266614b829b13320a748b955eb895657aab11c57b09564e8ab10c4af232d587618c82932a25586e0f881f720ad3d96028804b1ec95866656939d006d581e3b18409069a4ddc21a8309274e51849279426abf737541cf52efa5de08a2a33c09528cd38fe08f8e3ea8ef51dc3e2559f87d2567a99fc6c5267d57de90e8434abe710bc1ce554b87d20112731c4351cc60eda9d2d3a52891414e0ba818120a541e60be817120f1285eaa58dfa816f03c405b49cf8e2215e21efca1713da0f7c4e755e3880627c266bc9d319ae281aaeed72923a5576e52b891913a132d665a8bb507d22f925cdcd8f1735574e0849448a33b01fcb9e508fa2fa1e22612c17320bd003e8b291c5233a3eb484781e1001d272661289c8aba3100c5fb4af387e22bca634c3e713850fb61f383ed13b12da66348aa3080a2da2634c40318d1516ea2d8095283934be0d58d2e973b047cb654039973a00e45a842578766095a999c11b0a864cca90ac07721de0a6c7494bbf8d461c7472a8bbe8d4b1a942829658a00b37ec0df8d6c84af0d9412b4fbd9f7a4182742ce851ed5400677490050392443273ad001197f32fc18c831d1ce932fe65f8e7ca00320540e18f51a0020c6418e8f50a0033d5c18d90ae902b2054800831b1e652dce5b9921518e556f620582189f4f3e7c24b8fa6a94b1afc15c862883bb52940ee81e303b243620eed04b03ba42228f7c499093a47baaddd5bb223e03cc76b55bb81ee03c477955b983ce0a748c355b79fae0c647ef55b1918248025e3c72b0e522f1aad5c6a11ba6483a35cc4bb0d71568e10e83cb042d55b601696da889b0024224956d1bfa39a46b78ddb089a36fa96bc23725ad132e26580e0ab3f1ac402255258a1e142c7b25415ab1658721ccc6b10732525a9cdc1f51ec5108624c84208f1f12643c75333a736334a352c6930d4a13fa96ec4ff04ba3442836c439092e11fa3e3c2290f8e17e2772c7bf0f821e649738ee4a02f06f480b4deda66621a40aa81191f8135ce96e8d7303ca41b26e2c1df03d235da477d4151b8a07dc6f648e791de19444734b19867a2c629fdc12527f53b4e76995252235252618e8948a89f2c6c17f401381ea004a47dc0f911f54b36b0d962296371c2c58d4ff7a59a3fda9fbc1a327ed25f60bb897ca5bb066496e50d5a1aa2fe2010c0a3004126a607789a8995f05c465749838d6a260a466c5eb11990a46148944ea8eb05bca3a543b820a50ea8b8c29b22e13d761fc8f5ca5571ce49554e6182ee39824b0c4ab12c1131e26396be922308344884e5f80a6397aac9c6b32cbd55a613395689bf300c46fc442d809e10b2684c53f1a114f2e16193ca8df3100c37c43c981ea0f2239ec0550e7952d636694b49c671d3c7194e1582363852704c11b1c1138b63a78e2c9c4b046c712541583be07ac6e74da79b4e50546fd4b4f880a100c5a7558b83ca07a47a54f5983be07a47ac5587a73e04faac2c21d2b5e049401b5329863a4ca2ac0d11102f23f62abec05100963e92abdd305043555e607b80f9238115663b5872f0ab14de69bc95e70b51394e02c85951ca5035618e80d4aaef1c943ff40d581da03543d0c7a1068d55ce32e8a2caad7166410e53c98ec64f22a60c31d019d3cde3b18f36a15b1efc3cc80d51f593cde1e68e550e413b96b55833d129132fe18d8ee498cf4c842ea4b6d8e1e1c34856923896371c6438e94c08dbb142c2878f368b03016401b8cad087a160228fc51f0a3632fc5b68cc118ce1b7458d50efa1de43b414c9110aacf41448888fd900f24c1aab0c6790ce201f4151947d01c152764bc8c62a47f527481d4f1b8f1207b4526c04b1f4d247e48f95e0947b0c0491f807d04d528ae5268f1b145617c451e4a4d948a29342f28a34aabf568caaf85eb0bce33baaafccfb0be23482949d29125260eaaaabc41529ee0862aa8c68f0d2e0cc2aa6c0f901ee42eaa0ac1bd1bb140b61319414a007403c8169573200553eeaa694fb1fd207047e854fbaa9a072ca7d554da04e44e40de90ccaa9739340e08dd89fef16e4146836507390916ae2836d048a0c2a1bad02720360dd47fb554182ee406aa9dc6af0d6a2c1aa9acf1326fa051aa99d22127020f5aa98d53103be07948255531a14607c4830552d9d6607c4752552782064d5aa33c11f037150eea98946c9c7f519c71f4eb99d7247e299fc25d0c8d41ce8399164a2b33db428891589e9b3d34b20515189aa4542512c6b10d66289276dc1c91db548f6285923c9dd7072477540e9a67e03a27d4d1570a223daa75cc5111f513a4e75c81bf037a3a4a75fd43b1f9a3afc84f543ba8763afc0df8e9aa87750ec7f2550f8c760e8a80ec5192401397600492f5203a125c72e516785320a548b353f7834e45061b480369ddb3bb48a050ad8d8e)) (q (ReplayFast.packedGroup 6 0x34ea243c3f529ba121c221928b29c20c241a9922f050a19922dac71f0e1651841e083532e762234a73940d2cd116c6aea944900f632fa2acc0f52bc114c63a18c36878f067c1e342b58a320ad228eccff17ae2d0435c8d388a0f086c10c8d9b11863a5a262c3e107ca2bea23bc4290c0a514a1afc7430e96325a090c72f0e4a322a022d29b087500e601c8121008a34b46998c99131a26446798d2b1cb20fa4698835d8c2e1d6435887250e8a1ffc326889d11362194429884d2cfa192c37396730ea60a4c23a851d0a0e06043c388550fb60af415f8274808b048461c8121007211dc5b3839918ea1d2436a861707d21ac402285b119de25b44b48ce70b0e067c29885090c9a254c2ac84c509860a4c1ae835f0ef916c636a85eb0dae34822c3c6b10e921b54677896d12d21c943ff864d26aa254c44e889b05262194429884d0c965cbc45b967288ef11dc64a8c7718da325c72c86b10e4a16c49414477986a17240eb8e59186611dc2da85868daf1ac439285b10ffd16d61f486b1292e16c644e885310ca1d24325850b2e5d161e35883e919de25b44b48ce10ede19342fc935512a6227440185b50526214c8d5972e88ef177c61b8bff0f1a30421cccd1d0bd633aa090c039073211dc6a58d0d1a9e1b5c2f28d431aa211e443188730b0e048468d45879a9e177cb7b8cde88ef00e41cc8c5f08ee321463685e5194232cc392847902422184646877f0bbe4bcc639447787d211dc2c385b10d5f1ac42f2882f1a8116c62f28d3a8b0f161c1f484770b621abc1f496610ffe1c9468c45b18b0e0fa423b972d033231f425c85b10bbe14f4118840d2b5e1d44450874d122d16c635885b1113a1ffc37987250fba2e5a48bcbe3176e1e3628c94b48e9b4efc357c89d0b63219423c458787d21ac472c8d490e8e1c943b3889d113621344458d150462214c35744778d6239643ac8d0512fe25ec685874d0e4a19343b3889d11362194429884d0b0e59f432586e72ce61d4c1ad829508ee03ec2d895908ab31d64397878d0edd14be8ed858b20f90e661cc80390a5e15642f3872b8be233e22acc55907d2179c37ec5f10e9633ec7658cf68a5f00e429794010be231b43a58c81129e3b2cb3b87510e5631f429e88a08a5f14bc2f883e90e96305c7658c1a807300e448b931d125e34b46998c99131a26446798d250d621b441f4819f098214246878d310e4a4fd444e889b112a209c4148853109a210c91285cb078a1bf437b86fb0a6e14e41fe8b3712ae21545c682c1057e1b843bb880f04620d349e980c912b2332c643c5e12d252566368851912b210ec480851298eb347c610c5eb19d92d9e64785eb18ed24ce5bb85eb170d245e61d8c39186a2fb435883e9008a1b3c48b8c210ede22746088b571266214c2068b6717fe0b2c6f84b678d625bd248bc6b107d20114367972d18fa177c0cc81a509721aa45ff93eb113a225491286fd16ae2c0c20687cf069a51fa2acc5e72e0d00e65b38c6516ce2fe45b3803918be10345b282bd07fa59d4623855918c65cb43928199122d2d9e01c840d07fa0e645b3874b0a5e105e1f486b125220114453877f082d2ed636886b12ca51cae392937118e91abe2ed9692807300e41cc8c6486e3213439586af06e236da1ccc5f1183900e601c8399176a2fe462f855998c615646174bb596ce14bc2f88c0f18361566b78876e87330e645fc839918be0fa41188c870236176c29e85df2e5a53fcad78c63183e30347098747241a227444d885d104e2134b95843b25323144224933f16210e665b383990a5f17c460c439987d21ac402285e70be2304c1188c7d0bb6177cad78695099e13342a58b5317f64a8431d8b01295a58fa01cc0390ab20e645da8c8d196232cc1f7852e873300e42ac83991a2e4f7c62d9661106b20d4b23439987d21ac46318bab073230ba63fc6051d7d2eb65e18ce51a0e14bc68545598ab22eb42f89676975b17c45d68c7518fe14bc640455987d217c460c8c0f173e306c297c6b1073314bc09b85ad0ab100e601c8bf9007208c41cc8c87acea311a1ccc3e918fa176c2ef972d2b5e1aa42a58c0d0332318c62f8c1f21aa1af428c87250da218a41cc82bd067651fc5b2403980722d9e2f88be8807300e42f383518be2304a01cc3e9046231f42ed853d0bbe5cb4ad786950d5213342a581a5007239ac5b3835127464db4309814700f622c21a8d40d29a60874aea94530852504c1fd40398e961c0c1a8828300721af402285f116a52d9e266853d0bb639acb458b6729a64db2396c72f0e5a321ab3bc3ef07d22eb25d7c3ef07d22ebab3ac5e50bce307a5cdc3e9173520be23c882f2b3559b691a91948d17067c1e2c3c50d1559ae363854709fd485e2009216acd311842bf5667a532209c44e9496acbb14fc9ce421f8816087a440c0ef1102506a3e7c4cf099a1f3c01b4ddd87fa087e0d5821f1bb9596620593849d971c943ff889d113621944268eca878f1004b6883c6916f060424d88b69d97217c2c487529d273a4c7655655a47e455aa56c2b90492265a867d0cf038207147f550cf9fa6072c8525029a19e40a489d543388164df26d0d15d1b42438aa14c76328654826aa78de69f970a04a3e476f87d21ac43b74e979f96482476781bd1d2d425e38d870f29593b2e7ed8ecb0386425a90bd499242e) (q (ReplayFast.packedGroup 6 0xfa4579451d87d2485a1a8c3510a39131633e84c5176519f61f583e107de2c5a327c4292369103e207891907de2bf2325c31d202116d62c4858f210116c67ca9083239646c48d291928b5b02bc09b85ad1d39161e88f90bd037e3bca2c0d12b2c9e406a298d01b2256072477d4509abd207040e68eb689873bdc9709122890f26141e5931688f31d2c29843c3a592291a1ccc6d10cf90d461f783f115ed0bee37788788577501c9fa93eb16410ade63f8984849700e420582fb04965a6415b943303320d441e182bb07e20e642f585e5166d0e661f883990a110f0e9bd82b308f20aee1e185e505750f0e1e18cf088f311e424385eb2b41121e67685e71a0d11e69d9931d129a1ac4a4b8895108611e426097190f0511e69d984790bce24aa23ccd0b165e19fc5c0435188f20d4426183f1168217c45994479a766121c23c84c3a5aa350a243c6d71a3d11e64a68487098617c45998d2108f22e1a261cd41168211e45c9448799f62ca45bc8479867a1932207cbe507d62d1a15bc03904620bec1259699056e59d460885eb18750ade15b8371167e0fac5ea437187e20fbc57c42b798621b5c62385f10d9e1d2c67e8cfb17762ca435f8725277e227444d885310662134643804919c5092e01c82fb04964ecca19893b03320adc26186850c9e14242f58d3307e22cda15bc371056d0f0e2f38d0c8733179c59743718bce179468685b11a150ade15b83510be2350c1f88b4086a333f41f88b28856f1b5c2438581144217c45918cb916521dac3f096ea849700e417d840b0462092c1a882b7081e1fe4a9a818d2bed0ade118840b05f60d44b7184e507ba0adc1b88d3319e634b45e78ccb166e4a749df43719256130a15bc3dd0462102cb7184e5056e179c1b885e51a0d0dc62f28b230a6608c420596e309ca4c746868d0b178633045978bad0ed61d1c057889d1136217441387df2b7a0dc49f696ed29ee34042248b81130a1ce4abf86011ab50d4606280c7275a00ac03d92a6856f1b5c1a883c2849700e417d840b03ae06640d181a70356092ca6f8399098611e401b8437056e142428e83f10bd62cda28ecbcd07d62cd2284ccf107e22c9a261cd2316660fc428e4399833216d417d81ab0732130c6a189191681130e96a85f107de2eea1ccc2fb03561b5c0d583990787350c67f8ccf2cce2d021ccc1ab06a10c5e3708334849700e41e7842907ba0bec0d581990816075c1e1824b0a3a0adc18b84c30a6e161c6108b230732142496a43998c9e51fc1cc45879a664cbc6654399a5aa17ac2c38398849716d436b864b28fe092c243cb9319fe333c15a8b408497160451085f1164632e45dd8b2904961daa1e1c039081608c4ad783dd05f655bc0d581a7034606640eb8037086e0adc243950d0bc6557c1e185e70bca16c468643c38d5e17c46678bd71a260f0c5a046af99722eec67183c316510ade28e8317056e1a166108d2c856f2c8c15b82bba5aa34ca15bc76b113a209c15b8cf319964a6459b42b78ed6226c426889d10a6209c39286cf0bd61d0c5dc8cb712da25a459389a3015e1bec29c896312ea1a144898229056e0aecb61464f9646193c6788b8b19920ad459a464f8ed622743ef864f171a332cb758b368c9f17ac4998cb72dd62c9a28ecd2319ce2ccc66396671a3d121e20582312b5e2efc21481ab034e068c17d851d0c9e1b5c1ee8b23090e1c8c6228767113a214c1a886b919fd121e5918cad006e0f3c1ee81990ec64f24325947d0dc20a7432d848725561b24355843f0afe04c4622876b113a227c42987bd03aa1abc2f886b9976a333a357ccb9015e2ca2325c64b0d5e4ba46a146af8dfa1abc67f451d8c9e14722d8c7250b61193e0cc85b58bce16d432787250ef9193e2d885e70b6b179468645b18a6617942f389a319811476118840b0a9e56bc5df81ab263a069c0d182fb1882253435c8c010b621ce41a8851d172516c66208cad079e0f743b193c9195a00dc2c08c0127d6227442e88270b6215fc2248461087633eca118cf48b6355bc30084870ca641ca2c0cb3f172233f415a8ccc8a9f53dc926807b24b5121e2e1860129a631c49b48d6685f7102c11882c7270a0fd491593db1e26537c385871d06b20becb03834d05d2512421a95cb00a61b1c153942727ee49441db845f0dc21ba223cc96f0bd6264a1acc35527250bee91682fb125e30ea18bcd310bd633ba17dc40b27b648ac11895af27ee1c741ac870b07ea537c789922d270a0b1c18b962908f24944688854f260a02f42438cbf043a316c04180810c9e1d1c21a82fb29b2310429985e71a9e24d46a2454f8d8e50aca308477279d121e98280bd197e087404180810c9e10d417d94d9090e179caaf874718ca14cc49a85e51a01121e623874b2abe3114611854f187911e62f185b128a50c5e20593db245608c4ad793f70e3e1c74389870b034e0fd4a6f8f1308f217849ce83172852160223cc40b27b648acad793f70e260d640cc83f529be48b498e93850b6216d4243847918b61b5c299872b2c0a211c3b796490bce1c946a7476f9a8e17ac681472b8bca32ea36bc72b1a7911e635c85330dae58142f388490f02219444f84790edd1df65f187311aa111e623c8c1e8edf2f743f68d4a8e9b32f42f58cdc8daf17945fd46b99802192c6228c130f1a310a325ccf70be2) (ReplayFast.packedGroup 6 0xbd63048b75086a10341fe84c5049618042d0805908e604cc0eb8bad115a50f45b382112cb60a3438687410e1e047c5d98fb315a216844a7887909423d045c886e324f2123c2f194730952134c17a9187162e505c96c4bad8c125c2c2624b75898a092c30486010b420164099841b085e4e7c3fa8219289248a43d288ad287a13e4381874f16ea0b0c24792ad06160214af84b7584961824300841b16e9131612586090c02168402c8133098a10a420a87f504321e94456943d0e9e2dd41618b9124f2123c2f18505010a545a5bac2190fea168402c87a50e9e22b4adf822e898b180412585a102661824262841d08360c249d38bad115a08440888b910bc6543436384ff045a2dd25d6c4c50836107420683fd0496182430085a108e604cc3fc82170e8e1c343a0874f175a2ece65a8bb11b1e4a44455886510be31b41f48bda975b1fe41258bad12691d1e95c8746975b2eec18493a728c239dca0e858503ae2eb42f19555029a59ac0899211227608a43df87b102aa42125d6c58503ae15342b98bad028e00cc01595cd091d2eb60418bb8898b092c30486010b42016409987f504320d643d2870d098a1df61a6925a898b0d64a308309274e45cc92d41338c021824125858503ae0fec262816129ee19fc4c88133275a596c10d898d081a107420d93c30f0225fc2508bad0bc6134c57b82290f8a20843be8522975b4eb49e1854d0bc2031c062807d005a09a4142898717161e848778299053600647f8497f92fe44da5c5c03d007e3fc2099c60907f61314a7b86010cfe2644125815f02c201540eb87f9041e0834a1e81b9004203ac04488b71d2a2ecc21a84c3246e04cc18a80d91b560d3c24a8bad0bc6134c5c5848917860a647f890f103923b725e1cbc304521efc3e187990ab6033c7c74bc3a26a3d847b2850f2bc12e2e1fd8b8b09fe2f069628f06975b16140eb854d0a765c3c5d641338c120fec26294f70cfe2f043fc943d041e075c125815f041a05845d98435246e130c30085851fea2e0c30f874f1e0e48bc1568625050a2f0c2f184d30d8619bc4309167130e3a5445b80eb132204cc11487c30ab61e2425091d8826703ac76687ed220244d40998f6125ae43c25e1c53b0e72462a5e0cd631bd207246ce4bb3a9ee0abe1db82af1e0d2eb674688b7098626445c18dab069e125414485b7130e20ec3c587c305320a5411490ea97073fd457ec8991e0d131630086090496168402c84c5275a085c09f88ad16ce01fc424c74f091d13165c1841b083a18043048afd1706106c20e840d0c02092c2d083fb0c12075c2f184d3175a1d3c24487470ff208b4a1e821102223e2c1478849098a32d45d7cbaf0bd659da424cfb31d2239dc45b8e9515f62ecc4248878976749bc7834bad9cee092c2d083fb03ae19fc5d6943d042254341468afb1d223ecc45b8e95098621e414d884989425784a8a8848975b1fe40a7814d01064d3a57ece77049616841fd858503ae153495c874f0cfe2eb410887f90ae624d45dd8bb30ce22bf25ddc17f20a52ee673b808102da19dc57e4935a26e24d48654afda27608a43e1883b0b6e128457e4bb3976a2ee4360802f00562eca5dcc07f00fa34242474bb5806a00c45d9c48f0106051a5d6c5a1042e22b45c8467f898a363c33f4b91a5721d3cb8d848f010649325c1c6010496168402c83fb0c1208743fa8219275a1e940dc87030e9e047c5c185e317164ab47834b8b87f61b0c5c3c6711e0d2e0eb8d824a92af255c82a4b798a0a50ba265c4cb09fd2dd69c7826326b92dbe8528feb038a44ea5b3c0950f492d5e59f912896834b04a8987c50452447259fc17902fa3f9a57cce8315f23da259ac49d23e920b6416805100963e8a416c7892bc220b4ae0850f1f452cce24d849f23d52ca62dc927b25192c865908b27200e0a547fd4b2790d23aa40e4905096430a6c834829310d23ff24a7c94f235d2c5e7108f9695fb127c8ea48b7916e44da3d2d43d1b7205840dc4693a316167c34987a495f701340258f4295f3072479c4af79ec242642878880932326447ee817b226d2bce250849d23ad261e027804b1ef104ce7b08fdd226e143c0998137130d28862a98986932305fc0bb9024931b519489a497fad62432a4bdd44906b255ba32fc65f24f125d6aae8de690f3471c83f91ad10f23e424b6c74f0dc525a67448fda92c700dc2a2844692af3ed40e48eaa929f47248408f93234a464249ac1bf1e0524ce78090c9037e44d2497cfc703823f6a48ccfe520ba452c434915b12321eca495c1c51fb124663d3942c88f742647b0913108f644ca48bc2a904d10a86150927c8f4b22b424784a524f21a943d28524916f40940e48f0290f346948c748618caa1b8a42ac8550382072c7e64855a13e07147f248498a1e3d82423d0cf205121165af8c5d2762225491296bb17e5192ea2984871d0a10a4325482fa326474c18f8f948fdb3d84897831f22011f8693c92688fbb44a480c81c91df11e86250878a8f1b013c0258f768f0342fc80a81bd22451df6287876f9e6206f47aa475f8a0a178a3a3c14f029a50149e6472ba9be50f237ed67717811bee5d78bd48afb2dbc5c1851916e914f629e857c8ddf070c81346e9830a522236bc2b90ebe211235cc7a1019d1abe9aa8ba48d0b4ec444a922517da0d6cb5c8b568cff)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11cca7680870e7e0a3c31282e504521f043e187c5101a1f9428b866b2372146c1a5466b90aa519228dcaf30a3616466c786fc8a2f1e2422b804f00963dea172c2f3049616140eb83770cc619ac57b8ba5254632d2140c2f305ae092c2c281d7043610d407e80932baa140417b959509a6139c481957b062a115417284a905de558458e947d0c4a0a3c24784370502145c07b954d01f2164228bc66b01f644747ec8517222d19ae8ad914b1fca145e2a9853485030bcc28b879f04521f043e187c50f4e20343f2866b23720a0480190bb121a45b2335c78908ae013c8c0451785e6198c26285168cc7198c8ad849f2295198e250849d229913161a387e31026544c22b804f22090b968bb84c505ca457c07b954d0b2306f480744c5862a0bcc16b84c50f3e08a48be87c30f12013c2c89469215606f47fd45919b9206f46ca44c5862a0bcc16b92671bfe51a42628517a1fa43b403c8450898b544c027910e88ab0bdc280809324d21154123896288ab575404980fd065651a45b684c486db148c181c4a116690b9607d80f922410ac68ad9153229643d4a358fe48503430c80b912681a3106c212939f076e086c153809310ee008e161930480430bd4a7b824b02be058402a813305ae1804304858503ae0b942128429082a39dc140820d287a06e4010811106da0224179802306060bc42dc82b12922461c22a85e30a9a40b474c85910782145c06845919d3245f43354517878246342c844558a4a145c93c84fe85e34f4c93d8312856316e426586e30562178c29d96310b3e1c3433742b18a4a19bc382870d0e2e1a4a011c2f301420224088943d1cee0b5c125858503ae3a341788801061a178c36295010a9a0ac43a7859f091215bc7c5828f08aa198cab9802301a20f0477840d1a31a456c8a5849f01a1008e01191b90cd70344027804b1ee9008e73b83c1231a19ac06884d1004519ae8c687a12215198e7468e770cc63bb48af82290f7e1f0c3cc8fab019e012c18e908e8cc739dc331917d224208a43df87c30f3220eca2185b715f1198e787866304521e7c3e1831d1076246457c46639d1a499c2c8804b00161df457c445585e61f7422a804b0f161e8424f91cc88ab39e479781c91ebd0ac674682f3022239dc125858503ae0a3433891770562021c24a80d1009e012c8c68f75078320543cf42f392fa48cc5ab40d19cee1dec3c4878b0f321f0c57c8b4104520344287921a850339dca7b824b02be05840a8805504363a5c74980770d4a0f043a7845506060bccae2866b01b2036ca3e947f0dc20a041d28deb0cc619b4043466b9d7e355416b85b90996166c28b85e30cd606ecb0686350afd19ae3a78d550cca1a6ca7685711d3213445b38ec68a2f1d3c02a85e10a2e19940dd92dd2c19145e34d850529da18f49c744cb8e9e005c2cf866b037614ec3af44558e9e01dc74b8e7705ae16140eb82f10b3e122422a85e30a9a132c06c82c328fa0a0404344cb88e63a3475f84cb2ae6134476382290f8620ec48c90b1037e3b9a268c04f063258745a9851716a1132e75f8b1711450f06a7b807705363afc74b821b1aaa39dc125815f02c2054402a82d70b0a075c1e0859b167e0bcc91a92791d32132c18a80d906621e7c1a394910a0a499c3f185e32a2620ec2a6804f0b6e442a265d27906061b8c26585e30afe1c149cc844309a12dd612a8086899749e426584ff00fe4c8a59fc47300ee0a6c73b82d70b0a075c22a85e30a9a2e1c59f83150f3e228a59fc0771cee0b5c59f8b74970f19c439c86c525592dd614d88a30f3e0c645b3cd572169228e746829b1d7e228c005859088ab46543638801239e115427f4b3f80ee0a6c75f8e7705ae4aa41468235239e178c2a688a3162f08a43e1883b1aae439c48cc4a10b6d228e933877d1da2361c7f3477d8b6e20fc87d8feb0fa2522a2c8c7a122c50f0614d8e7705ae1644181923507820c543cf88bb24ca441ca8943c1a46a0b5c2c283c1037619c447986352986132c2de85e287830f0401e803b1d41164614d8e7705ae16148ca8e8d05e2167c3868591062a4f2c3cf83470d8e49943f185e32a2620ec2a680510b6e45522c8c2d70dc60c441e0867111e6514492243c185360f0426985e30a9a164493391072c3a1e2c88546a5a4662cfa1e0c29b07821646114879f0f8a0c640f691988783499c88395e12c3a142c8cc4311851a0a2c016807d01c10bc629d85e31002473c2a242e585ea53dc125815f00aa04cc3008609283a1fe4107820d115a50f41728e6306a635f414282f10e9e12242cf866b002e1c2429d868f0782164435285e285e30bd4099824b02be1824a7b87f9041e398c1a98161037202841ac820d05ca0084a1e82f126ba2c74371831105fa228c13642f18c1204cc12582f502be53dc3fc820f1cc605840dc80a1041a0b94010941d0c021b8c18882f10e1a131638b859e86230c443628b8685eb04cc16b86010c12092c2c281d70b42016426288790efa0bd42128415060208743fa821901fa57543d281b9115a48a427387030e1a1c3c5b68113023e505ca0c8fb3260a123c75d831528d2125458b8b67123203dc8c2907492334f9448c4b6781f603e4ab34b17929e013c02691d10f3e419a4a7c77b2a261e243d887c302aa08a4828477d883a041c3be48798b4201643a78b672e15) (ReplayFast.packedGroup 6 0x138c13e42458b420bcc7468e770b0a091417780d9225a198c23dcfeb2016418a21fc83b0f12013482f8faf0266416206cc2f31d1a39dc11487bf0f861ec423d843f01b22c9c7fc443f9cee10fa282c53b1b4a4ae223dc3031dda32bc1e4443f8f1201341e4ceb103923efa177c2ef0cba23ca122c5a105e63a3473b8585048e36e42a280371bd61c0c2bf85e30a0a5364198867127c609148e886630ef61ec47f5886920c509161798e8d1cee08a43df87c10f861ec43f492e7048a45f45938789009a3ec2122c2f31d1a0344a8a83031dda101c0ac831920dd0346027804d000e4194753906f11fe41aa010c2f31d1a39dc125858503ae057c106811101a243bc01082452c42499c89083c90bc615342b8847b29da1e747b2878b15f2450c8ad831d05610f2626984f309c60444b1090ef1d1a39dc13e8f6500d2208c1e48ed327ca502457a43c9a2b2148a13ec43d094649842474245848e1a4cac2843f0d5613cc13e85e2804343bc10682f31d1a39dc125858503ae198c12280210bc6153429d857f08f61c0c39c879d0b3e4afc8af82b122420d267b6831d1e1d0ac64d48f6c804308342c284d30bc22de40108235056253b4ab988090e7d0ac633190ef05e639dc7b282811da60ac489342458cc608342c28247231a56140348437106200842f1854d0b6e453476a83c922b500862f0802081a30834088824b02be0bcc7468e770b0a075c11487bf0f861e6406882450bc615342b894ed2c3e09f4b10917705e639dc23d865f12163bb48e189491f5509f612386932b0a1aac23086c8848b0834088815f09e6138c35586932c4209148b88ff901b23baa122c20d0222057cb1082f31cee075c11487bf0f321f0c7468245067e012c3c4865f1de10916106811102be588473b81d71d1a56bc1a48245092a021c13e827f0dc5197e2508af927523c8a122c65f04890d2626982f303ae08a43e287e51d1a56bcac28545087a167c3a7828d062a1e7c1a4824512160b847728f72848b0bcc11487c50f863c6c1224693ab5e0c4c12395850a8a10f44b6859e81a30bcc73b81d704521f0c106824b1d1a161406885e30a9a14ec2bf87030e72167c36482d3257e45dc23d917d257e161427f447b907611ec3c444ff84521f0c41d84ff0cd70c0c8f9849f23fd13fea8a847b8b6e012c57c42d38626091cac28deb08864baa068c2f31cee075c11487c510420834088815f2b5e134c2f08b790042091c068828f00ce021c145848901b20a1e77882858a4657042878f8681b30a5c7f7829b1db503461798e7704521f0c0888e8d01a203648be878900960cfa06cc2ef232e1254a08878881a30bcc11487c125ce1efc3cc8e8d01a203647768245092a021c13f8a2d1f4e242c04594c0848b0bcca8a804b1f55036611487c125ce0c0ca8a804b000e3e7c7b988ff1d0d03461779197092a5454028804b000e3e6c7d08f7111fe39fa010c20d2b5e56142a28d1112ca13fca7686c30e7d00563048e770032102cad7824b077218042c281d704320b4410d816102be53dc74687f91d7e3a5c03b842505e63a4c90a82450042034406c85e30a9a14ec58b92671b3e1e842db800b107e20e43e887a7002a0a343f0957e802b01dc3a7859f0ade189400a8fd51d160b841274015802a43ea13dc27b1d3a06fc7e7427b839206f476040d9977e178468884f301b100860eb83b91cee102c10c94f71d7e3a5c03b82450496058416880210bc614ec2bf87030e16167cabf83db051a0b4c6f542459d1a0574763804f017e20143f487d72356241487b415d84520bd43df87e9017d03663b180d101b20b3419586aa81b30a14146808500fa1d3c07082870b3e00bc384815c81a312bc8cb80d926c102fe18c84068043092c205821902c20b44ad78d1109a653dc03b8e971d7e39dc2c281d7017e13fc1ed86c324d2091401080d12aa1091611487bf0f861f5441d82450ce249bc32482f5063209ea17ac2f51d1e06fc7e142f5839206f475a42458606355c87390df1fa604ce2a985b6804301dc75f8e8d1cee198c0108ec701a34afca204021809e0c64af08b650bd62d6200cc609049604cc17a81610042596c00c841d069a55ea00cc24b05ea0584010965b29ee057c02a81330c0218240688245060210d420682130b7200642f1847b0376211a23dc24b0a7615fc38187390b3e5834423401986020ddc56882f3049616140eb84d309ea02f4423949105523df4043849508f608a43e288210a4601d402083830cd60064796466b81660a4c818447b9efa0ddc56882f308f6146c87f8281850200f40208fe08a3724ac84a437790aa2632140c82d2bc21e847f1855300e90916125860902660bd402a816102be0084b2d80d129ee18041408415048a13d42f1853b108e0b94362945508c20c2c164803685cb15bca598670848b04cc304860105ea0154125816102be53dc010965b01a20a0420a821315a210341fe82f305ae16140eb9417048a178c2a6853b0afe1c0c39c859f108e12a4ab9919d010e0a3c17282290cd61f0c1a5849d15e612840e090da869720ec3c485b7009e012c7bf42e5a82e0bcc1bb8663231a1e143c587cb2216502c87b4245a9ee505c56887cd0c020bcc125815f02c2015416b81d709a6178427c80bb017a0c2c1228c930d4e0b142a280371c660a3421b8965090a)) (q (ReplayFast.packedGroup 6 0x58416b82f7060203f4aea8021201901d601e803f1fa9008614786130b7e075c11783151f96123c7d98021120655e4114879f0f8a47040f691bc80434184b16912b260e3fa200bc24b112256bc1ee80950332029c30985bf0b7650140eb81a31caa0fd41e793ad2ade04fcad192ff2ad601f42c993c90e7e388c2638235002e19dc56895b92afa459413482290f8601d4123802112060a2c3c48315215a091423a91f880eb1f0cabe95b9053a18f42a095b1215a1e240208074802f092c30985bb0e7e1b0c31292ff280a075c18b80170ad618d427d84b915a208f4137d4172afa45bc13482290f821f0c3e5878923de267c128917a84d305f40bb964c848b142c2878fa4847b3ea46fb962d15ea2d2c3698bbc802f1924125861325fe16eca028017165200820f3d52528110086568916503ce47a448190411f5a48048e291fd02ee4ca2006c605001900667dd963d02ea3eba00ac21d04360584b2d400d8c12092c3008019081656bc00a80d302c2057c0068429020e4b7ca99813f012a4f6c6be8037090a49a2006c60101a6003401040d3881656bc10e87f5275a0fd49ed92df0e2636e2006c40b2b5e2efc3b183b90b0a057ca7b800d07ea4f6c18284350e16529ca13400d83ae0a749d6821b027e55bc03e939f09a613d427384f9047a09c417986ab0c4a034c006803d008240e2006c66b230e2b440068229231a44843c4879d22be0bb4158400d8f8220343e18789001a145a069c62505e62b4447986490caa0914069828104d208a487f826f222d0a064cc9183052a4682134c7c510421f0440680670a4601d422b843913160a12069cf7d05e62b44069926504521efc3e287e904d22ccc8df91e5017e466a134c38303da12848f64245807a010400288d50c6e4dd481b40d39efa2b443c487c304520a047b3915324365024069402188161804116843507ea4eb410e94f7004108b6212939f2a6604fc16395ca8043102cad78bbf0ec616140eb843505e60fd49d68ad10436025444883cf2ade04fc26984f509ce178427c890328e6008402d86430e7e45dca7680d1048a1e243e182290502457a068c0511499016e32b88f28043086c0b095af048e56142a282d3088d005600c8609081656bc5df87630c02092c00a802108520a9496f826924424f6c163834d05fa4fdc934844309164baa010c0150032102c1dc86010c12092c2c281d71cee08b421a83f5053a0084a7b87472b7a1d3ca86924d0a9a15cc041808102da19dc8c3890f00b64744933877b0f161fa48859143017e447202dd18704521efc3e287b10fd2057402d917d02b241bc05f90868043006400a822d0c02182401080d0845b109415392df04da52c413440d18816092c73b858503ae10d4179822d07ea0a740689187050e499c45d8e7708f50a1e17982290f7e1ec40ac83c882bb08a43e18789009e013483840d1853a0bcc12585a11cee16140eb81bb2922245ca51850511e608d431285e30c92134c068806716421ecc3d8880d0f7e08a487f8fd9222e44742a9845a81a33a641798e7701a2474433192c10ef61edc3ea815d04ee096413ccb271fb109660ae95b7063221a482b415da09e21a47eb40d184521efc3e287b10faa034402d815904f241ba02dc05b070612848458caf23c503463e0880d0f861e24027804d001a115c8354021802a0064205824b0c12057c010843525be398cb0740218032102c00a86090c0200841068b29034e39dcad78bbf0ec60ee40eb8425079e0fd41e682f301a23df40ae918704fa22ec12c427da30e3df41798e7704521efc3e1879904fa1e2432f890b23860b6c7d5427d807a00ec0008e7128863a6a122c8c1166647fa0aec24b09960bcc73b858503ae06eca5182a90cee18d424a85bd0bc6134c0ae824521fe445c88d826fa23a554c88c424584521efc3e2879910420a1c40a898b132a159c4cc415d9d323df41798e770f121f0c402822905023bb488d80bf2211034617983130222092c0af81611cee56bc0eb949129da461c06882451d3205748c68259a4ce1dec89087e91e1e02fc887415d848a3a640889491230e0bcc0ae42458c7a15c439f415d9cee075c11487c30222092c2c2815d010e096439f854d069613fc8be415d8f8220343e18085092a09c43c486250e7200342f184d30a2d034601b826f1bd6110c31c92ea804339dc20583b903ae48ac16880771d2e583c14e8269122e0bcc147815d1176499c763804f11c602fa00ac0190816092c00a84291e260084a7b8747028e1c4c040807b268a4e441ab40218c12005421487f90496006420595af25be069c2a28601004249a42cf934527221d3c5c140218c12005421487f9049600642058f1325be56bc0d380371bd6121457e401580321824205824b077218042c281d71cee005401094f72a1a492492687470b4215342b98575010602040b6874f1dbe19dc75d854f176a0c5414480d123a2499c3c5916281a33b7c11487c3107603448be87890b6e013483b40d184521f0497387bf0fd23b7c06895150606101c8f34021803200540d38609081656bc1258601004210949cf92df048a08746dc8713268a0382122c019002a18243008021084a092c0af82ae8043069c0d1840b2b5e2efc12587630772075c21a83cf07ea0f3401085a1048a10f401b824704fa5c6c2f1427d89e6) (q (ReplayFast.packedGroup 6 0xa3c2348471006a1b143308f7d07821e2448585f903923cb211ed211051609f203ccad105e60b5c8778f6524ca1e1c3fb823d010a11a423880350d8a19841388079075a444211ed211051608f2023d4f71d1a0834568800d03520bcc12581612b5e0b5c2a181d716f64cfc33891770cd603443c487c3045244841a49512802308340888ad129ee0bcc125815f03ae579c51694170022011c140828f0782198c7b1842d22050a0658e8f0e8023083456894f705e6092c0af81d705020a3c15883c104520a1419f87bf00221e64a72944323050ac6a0b8ad105e6198c8c682710f0e01e4ac791108503505c0888ad105e656bc0eb8087163a125424293e3047a384c11a828484ff0bdc18386aa84c710a41188605041a2b4400685cf0352109430094f705e6092c0af8161082a56bcad5821f07f60b5ca7988f10a861d840eb86490e9e5bcc2cf8e132bce122411a82c504c6044474c8087051e09fc12a82850cc6463414087851fbe43cc89287cb25d90a1674c83c1045209148dc91b7093e46fa140cad105e6198c138807921fa189c8764271a31a5282131cad105e60b5c0eb8301060e505c93086ab05a621843858ebb0cd609141148247847a451a122c7c10f861f2c3c4804f00961e347b792ed1e5508f68c694a1224108b638187090b4507b678286ef21990036118800c832b4104901855323ed034e2d080590e9e51fc6dc40bf85860bc418640218e861d2462a400d8042000c006824b0c1602fc90994fb29ee1d1c2378219042e1684386874f275a575497c8561065a4f4205fc0212aae00341258021130a000c305858503ae10a421284152bbe0bcc968858104325b8c10d8161275a024caea850124420bdc18084bd0a4e375c27087971f9611542ce859b091e10dc05f8da7261d02fe4c280930f2e0c5425e94172baa13842698195275a0b5c14d87050e7e51a431280bf01ee45848a7898f0a6902fe3cf84c522c2127c8a7402180424934125950d29a653dc00687330b424b4c5c840218496003405f800328a6574c27095cf0c160dcc010840b01a5008601095d281a756bc04a92df1e26034c9ed9253006e0834934848b05d21b8a05fc41500060034125860b2b5e02fca7b87472a1a047c3fa85a10e061d3c9698bb5006d02fe20a824b2b5e000c30581ed084a10a400690110a624b4414d822d274202fc16b83f5287a22b411e95bb048a040c106926b0b41091698b81d72b0a3a14044831d0d7108f645685271bae08f43d281b90e9e0584b52423d8d8e028c400826308d902fe125800d0006182c11681ed0852109429892d1082a56bc0cc83fb0ec60f3c1e681a71caa08f42d0820d20e612cc122864b017e3cdc3a788f30a5502fe0068e85000612cc1dc93172022092cad781d70a5a151411a80bf2002465c02d928d16c62d645a483c316a102fe14d948d017e1f6440342458966069c1e683cf034614a46eb91970552091c01b854528b23cdc3a78670847b092cad784a529da08740818797010e14ac7e5848f28b25584839422d8496000c0f6800d0852109430592d1082a56bc38187090b46167c0b0822d07ea22b40dc80a1014608f4b1188011bae0aa4839423d8e0a1cfc11e9244845b0fec0d383cf0852092c00181ed0e12182c381859f0e0e1c140068415045a15ec39c856f087a137c27586ab047b5064839422d84961cfc83987090e06168c10681610b3e1c2c38387050c6a0bbc31682d283db574cae783f50043596c45681610c16149c2d08879091d005e8a281bf1e19005679081bf22c1000e006824b0c2616eca02801528a610a400a8e770496003430985bb280a40444c294530b7e075c21284150a624c5c14d800305ae0fd401087f51f6606e411681130256005c3da8fbc802f184c2dd9405130a22b4808829b1cee546478585bf117637ec11e81ed08d2245400b41ed917609c480840219e1626140eb816128de083412280d51d09000e12586130b7650148088531053639dca8c8f0b130a514c2df858503ae0fec3b183cd004208347d9822d047a000c0f6923e8007092c30995190b765014a2983fb0ec626141e681d70b7e14c4010820d1f6608b411e9011053639dc785858522ae3ef424c850b000509c614d8e771e16134c00b423d8b2a4c42116d011053639dc78585850e061cfc11693791f7a01340ac87b70f620e0c3df8229229d08b627e863320e50086a02945307f64044298829b2b5e39dc7858985049616140eb821d25fe55ac2c98f370e7e008491f817d03db08a424c850b28ed008673b88bb22ca00843198914802b092c00686130b76501400a81ed085253ea0f6c6130b7e17044d08075883a56bc6be4023848a3ae2010d12b002e457200ac24b001a184c2dd940503ae0054a7d92052bbe109420a80fb0b02086410d816128de4eb4aea830109a600840be82290f8a2084ae0903b037a4382010c4d32bbe160414d920501f601d400bcfe922ae05e402884990a16578200ac24b001a184c2dd94050b0a075c00b8015081a102c20d820f0422596c7d98ad10226008411487bf0f6254bcb849082804350f48b293611ed64434830912b234a447a00ac0170496003430985c10b7e10d4ac38021002a03f480682a70046572a010c8d70459005e125800d0c264c742e085bf0b7650142128415002e596c45683fb002a) (ReplayFast.packedGroup 6 0x69c01b42ed8792418a12cc31d0632096216dc2db02ee05fc81f42dba2c605ec7f542d39dea404c0e4912085a34e7c0634235846a1e02158d4f72a1a50140a7808304790abe8118f01039244d2145c53b045a4eac2d040bfaa0202fa13dc27b1b3d0a1e580833d16a50a1658c8b6a85073b14a204281908a2e9a13fcfb9037a412213ece99265645246f64279a99a06e2138c271039a070475142719d4a071c821424184824f5a137d2c723a509a6212843128a5098e131817d2a81098e89581791fd1097629d85a1045a168cb8e857884b320547ad4247a39643140e38efa848b1054909423f81ee1e7a117c4c32c0208ba11ec5430b42168c3a78874846b24bc0e59612845f25a489142118a1e489a070c74518b1036620a960281ab3b8c7ff81c9220103462d088490b45016e6d78d911bc6542c98340199cc20062008c6a109910006125800d29e623c42a187610462087c000909324e61a5434e86a12a1a016c00880d10b7e170403a80d528a6465420a95af0a96097412a867920e50356118824b001a1d84a79821f0002424c34a869d0d4223c4939950d00b6150c00880d10b7e5754aa484c9043a152c03e841528aa19e4a3140d18c2601e62d196630b4100460068761049653cc118821f0002424c34a869d0d4223c4939950d00b60694a7f805502be0834107854b046a00442df860b28de59148d98d7d00f246540888b7480f3092c849869d0ec253cc118821f0d2a1a8447892732a1a016c16b81a50332075c264897b00fa4e7c18080790c4a1cfc33c867b1d7653f4068941715a2035411491fb048903565689149048d01e616b824b24e654340cc81d700f2034613480632b0203447f18f2901aa3f7a068c179225501e612592732a1a505c56881990b9216140eb826f15a245247b290ef258221440f385f880b70fecad9945280230034125800100aa152c939820f041a23c4a8690930d421a74354821f046253cc3b081d70c2657acae9945308ee4c5c74c842507f6404407483350a620bcc16b91950b720a6c11f825d04aa0f0439f827129da125433c92548003003412588f10a86180400085a30b421d3c008950d029e020c43a40118496003447894f30462180430280010a86168c387874f0b42579c02d801101a201e420e903480f308c4300860500220004125800d29e623c42d095e70b0a150c2d1870f0e9e016c06887f90b9e11cc3a0822d043e1d84184946100f209245d88cb501b2084477784351cc645cc1d38083293a363c39394c31745036610e83fd1b1e4a8c5d240d1849600342d085430b461d3c10f85850cfe01e4217841d25a208745c18101069e2c74783407989ba22dc4c88e990ff239dc7488079042210d478384a9269901e624f81d7043a2bec20d84c3053602cc3c585531fb9016e3b081d72baa085c10e85cf2a1a5124ab7840d083a106c03e80e711e60b5c14593e300b61b8c2a3405b9e8219ac179941702ba4484176951280030044006824b0c02181411894f311e21d840eb805502c253dcad5805b241e0ddc3fc86950d521a7426684cf11861324ad99389006e01fc0738355273e097411d823f08d60bcc8ce873f230e2dbc33594ed04523df43df87c30f8a1e643c48383007a000479a944b2065016e006824b00aa53dc0af80110c02181411894f3041e25ec02d83591cc60d4c5e0823100aa092c0af820f29e625ec7318d7d0352058410f854300f252dc6488b7b096e1d3c99f867080f30154125815f0462083ca79897b1cc635f4a7b84a91e0d016e118860504960034a7986010022083c4bd94f700aa56ac0af821f11e2150c3b085c90cfe016c21784c300f2579ca5b874f17060d3c9088f0680f3092c0af820d041e25eca7b899100b622dc07580550b0a075c26e849f00f22e0c6d58f070952034411487bf0f86200c41d85f90b6e154c36e902281a303ac0f391351fba5a845104079841e25eca7b88b709ba127c125815f041a264402d80eb00aa16140eb874f0b3e12246d58f07055a19e4ab9898700f208a43e187c510760344ac185b705320a542a98fec81a34dac31a94ec80f31fb489a8fdd2262154c2be405ba9ee0abc21a4011801a092c3008605043e08c4a7988f10a8610a4212841507f60b5c0088219043a08b42d185a12a1a57543a795e7046239dc125858503ae016c18a8079246a0bbc3358ebb01b23a64179843f0fc60d1cab34079862a3a6473b82f32aa24ab48c3866b050e47443bd95130f6209e202dce99046239dc179858503ae08bc18888f327c619ac14391d10ef61ec413c82592a250046a7b824b02c2003410f83fb082a109421486010c0a08c4a7988f100220b0c02d920f04361a743e788c306620a0cb36405b85860c5417982d703ae0834568950106260c5c9e982f1017e512403f807d00b649f401a8469091e505c33580d122ee544c3c494eb2241004611884250c0253dc179824b02c2003410f83fb05ae1054ad784290c0a53cc47880110a0e483c10d86950d52133426788c301c20c3401b8e77056e01dc03f825d074a11a474c84d1008f0bd47634011a9ee00341258231082a56bcad5821f07f60b5c21284290c021814a7988f10ec217242c281d70b9e083413186e3273209fc0088e8d1922011c11e807926263e745cf423d95a20bcc16b82290f7e1f0c401823d010a)))) (q (q (ReplayFast.packedGroup 6 0x184a8480090892187c31081c12ea234a400580bb017a324c0a095a52b8d04be30e862304da0d242f09554810b1c6c38785a30e3a1c1c8cf86a307b2187c31093ad0db2085c2498ce914be26e45678a9b0986067c6e6400d80061c3c38d871d0c3a188c3839631001a5b340e2919f0bc6134c042833b27e20e8c2178d930af90216b66851b0012112438e8707027204bc1cf97511d760212097c1392d9a146c004975d2ea204ec042ce6d1bfa36a40b28dda801b145c001851b0d461c7430e86910c3e188c030812f001a0cec33893f113420e8c16b842f1b26495c2a3815d0af9003638d870f000604bc2d1809500c2145cb18851b00120104224871d0e2a187430f86230e0e5d44006839f1d7604f413683a5010a139c99687892a7236a472e87c30452072c6b5413d8012112438e839f0e0e3aec03080410e1e1a8c38a861f10ee01fc9968e511bfa36a4a9581cb1cb90036001812f2ea2025403085170a360024020871d0c3a187c311813d074615ac20d93db29d2139c09d87890f8600340da81d704524f82006c51700c2139c28d8009008204ec3c487c30bba575400692f5045236a40e592cc827b1a8c718813c82bb37f40e58da8827b4e7c43b412f80061c3c38d871d0c3e18840e2812f0a021b642d182170926158202dc71d0746364c4eb40038006016c09e8e6702b908ae73494431b190576214815c82c70024020878b009e385a0aed4f7072e0dbc27f8d9b0a9a146c0048449027213ecba88dfd2776075c11487c30fe62e541d68e2e827b016c001851b0012010434c86a30c3e188c03084f3084a1054ba88429027a396c19a93e3051a37f47a6815c827b118c226405b8006149438786a10e36187c31087072c62178c84b85d900b64ac4a5b848f010648ea02dc429084a1054ba8805b01361a64351861f0c464c949a1807d1afd016e38d870f0b46018428b96310a36002402084490d321a8c30f86230c420cd424993e3051a54aca9c92f503f20572006c61d27c1000e001950908521c3c38d861f0c4200346cd801d29ee1784049841507f2086c063955900fe123c2cf400d882a5d4410c94350d46086434c8d73066a53d4533400b8e361c3c2d184f30e3a1c1c8cf851b0012010430f86212baa178c10b8d730a9a124ca958ce90f162ae4a268d8a800710a4b18870f0e361c74383842500065b348cf85e309a65d44005894b0742016ca1a800d2a3e22d202dc94b09f61c741d081390a2e146c00480410f121f0ca1a81d7001a08a4284400b882a5b3430e86230436002c2bc8a3d0102058a005c1390d461c741d084fb01b20b5c02d804b001614146c08d711af615746ba405b8a2e146c004804100d21e2441187c300b608ac284405b8012112445785050a1e0db2001c425079204f42ee861d0c46025451e84fb0e3a0e8409c851b0c3e19c420a83bd05024eb41fa81b503ae000c02d8575009a36fa140c71b0e1e168c30f8621043a124c67488cd182104f6212861d0c460f2404a8a3d09f61c741d086870226066438d870f0b4604e428b963107ba146c004804108921a64351861f0c4257542f194491ba613e403f807d09264084a95953919d210543c292f518720cd46d487a705021a1435b813d0d5d0f2638d870f2c621a64351871d0e0e467c09793c70bc61054ba8850101761fd419a83c91c5115fe71a82951c2d15f630e861f13ca279c4f6962f13d102e6a4782612a92021c05c8c928aeb002402092c302ee15d22bcc00908921c3c38d87150c3a188c3839651222915d60be8d9682cb154c0b245098e3a0e84b18850913bd0b7e16f8e0c8a9f00240208e471b9a153c6b08e071c3a384424f82e1009e395a2b5c00908921a4431182a722d504e609c8df301f637822b0cce91371032e00480410f0a4bd49738df31b86032c6ac454f9bce05fc72345479c0e114470845238bb61774aa244fb89f6380414b8e0289e7215c27944ff89fe19d46fa451b8012127424f8e648a2f368caba4509801211246f741c19c3a371c0e08de08a0f0fa4396938b194507360e68df4827b154c09e45059aea35e40de8d7089ff06040bf8de289f7380470c44f98d42188c31081af0abd0d2eaa18009008204e41a5878b0f3a3994a218d8a89e737d40ba8dae89cf013c0268db0839b35a40e68e46838b4824aa78dc3038a3642271d55d12ea35640e38dc289c3049446244df872210d226ec02700da0522268cf29039e39ca265c0d51dde1fb418f8f31039239ea262c1b528ae49b2261c3e507e22a8a25ec07100de4082245c295053245a2244c69f0d4e1a5c5ce42d9837e3ba216ac2d9262a0b5223dc8b3249511d61f58a7c88df020c040867688db1c4c58d446b8a12579222dd46106124e9c945826c88ab415c75681bf208d10fe5498743152d09fe028804d04fe46ea21bd53f1ab2379c0e78d90885b0fbc1f88a5883f33c3c17681e303f1101e47986710182191c0179636876f020c04283b6879f1dbc7b040e581ca5d1407143cd8cb619c21e4c41503b6299c52d833d15210f061e0851b0382072c7e243c3a1de0a6c7f78297037a429a1e0d113201206f485b4373977641e46129128869301f40409528867f047c4624311926a4cd40e681c11d810c169a58a66860745cc14e42fd94ce2a5c2008a8085eb00045738a6b14f23e0454f42f1a5ee) (ReplayFast.packedGroup 6 0x1d54549443787fa4a44455885315061accb9784078a322a121e4d223233a5154945855f10c2111a1d2c3a5078630ec2f98c1e878717dc2fa8c10874b0f7417582f7152a225c3b486b107490ef656b85f115810e9644e88532e5e2a142f8851915510d2615d889d1136214c426834913062c945a28b3127e62cda1b6c8a9114e20cc3bf963b06bf29f456b8ae900922b2a1a8cd0d0be634ca1a4c34917090d2e202830686932e5c4458b8c860f17dc2fa8b76860317dc67742f795d62ad45768ad927e62b3217aca5f0be22972175cc5b15a62b9456393f3155d0b463a1874b15a902ce2f180b30ff20ddc70f95d502ae2a4454b843f0d9e058c44b9283227e225419d920b251e0ff417e843505d20b4216fd2830df222541af88a4851b23cc264427d956a1464561422b845629fc5768a7110d62a92115c22b01961d0c17a9291114e1dfc9418aa314de3e0453e40b3884a10a420a80b283cf07acb2140b38bc6392c1fd82d705e602cc0ab8e9904f63afc74980771cee3a5c250829b025e07dc0f59513213a3acc4b984d512bd02ce1fd82d705e60f745488a97087e1b3c54a88972c761ac4380913f113a209c42984d92e5e03ec05985d90d3a0bf418a93d3286a09ec74984a1119e0a6ca8940b3952e2a443678a95112e44fc35883dd2c762274429972f01f6209c26c82f30e1225c40ae827f03ce50d413d8e9309420a6c0598261a0b609f20f3ca9715221b3c54a8897227e1ac41ee963b113a214cb9780fb104e136421f83fb05ae0bcc130827b1d26128414d81e684c30fec16b83dd060e0c0417b8407062e0982140c28103ee07ac0ff8f4e85030a049cd909a8503077c0f48f5684c3098462d8ae70e860bd2130c94d04c229fc55a8aed158614649f44261845609845b48aa314fa2b5c3448aca84c31d0c568963b0d62193444e889b0786214c426972f0ea61d5425081e711be17c446c41e7934a5454a898f8103ce2a62115caa115d22b243ba8a6c839b584496d41cb9aa258ac68d41c5937626e44d989b727e626f20e0ca5514ae291451393f3147505962fb85f51451058e560851915650576254858282af575409e8d72828322ac45388270efe4fac57289bd15824a64531413d82d259c40b540a582e2029209dc683126104e60ef961a825f075c7e440eb87ea581a00ec543003903863a180e081971c945e340bd9246247a05cc3630a9102deac2821a814b078c985408582ea055a030c49b0bad016eaa88942803b110c72940138d7e0baa001cb890c0a000c02980590e361c3ca1884bd00aa1804674876d12dd003620f83d28007181430080028017081c9dd40038c12000a004c1610495000e28d871d0006002c00680611b3653dc2ed80850026397c07580a5016e02e40098e5f003a0224a7b871d0c3a188c00484ff073a322402d40098a36004c72f80eb00120104bae95432ea237f4736953d2ead02dea7b81cd016e10bc05e40b78e3a1874311839d191202da05ecd9b0a9a53dc08e875b2eba131412597510b0a37f4a9e817f02c5004ea7b871d002602e6b7c95f28027138c6cd854d29ee1c7430e8623017213fc1ce95ef1912004a05cc4e32a8e5d742a797511c520b7c4e14085803a022428d861d0c3e5254338954709fe021472f80a500b602deaad8dfc814b00242248de71c86358471d88831b090216a4a95470c3e1874a4786711b36153400e86a10d46138c0528867002715fc0048e69002635ba030c00d0016149400186a10e36188c3109631086e145c2f185d91cbe049401b80892ea2016e6fe8e6911f63632006c00b0a4a0024224870f0e36187430f862109e6168c00680851cb6124c674805b143a28a451f8d65289a112c2298d8b0cd2362202dc6210c3e1c6c38785a3001a000c005805b010a124c67484f300c2146c38e81cd2ea202dcb7c842f1aba0e74bb2848b2a1a15340b140b78c42187c38d870f0b46396c2498009089212dc6748623023e00dc04484f300c2146c020861d016e02e492e8f891bfa1e7411540b98e3a39441ce8350816f396c08886230c42047c01b80890a360634b0b92631bfa320c2a6828f06950216292851b0e1e1c6c38e8707233e178cba8854d1cda376c9ac8dbe80b713cc030851b00120104351861d0d22187c3118621292a19c4aa3925709ce15fc3bd879900b6047c72d8037011208ac6fe405b8c3e187433886a30d22188c92b857f09ce018427180ca801b002c29280030d421c6cb1884370bc617640069751010a5be4217805a810b10dc27980091ca237f47348d6f1c5236fc17184d503ca02da006c5250e3a523ca2d842f073d002e001800d2a12002c6cd801d29ee17840498085085e1cf2042c01d012653dc38e861d0c4602141ce80b904d601f406340b9a9ee1c741ce84ff0272366c2a6811d0306146c00480410892187c311862101720984ba884b70512124c73695430afe16143c54085823a1c3c38d86a30d22187c31095470616031c03f848f0b3e5b52005c00d2a12000c28d800900821c3c38d86a30e3a1c5430e86910c3e188c383806109e6168c04280bd0ce24fc4217839d24ae139c2bf877b00161ec42f0814f029a020c089932d19d237f4ada8dbe817b000c0069509010a1a8c348830b2a8e02f4ba88dfd1bb636fc4a28e34817b1a8c348830b025e098438d870f0b46)) (q (ReplayFast.packedGroup 6 0x4e66cd84150272112c1754139ac8604e42fa85f703d6434465b444b87f20f7417a8a95057622744138a8507a317c494c8aa8879b2c8c08d85d9233e1a54354869d288a46741e6932106660db61438a948383000c08d876107e60d2c1b1892703821734a2f85cf0e42595c3a886310ca60f42115cd9b029e0534a86951d0106020403d8031005619dc33980c10d2a4c846b982eb05ee1b3c1a584550456112c21a422b85a20ff420e822b251e4f5433f836c88ab1aa41ee841508520db418b84bc8697387c20a8e4a860b4fd455842ef92364bec8ce96570a450ad609c964303ca411a146d64303ca07ac22a422f97ee2c3c0cd88108157178c05582ef051a08bc500428d89ca0004712867125f623cc0638543056a5ce41468677035206942549269276a2dea15ace991c4a19c497d88f306de150c1ee8415084a10a496882f31cee0c140cc834b041a12dc18982b5183e31946068c5f0da2146435894bb292d0ad615a8c5b0e862d7c90b9400856b11bc6058b63183a0ad4587446f9646525c44e889b112a214c426920b2e5e11bc1d544b78546090a237c3c9293a4aa428f87430e4a09643aa89072a050f26a8292af18a90d2e2d185a10e2639bc58e4305a41e086434a84cd099e0584af642ef8bc6139401c80b3816608be50289f30d62035c44e88532cbe27d2055c0ab140e26c42fb89f4832f167c2d0874f08de48ea055c0030bc602ac2a18761045e12dc0cb973907920a341778083076a5994b2b867707360e7c092863124d21954b6542efa476168c2d0865911e62c72146c0030236150c6ea87f90bb2334c1464197896e0f741f983f9084a10a418281972c720d2c934863b05de026c1898a91164613246328c0d183e5b5ca4b44c996460a1c54a95d11816307428c8eec850f525c44e889510a6482c1d584bd0bee0a1a25ec2fd087e4a421a5c11b1cde0e841a58cd30c6219dcad6808326bd0c16001811b0a861d846ea85d91cde0e848cf8cd30d2a1aa434e899d11e60cc4ad980e300ee0a0473a8304896f106c20e8415128e0e7cafd973908220d9c93481b105de12a4050809b0cee1954199422f845e2a4221bc1eb2d410f262a18e1f244606b4a6f85cf07910d2e39f8cd30ce108be1178bc918ca1ac41a5435197920d2e941889d10a63034b2f8c1e845f02ac1a5822f086e0d44229897b16723bba249c1eb03fe122a229c7f90887575414044378bc6150c70f9223035a173c21b835187fa17dc60e8261912e4a0c44a920b04c108be2c285e30b920d4422188970d6208bc9414443954629f45658ab307c204dc811851913223f7429087c686a3178c2a18e1f244606b42e78351086f537c1e4c037088e12a46f583a5a69a226421a4351887e10da1a5c5e306960d441a186cf112e1ac437c85f717d10d4654a83dd0d621dac117c89d10a608bcb97434b882a0f741fa8e4b03320a8454a83438bee3072150cb230576227444a889f10a6482c3de972f045e09842fb81eb173e4dbc607427fa532306a130d5050bee306a117ca850a322a0a0e2cab10a322afa0e0ce1f0b9a173c1a140d7a5061cbc3928a38815702ac0e08165038902ce62d8a2314a228dc9f98a408157178c3b080b3045e02acb9c80d70b9a173c95881971dde0d0c22980032c72065c777973902360bac17b827f16462a5417e8a5b09860aec44e885307560cec21a82a1013606c4a87826109010a86001956d0236540418993490542196cb3743438006488c0d6844529be00dc3a88659088d09fe9c292fb05fa46741a69325017d065ea24956f25f6467206bcdd52bf61fe41d1842f02ae09241e082eb152a5d0406b80c514b60cf453340d7a5f62a32055c0b3045e178c1ee842508520fcc1fc80ab04fe4ac40cb8a91000655bcb1c85e302361d841a180d7013618ecba683a10ea2196c124947d05660f0c6328b11132e303206bd6d901ad0d0e1a18349869231921a1c47906964a4445385f50efe525c61c427faada178c3b082eb152a296c15d889d10a6260c533938d0006296cb1c811b0c765d341d082618ea2196c124947d0566265c54140d78006540406b83130256090c32b96ca82bb21c43bf82ba81570bcc6ea80ab050250d474c827b1d7e3a4c03b8e971cee07ac250829b03ee4274759897309aa33144af85f72bc102ae1d082491cde046c17582f716461b3c54a8a5b057622743ef885305ce02ac1d586e714ce0d0c062827b094205742ec919f0d521a743a8865b0661057613d82f312e2057474c827f2a2a098206bc3a11cde04441898087048619b492e40c5abaa03140638313005a035a117c36f0bc61d8420d841d082a0bcc4a3839b073e57ecb9c963908224ac431d85cf0792065c04d8e991cee3a44117811105365244ae18f47092a5642059c0b3074a110c1a88462891713447b04463a56225ec777845383fa07ac82a844d9f5e073c752435181660e94221841d15220ff40cc8351089a2f2463290d5196a1ac49b28bf8889b11e42fa8c39112e2e6c38043c9a89255bc479919d0dc2493a1a8d2b10bc6173c2e68409089a0f0c1a8840f0692072c45b43518bc617342e7844d079251841848351264a4a2c1249741259a0fbc5ec444da8920f24ab7444385d60bdc16886cf086e110c225c33b152a225c89f444385a20bac21a83a7152a225c941889b109a) (q (ReplayFast.packedGroup 6 0x1134b50414187ba0fe4a4b8b11113e02bc3de81eb03a504f620d841505ee0e7cafd8367118901d62f1813d152e0bf413f81411e1e0b3c6328c0d196a04bc0e0889d1052318c16984370cd6109421483fb1cee0b5c03a42d38e9e52dc60f84730da212ec28c81ff0a250b3e7878a9705fa06bc11781eb03fe0b3a117ca971e1e0fd41178b2306a2531a0a0c14112f509fe54b82fd08c64ac413f8141aade0fd418b413d8bc60bdc09e8543152e05041a582eb082104f6aea813d1e9a2a5a13fcf0f03fa0bb2117c1eb1fd501d61798e9900ea0b4ca8981eb225903160f483ce80eb013c4a989aa8033178c05585c9018a16142a1801903ae13940008e2500ea1034175819900b65cd45918e990132302c05ecb0f183a02bc28c8f1e81333c1c1ee842508520bcc73b9497113e1ef444e88270d9e008404c80bd024202bc94c87c703a50486429886517f60e6460240bd95fe2c0447b835d16110266586827f1811016e1a683f91eba4d2402d40758bc6389404c85cf035201d4b9a82f71e1e4b8c17b8f0f1f060fc4a03889d104e1f7c78382f71e1e3e0c712811b0ec2109416a80030dc61aac364864504920b9c5a8929916a501d62f18099034a06a42e785430ec24ee41fc8ff729de384c5bd84850dc602f4b6e8075086a0e9c09089790ee24b8c3929283284a226a090c12118165b1c60e41218792229c3bf80bf8a0e525a05ec3f90836532c17b40998a8602641fc88468033178c06285430032048419682eb033202fcab782f71e1e100cae8822f17ea2bfc5f393f5015e02f40f58ecc817f55b41a6833305de3c3c05f84032ba2026c5fa8beb17ce06c4444812517e208b4a7c433382820bda175c2eb082a211a196c41105fa2d3c7878317abaa13847a642fd88860a0a090c0190bc60d2c1438199035e048420480eb2ade3c3c17e81c1175230b45878c0b026e02bc0f58e8a85fb1024787828703d607fc05e82cf891624f406f40bd87ba109421482f31cee227c3de866b0bee07ac89681d322be454405e412183320a1c090956f05ea0b3c17bc4151e0d0bd613081c1080a3fcc978889f15de2d541f78137015e58d2090c28707ea17dc0908c1c859f3c3c150c40516c50506aea944900f648ec7a6412184c20ff47f992f103d625ec1f796a0803303142f1843f02420b3c54a86b10032034c2e7814114b655bc1f89407113a2254413886510a6482c94883fd1e0e3a642c2866b0b92109421482f31cee0a849c193328543239c15085f9109e200c3c487bf045244b20a0d3b907f23d741a6814107fa0ba402d809b26664d22069c11b0a86375414180990bb20bac66995d51eba0b0c1a6869d0836090c1994019952a10fc2f185430382227444a886524164a441fe82eb00320fecab78f06803355b418a85850cd60b5c161834d05de3a6405f8e77013606c40898125003208b406988e7129e3c1c2128eba85df5754a24831300fa0eea175c28301321764aea834d0d3a4f4a167c121018a178c1a580eb16462a540d681af08124ecc36781c1113a214c16880eb059d0b461658deb10f90b3e21f93b303822274157c85310ca209c54282a187322ab494c8a60824310fc16785e306960a1c54a8199087e070444a920b25220ff47f992f107de0a841fa897b080e0aba062c5e3049611e469382d1018a5bf409084030bea2fb2090c6b10d9e02cc0e286f32a360482062d3b3069610240cc80eb08c603141ee8f0f2dfa0b7e0e0889f0bea07ac3de8b03240e2ffa168c47905a25bf45a786cf0166105c09042d1850e5bf4063c479038222549058c6b060d031606395f500fa03120a0d2911506229c3bf850727d5038e2f193b3069603acab7814101c60702075c40927660fd44bd80ea859f2a5417e841715010a1e1f9836300860e7c153841b0d1a4deca6f869722d508ae45488a710661dfc1af81c1912e4a0a04cc099050505065318ae915ae29f456585ad1565038e44d8833113a209c17a83d1157e29dc55b8049157102ce35882de8157178c055814101c602ca0a0cd9b0a86168c2d0874f095219dc11e808128bd04e6b2581df03ca4112071c0ab0bc61d84125822b05de0704071945f2cae4bec001945f0102020c33b811f0362026cb2b96172c7212246cd813902820bdc63292cd02bb0fc4b8641418006020404186770362026c23c8141086a0cec90e86e12d961ab40ae92cd045e4a4c55e422f880657441f88afe82bb0bac52d8a950756130c0ae4141800606c404d83fd08221b84b6586ad02824b3455e84792522229c3fd822f038b1b3c1f4812105bd050623c82eb14b62a0c94884c3028104e61ee841508520e5c18b873b0d5a04e41a48c5e827304e455e82872df904e61b682ea81c7092c1158dd51b361d8409c82f71ae60a3420d841d082a0e7418881cb01c60524018802b0ce6071462f40e38006038a0e2d3a7183e303428c89332e0a5c3209cc24b157a092c1e1813881c701ecb2b80df01c618c41968329059d058e1f481208273000c367813902361d8416883cd0e220e4c1ca965725f60bd42618933038a058c39283410e020cec1fe8434879b0b4436781390bb2112c22a82f5098624cc0e2816306820cec21a83910799115697d93a7069a1cd419d82fd2525112e36783fd083a4a3c9d388ab114e2c8c17a88530efe1b9c261940702c5) (ReplayFast.packedGroup 6 0x251a102c44905f6070444d8833040a2edc66e8ccb00923312102c1c1113620cc44e8827087630ec44b8ce5040a155ca6842fb8006579c1f98363276611143a883a3073e3c242dc841b277a199a177c1d71b360304b0b945f07e60d8c9d9807b073a4d5c7848f4c85630ac460081d705de1af417d889d104e11241a0c43b18250c5e21d8cfe85f72f449c593eb25e60fc43928b3d1a6e0dfc5e942f18ff257541e742d387da27141f189c083ab4fd49ec93eb198506a6a6f82f08287339c2fa8aba815b0fc45324019835200642ed80ad062e2922056c1a905a60064000824b0236050c98c813118ba316c2ed82fb1882301c39292f3113e1ef444a92251086226c426889d104e075c1c0834107d2067cb8b887b03aa074429c8537057e0b0405686f7122608a43df8777135e17ac4bb4341ae0632c217dc00318b61c9429d800102361d8c20588f527664dec1f9827906c64e1407086a9088e53b458f973b0eca10d444d83a7284906a60d480190567176c622893718c906a60d480190bb627ec0d482b30e4a4a0c44e88530d6227d42f5965f144d0ace52a85eb146106a60d480190bb6310c6008c130e4a4a0c44e88532b2506a600c82d304960bec0d48c0d0bd62fea0d4c7252506227c3de8895244a210c44d884d113a214c41488270002046c98c813103ae153425f82b3070206a41f4819f2e2e21ec0ea81d10dee14e429b82bd057e0b04056891304521efc3e087990eee20340678959125106a63929283113a214c35881a9066717ac5f442fb85f61d3213cc40b28660fcc0d3827885f7000415982fb113a214c50995931a150cb62f58c8085f7525c9c583f107d2329497d8b14856712fc358840b276650cc9bd81990566253419686f105f50cb625f86b10eb24a0c4d193af11390c5eb8a8a5285df34f4176cadb0bee33e2173c9fb05ce26fc2f589b485cf17bc2f68a3485c71d14ba140bd817a2b7a16dc5eb15810b4e00c85db05a62a2c00c82d30bb62dfc62342d58bea30c2169c2b1152e0b462f58a84859f17ac55f42b18bda17bc60f4287907a16da11ec23d152e09fe2f38a8884c30cf4235423d8bde17a461d41cb833a48620e2caaf148e29e20d4d65f1909058e0018763088a4d0205ec5ef2e3d02ae56f85e715ad00660558a010156281c05580191b36178c05e8163056216847128a0508e6035c44e886510be27fa0b1c131140a035c44d8833140627e4b2389f6817b00646cd80ab0d9e178c05e85430562168c2d087410e9e11cc4d88163251e22ac45388650efe035c42f8a4e82c7578c9d98cd6817b04c40b289bd137626e44db883501ad02ae05580bd18be316c2f18a9109ca00041258e2518ba05066148c0717e6314c60c935b0c2e1b5444e885d295e508458593b9189503066cd814f029a543403d802b01be35ca05ec0191b36178c05e80c109ca000401c85430b4616847128c650e8211cc058889d10ca5d0c62c40c1817a02ac00c8d9b0bc603041588261152d030605e80ab0032366c0b18aed050e072c08f945f2a1a030403d814082c702f405580191b3604c4064827f050d032655a8aeb15b22b3441a935a818358940f481e51e9102f605580191b36178c0b184e50002092c71285430b4616843a084730192302c0e2945f035201ec0608c610d66315c616885f0e524a8c431886507fa21cc44796b307f202f20e2d20f047a133c03f86c0819311cc6cd81310162227444a889f1052219490587bd25220ff410c821d033203240e2885f180a31b461383e91112075462480af25f62c220e2c4730d9e302460d85192cf1058e05580191b36178c0b185430562168c2d0874f08e60714130c287023e0984a2f41c5952a2a4c3929283113a219442f8a8e82c702ac00c85e302c60714b7e42879ae650d414684151b6a429489d81c72a5907166cd86b1050e0d2c6b99435051a0ff420a81c529550a1e6cd827f823e517ca86826180f605047a64163877a04c40654141813651ea065ca930e4a4a0c544889b1066591c2f88ab6817f2b542f88abe8163525c0b19282803300645008019140e006451280b10236178c05585c914060a1c0a08585140a22e439280d7113a226c44a886510a62134905950513e64a04af18cd3032227fa058c0191402006450385e30156006451285c90d9e280c06580bf03ae139450288b901ae227444d8895104e20a44328853109a482ca8289f3028216140c889ff0e9e52dc4fa84730a3212ec95e84db0a264cec05882d705c624b41fd8e4083231d0c328935512a60e64b3f9673296a0b6c14a96ff0bf1050694a89f8817f02fc50289b12bc6098205fc0bf144a178c1a581ad035e281436780d7113a2254429920b2a0a0ff466b80eb05a255bc4d881eb13e627fca5a91511db102fe4fc85f51361006605585e30032316c05f828718be3174548824b027a050478387432baa5cd410d82e903322d7c28e8bf2828338941ee83f905762c7c44a94011832301c6298b0b09761b5a05fc01900eb000454840198156178c00c807509ca000401c8c65017e3c1c3588c0d1c4a0f74a4b889d183e3964b9b40bf8d62303405397352772307c25d851909b6209c44e80be827b106c20a81911c1101d600c85e3015601d41438c65152e303409e82fd03320c5c787827f024a06c404d8141092509fe0a081eb03fa))))) (q (q (q (ReplayFast.packedGroup 6 0x4b8cb63405b8002016c0699735041a3c1c2128429074248d418940498356169c22080b30d2a40aa018c031152a011e02185e3003200c40238049049601d4af385a11b3652dc3a092690b0a000471285c90892031c04c87250152227444d8141109a214c43288270e4a1ac4090843b124a064460b40a9a506075497983e918dd0266000813d0b0a38942e48c5b12821ac4058889524164a444bc805b01a65cd40cc809880eb11246068c5f01622274413843b183d01260238019008600c42248a91016222744138a8308762a12023c0430bc6139402185e3008e17341a540478092006402195e70bc652dc3a785a112ba00c4023843f069606b40cb923b26a201ec1a49449112e01d494186b105ee22749ed82ae809300640188043008e2a5c21f82fb112e01d494186cf0456038c44d928f150e3fcc549883300922a22023d5e70262366c2d080c90262032c5484043806200642ed85730ac6010c02382b30496153422480a9015a02bc621872518824a0c44e882706823002057c00114261d0c19983e9033e485c2f593f5113a226c44a885d10a621344219225078a0ff43b98c190e4a0fe422486b128465acc057846104ce527c164950e815f15bc5ad82e510fa3122056cb1f015a310c3928c410eca22744138c01160a4a6460940ad963e02b42f58bfb0e4a1d9444e88270bd64b9458040ad963e02bc15d929b015902be1f483f1162902b62f58c0925ca2cb2054c0ad0152350469e8ccf0e4a4a0c44e8827062d02a600080af0e4a02a41f48cb101aa4a6c94140a987f216149fa889d112a21744138843244a03540cf83c5015233645b99423278a3352054d3f5112a210c912889d10a620a441389910d7a12fc1c0855527da5c5c43d80a701ea02a429c8537057a0afc45b96d30b6e20dc41c879910061ddc40680cf0bfa25644d740d5996231cc21d8c84815f316c6598cdd0d620fa43b5889d104e10ec68540ad963e05743b5889d104e02b469e8317199d02b6606815d163e1dac44e882725ca15545a18519165d011e54a804707d22a941688a9c808f112406a889d104e055c1688a8a808700642b885730bb600c402180470002092c1b19611270a0fdc1d181a3034e083c12d828b006d011e0568047015e0fbc53940d5a7d60c12023c047015f03545764047887e02b422480af113a2254413920b008e055c54880eb07ea1ff494883fd151617ac9ed922112f60d6493493570ade29a436287370995055e55a8ae102ae1552023c047152d03ae1fa80eb2575011e0238a88815f525c0e240ad86c64e141fb841b073d010e00c85db006211240218001015a02bc23a8a62815f000421640ad800202bc05680d585b62b7a056c001163e2a2c15d889d104e00042f58a5d25ca2a9a023c5e71515010e00c85730bb600c4056804707e60d2420581a325be010c1d981a908c209aa056c0ad11ea011cab7836307e6031c78340ad81aa02b40558a8b07e2179c52f40ad815a2bb206ac449008e0fcc9d98349015e55bc02185b9085e106c06a8e911dde233418c8a68815f2b9c55a8aed14ca2b845919497015e4a6c9f6415784fa2b9a063ce6f242102ce0178035099a19ca03bc1fd12ad01ce2498eee808f0fcc0e687f8806300c41a18c648063075c00c80c7030e2a4402385e30ec2579c0588895241601cc2208077006252dc3a08b39252100c636780310e4618cc05983fd05f901de02385e300e602c444e88270d621d8422480770062150c2ec84b9181a307c28c84d680ef178c039844103ae1c2431982eb08220bf2039c1d72c7211a403f8083095e512499282f7247607e2023c1d70a9a176c2b8804700e617bc176407383ae06d4039858500ee0bf414084530376575421284291d1a485413d82b71d2e0bcc73b87a10bde100c4aa4077882a106c20e8377046a0f0417980fb0536211c0dd839b175e074a039c1d7036a00c4477841502ae1fe2023c1d7036a11240238c5b1a7a26bc66c89ad19621c940ce89a30d7a0fa43b386ff0a6614e429b889d113e4d9431488270f7a07ac15f82c10aaa0744850801b02f61284143404783ae06d422480470b0a081417e828108a606ecaea8425085208e4746921504f60adc74b8e9305e639dc03b87a1094216dc0fb81eb0dca266c4b3895b107e37047e0909100e61f441294205882a106c20e8377046a0f04179829b01f6211c0dd839b196a074e178897f1716012c3d04047808e075c018871911de1054a5e87f9073e575465a8dc51bd1011e6b995d50ff2105414640318006075c0ab827b056e1fe414184a107ba105421284290376525c1468e9705e63a4c73b8077113e05ac0fb81eb0f7a00c4a4381d31f8242444a882e106f21144023418783ae15cc6cd85e32bce061c6b980c10b421104aea8dd5051a105420d831102724cf41f883e904e2162c58941c187d21be437686f32a35061eb1c945f010611a2063c01907720ac42ed834b05de50042e681990bb6579c0eb8205018e16846489269032e48ec6698083010201ec0c3847108d251248bf8349006a0bdc14493db05ea5634166868f0671031e17d81c1112a482c2fa8199186e031c5d0950501d60fbc16f42058b9a176caf381d7040a168464894b724d2065c91d874f0106020403d818708e211a4a24803505ee4f6c1a4958d045e1a5c1e9434987e6) (ReplayFast.packedGroup 6 0x12842c5815883533c4c0d442f3a56a02e2178c6070009050e3ae84c10285006e00d956484eb09d43ed88fc85df07a47ca42eda9ee1664a1b42eb881600049c2893f2865094e4ec8a0f04a62832174c20702b90b9624382e383fe3a1205dd4f70e8d021e05d8086858b0b14b1342df85aa28045038a0513ea17ac16d89f329e627ea16dc6b12dae4d6a16ac5bb13ed0b4e20493b3069a0ba4a1a81c482571814304860102b90096012812a84cf009413342cb804a15a20aec02502b9001601280048243009409041a9804a06a213cc02504f10b260128d2e85830094b0c42bf804a533a063c025018d0af60128bca8577009425842b7804a248205cc02501710ad601288a08567009472542b1804a152a157c0250de905160128144853f0094712428d804a387a145c0252bd90a260128e0a850f009443f4283804a13da13fc0251bad09f6012863a84f700942af4261804a2f120c3c0250f29021e0128dd080e300946de406f804a4b12036c0251b5501ae0128d7c80b300946a64057804a221202ac0251a2100de012803680a7021c012c02504f622fc036806b00de01c41258056804b016402a85a104f6061c46d802500b2014c3008022830f08c40298055042e56bc45f818709ba0164000806d00d601bc038840b1f16150c2d48713083610541cf40d7882a1fe2012c06b00e2009413080d6804b009413d806d00de01ac03887ad11d9035e13d806d00de01ac038802500af1f244764027a976566a012c0250c2256ba012c057117e01ac013802500e2035c20581b900720986a79852a81af09ec4684057883e01b40138057028e09f202bc05300aa085c130827b11a622fc06b83f911d60fa420d841d0c0a015a06bc27d082a009c45f806b004a48e4130805300aa484ca1c821704f622fc46988c707ca09ec02c80550b42035c470426184f622fc036806b004e0094029805500de085c4748409119209f40a3961107e648e4463835704c109f620a88bf0ff253ec277954884f7016402a827d0b42075c13d427d8c020154029860f282909ee3e489810be6264a02bc05700a601542d8427183ca3d8a0c3c5bb030d04ae0959141036109ae8f8821884cf046c31d801884a7497c02d423b8d86536a11ccf0d1de60c64774423597c627ac0008a7a845f13542ac422b83ee07c483d40e3969e038a0edd3bb03b504f66b993bb027906460c8859917bd08161b3839e8133047404c816684031c0c4e74159a5fa05620fcc4a128b9079e1c8829c83ab0ca411d936083a75214a0d41d1871200620e6c171283d072e00089d2838b0c24a3093a722e502662cc8593013106ee2599196834f04941009396834749fcafe419f8dc249e20cbcff513a9050633f81408323011493a414b853e052a0c3c055263505ee39287430e010576002861282af38fc29e40db86ca036a0a5c5b91bbd050e368878282830b4c1ef413d827a3ca40fa8fc0827b07a40ef8f26825f068450c81cb19410486300800481eb281c075c9f10802274a071cb6507fe04bc55240e183ce0ad2069c32f01a60cbc46685e70bde2ae206dc25b0739035e2da852e81ab17d418040d3919a050a03bc0771ddd001630280048007000c37440cb80060e2a064c003289d031e0019250817b000c33740b380060bfa058c003064902be0018df8815b000c22240a98006120204cc003029501d600194ec80b7000c9f340458006521a018c0030d550066001872080131ac4b9740058032001400485dd13f500269448005803217740028c45000a24dc01840058062011400c85dd0bc2026400288dd00b601d454580010236310c3a18c131882541436d86b101620ff444e886510a60e640548009187d02a699c8bee80eb01d4545405b914e1dfc02d80b11881001600c85e10bba0114018809901520014055c5eb1831001626986b10d9e02c42f5889d1136219442982d100020dbc08d80ab16a61034509800500131d3c00486e10f4a1fd49188d9b02be10a4217834f069a36ac78b866d08c900164268005182d02ae5f48c1b07d20f1a054c2d100eb0004205943302360fcc37a926d270a068c39581a70151001639286cf0d624d544a9885f0ca201d4b3f96730526126c373800501f6269204cc031003217742f78b7e80b74a0c59d403198ca00642ee8c470032178402285dd013200c40008a968063317c018805b112a210c44e885310ca02ac61780ad183e5a145fc40098e9e1034165821b0432036c00485451bd6167a056c0030e9e046c1b183f3088a36ec37a852d0332102c2e584c1158502ae35880ab015a02bc60f80e12d0a0e6463640af9a165a1465940ad8d62346468a8ce501c20e62055c11b06c60fcc54b92df2866102c0d181a727b64dec054c1a90a8a24fc34b84c7255a13da04cc5ed183d01d69aa82e32cfe1b9c07d937480b74c0c941876527622d0cacc8e1517c1011600c824b0bba1784022805b017a092c2f780aa80b7016c46e82d515b62b745629371159d016e2f7827e808b092c19740318e4a1cbc68c4019806200642248045140a280406b889d104e27cc21d89f4808b00c400c8449008a176c024d28513f5011652b8a2714aa294c3929283008a28d2023c7431405010e03d80de8063006402185e3008e00c412580012bce16840b080491816366c9348e25027a031c62e805b183a)) (q (ReplayFast.packedGroup 6 0x23ca3a877706de00040258dcb0052357c04582231b0500a601988190f5e000c6d98d99011e1864020880f009a186c08a877728ea0dbc000880d1072012c6e596cf09a658546c186190c2a00a4722860d1c8203bc108404b9b32070c0488d5f286a360a019c80f0f6201040018db3009a017430d86190066044c08f87770096372a019c0331c8a51e47244067901e1ec40018db3009a017430d861902321ddc025c091011a360c6af943503ae054a019c80d107200a60018db300ba162c2db400380ba186430a80031c7200cc6cc811d29ce16140338e3d28de391424f94f10066366408e804b0051019e01480331b32539c2c2811d000638e430b861520da2074406890100971534a3640338052069c6e580031c72010430d8619022e00cc1038d83009602443bb880f013239143018e48806700a40018e3900ba185c9ff85850066207441c906d1c7a165c722849f026500ce01481a71b96045c0018e390082186c30c8615101a026472285971c7a014424b877908ae024404684d31b0624246af40298242392200dc6011c91000e00180078c123922001c0071b96000c9dd8d990036386c02e8de5037a00a43e2838c8053000c0148e410c32207c0b48bdf0b0a165c2278e3c800f000c0d3929702d1000e00d8e1b0052390407d805d03ae000c0d3820d041e37946c18e37063a4bbc4d440039b9600a472080071c8a12840eb801b1c3601746a980331c7a128c21e80670412081c71b8d83063a143c4d488810f3a134c41d856f2bce1ce42a685b71c9e161424886590005019e014800702b901962c29366806700a472080071c8a12840eb801b1c3603ec30c850b0b12074c1748d82800f00cc6e5800700cd00ce0eb80291c82006c70d8619024a4c24a06820d28de38dc2c28d831c7a0c7422794830acd001e01e80331bca12b40c481d70036386c0148e4101f601740de8065000e02440468d831abe403414792c30932033471e4065822e00cc6f281bd007a075c0148e4100ba186c30c80650f7e1ddc02881291c7900ce0eb80291c82006c70d861b0c32185c0d38209040e372c71b8d830f1e0c7402580911c7a26a4a37879b022604743bc803d1b3100a60148e45006618346f240338052391401992972776372c6cc81df02ee26c2019c0291c8a00cc033d1a31b3100ce0eb81791c7a014400d8e1b01ee00a4722818900ba00f40bb82250f7e206c3ea81850a9a019c0b395d700de00cc6e58961011a357a033c1890c32185c2c2847f0906393c033851101da360c70782a3036d061602e81d7044a1f043d387bf1036062430c861724ee511c0898dcb02ce08342c28d830a22120a0bcc0291c8a13a4724402980520882076c61b0c2e09dc18c831b1c6e084c6c140298956006c70d81850aa204340769397277600a471582bd1c9d00a66cc802b0c2e185472782a903763814707837900520c5418d80dd1b0503b60d38dcb051e061400d8e1b0c36185c10482071c6e360c076831d084e1e743eb82771c1e5884727401b803605e46f28185049905e600d8179031209360c38e4e844316ac0b4417f8b5605e6110816882ef07240de8d5f1b96202c7244169800a392200dc17700360572037c61b0c32059c0b4811303ae1ddc126401b82ee3794720805d0c3618640c484ad1c9e0ab4a5c806f1b06041c0258d5f0076022c0bc940d02ce539c0898d990ff2006c2a685c682f318642c285971c7a4ea4a41844e82ef042c0c2817700a60ab47274177895e393a04cc49f013105be156806e8133186430a855308b1019607c822480c70a4c70d82b71c9d017602e8de502e236cc0bb8d99023a05f4715817f1c8a01940b68d530c32185c30a94e7013251bc2c2854d0ada38f4ace8e3880bb019403186190c2a01740d38db302de05cc6cc8e2b272a09442a687d310320b1202ec05d00ca18646e584311c5606040bc81731c8a36646d993bb29ce075c10385850b2e360c71e851103a50b160ba84591c8a15b471c42518c361854ba5885b06de094470242c39f6e07ec7994253a0f607ec7c64241848207940f48ead286a3d12120d0571d9e07eca1a8f6281d7029caee4013802607d40f88f4480273d5c0fd904680130bf400480130bd627ea009c2f705fa002418b8a570bd6292a004ca0505fa0bdc1928013058a002412987430da2134ca8285f10bee26c417a89f907fa0b7c118800502ba03ac84992730562574c161834d0d2a1a74120833084a70c041298009801222aa129d5050bee0ff44d8828704a622749ad89c92419094e2fb89b12a0a0ff414380eb0d661b4442986eb067617dc4d8950507fa0a1c16f8231000a094ca4082b0858b004c17e82db1471004e501832f058a0c9417e86d105ee1acc16a801304a652d44e6874305fe2dc2129c8b9138627c436883e713fe22f41ae40138ec2161408d836f0a9a1d3c66988f504a64a0400989c285ab0c1419242c5864a0bf417b832f06020ccc1ee84d3023615342fb89b10bb60b5463e972d29fe0ac49b1869528aa4e941624333a41a2274004c85300110cbe19288f106090c9617e82f7062f295439286d10d6652ec94143118bee17cc522430585fa0c062f889f885ff0cf4375886f2416087c17f42fd94660bdc51a82fd00110bfe63589b085fb0efc51842fb825649ca17bc51913e90bd66ee928e82b3) (q (ReplayFast.packedGroup 6 0x161c072831506520cac0ee830321520b8411f4017852a0a6414d90b321520be485e4015807a00540218146802b00f4091811300163b0c85180f1277654c42e98015001600f4a02856d2776412c8518171009a005c86e8ec3007616ec30590e309fa127426a822f155617945544017a42600f400594050ada43740c78ec3051e06dc87184fd09aa2ac453a83a900b50056a98904b214605c4872858b2bfe1aea005c00b048a107c005c00b085600f4005801729ee0e3c1c483970236366c2a6804f200a0104031960b007e006c00a804b0302539c2c2807522ae10a4028849b2b761e2a00dd4f71b36006ca73404b837e005c01e90052776075c00594f7072e018c01f838f2c16013c020838902360054214817d2b7608a43e1855b1e323c7403a9246802f002c21581dd00be046400b801502ea1094b05804b12d63b5c3d887bf045210a4add40418082016e212960a802f013c005842b007a1094b058041009e002c215803d00be005c21495bb0b0e11b40c7811903ba582c4b587ab0f720dbc3f38001028e016c18a8327068e0b5c06c405b80560d84a5f404b801610a4027800b085600f402f804d2c1605cc08c81dd12d61edc3d992e7008202340df87b103f2368402580630076161cadd8681010a134c3d491568097040c1cb82f9053a56ec16b9583016a453c26988b080830a6414d806305f2161a019c70d0e2e168a005c03d242603fc0c5805b048e019c005804b00ca05cc0009537028e01042a6802b0c22183c21980dd00ba00cc0e2867d00d1019e6b681c71c9901961b7805b009e00cc191814a80b710c4909404f80b610c401e804f00b6002c032836f086600ce123804b0066071ca8391d280cb10ac02dc05b00ce00f40279213072e018c1c7960b05320e24802836f00ca017c6cd806f003600540c083ad0fde1fc43ea87cb070e502c214858705c208e2037d4e7007901960a8821880b700f40279213071e582c1cb806305320dbc9dd81dd00b6017a027c03d29ee01bc909806703ba017c027811900ca020c040816d031e063400a960b052a25ac3dc87b70f621fdc21487bf29ee077400088cb2c1656ec96083b10b5e08a45449165253e02ea032c03d29ee01bc02f811900ce013c0ee92130002053c0a3808b01ce040c0808da10b0e0a4c212960b02e6054c46587b70f620e0c8d580150ada0192045c02b0002037a037c03d29ee000407f818b2a6e01040a3854d0c22183c21584330056017402580dd02ea55449ea867f00d3474c8ee81ef02b1019e16c910c80cb453c0df8f1080c743e40df8ee080bf3abc0df906080bb3c840e391de8097012c757405b823205cc980896a8097071c841404181fe062c9be814700560dac9f780dc807b261401e842b03da4dcc0e38e9e807b3f447618131014e073c0f6842b130900ce7578ef31d863c343d58efa805300949bb401b8b32016a003cd9b29ee15dc1c4807529cd000e00d8033005238e46a9861700be39142568003007a0b746cc818f0ada02c43a785c6800739040038de501f200a471c80031b66017430c80411abe018c0328d99022a072411287bf10361ec491e804b2a5d0196033806480c7000c6d9800703ca3792020c065008200a471c80fd24523922020c065000e379472080031b66360c0f080671b320454020808b1abe392402f8e451c8200a471c80031b66159427a95e71c7a163c031406780be023c7224065800e379472080031b66372c08c81d900ca360c048804080cb372c0328089011a357c07e802900ce38e2032c0071bca000c6d981d9023200a471c804d00ba186c30c87790f8201946af80fd0126019eaca8e4880cb06fc93840638c32185c210405f82fe001c6f2404181de00a471c80031b66013402e861b0c321de402087b30a1a0554025c0651c79010630d8619266d00a630c86150052006c722849f0132115c22c8d9909a6153472480411c8213546af943b0009010600d803385e23922014c029093a390424f8e450bfe3922014c0291bca203c3d888170fa2206402080031b66018c01980e700be07346e5403380ce36640208819006639140018db3009a0174034804b1c360a6c14982971c56383c7278e05169a0e449cf404b800636cc026805d10320104034828f006639140338d99031e0aec720804b1b0607cc25a8e4e809700cc72280671b32063c0148de510261e4c407881b008201bc71e804b020e357c1138dcb011f5724724406f8c32185c0374067808220640148de500c6203c3d8806680df143423e4067800655c46d94063800636cc026805d03b207840f18dcb1b0638dc3c88e1b01ee01a414982971c1e393c0ea8e0480bf186c30a805f01ee03c470d8d5f027e247416b824f1c0900ce1108029902e1f6c0208033005215340318e450aa636640c5945f00ce372a031c8170fb600cc40987931032203c02080031b66013402e861b0c321834720806f01ce042c07f810500d2386c6c18d5f00c60a6c14b943f0116383c7158e0505ae1ddc0f381151b3101be3068e410326205c3ed8033101e206c02080031b66012c0618e3c809720640018db3009a017425387bb051e01a407780fb1b06386ca5c8e4e8067185c24f849d092e39147208e4f1c7a064c08681bb2922383c1488e04805320643d7880f0082000c6d9804d0c3618640198d99022a) (ReplayFast.packedGroup 6 0xa7c2ce806480f308c42a180ed016a01e40ae40ed803a2804000836f18b608c40eb94f30b0a16ac2dd8c2918be31743978c070e864bcc44d8895109a482c3ab80ed04320874a6495d502563ef4a2980cd08524042076cc5b0e860ff4206949916bd02ee0fe8fbc803b007434a80238256424a00ec2fb29e60074b6780ed0a8604ac30786112df608b42d0825d2bce4ab49ca80231e4a480426a91f6804706545fe401d85f603b4a798585025653fc00b80ef2992182c16f801d025617240118c0d0a32307a011cf0b211a457481e95d5243e562c2fd401d825603b4a7f80ef05be424ca7980172782182c17d94c90b56028c07980f70176008c543801d1509008ea0a9435122a07947de401d8a323c2c81e95d50bee04dc011801d14e502ee3a181a50002046c13e828b19a603e4a4d80ba81f319c480e8c0e81ef03cc09580ed29fe03bc16f860b05f6005ca64909329e630ac60d8519207a3c2c09b95d5046a007401140f3a9e63024a7980ed025653fc07782df05f617042df85ab17f603cc0d585f7150503cea7980ed0256005c5f3874317fa1ca43678c0b0d6207049aa83e90eea4a1c5418c0516a20ff4158806d290103be2a196fb0b420cdc0ae40ed81de04ac07640f1851a104c15940efa9e600ec0959273041e424c34e820d034e1a5415894ff02c253cc2a18001056a1d3c8d9859d02ba574c032c0ef1b363a14b2a8511262e095c032826904864d2c808825916a503be08d936d2a4222c412f88f3193503b6a799273034e4a5c412923a81cf055cb9640278d62009a072c4b509660572071d2b12776049491d86df0105036608d81d0818354dc06040d3943e002452440cd82e611ea064cf5121560c7c7a940c3989602ee628975b13fa092c626975329e6313c601872525e622744299593182902e61da83b300a502d6002909281630aac4d340af8b76532201dc03b140102a613f8a530012289a052d5e3140d027e000808a8027004c0fe81ff03ee3cf204cc1ff03fa3d2a038c1fb1f3101667a890b8809f45e48ba837b23950036163804f001e041416395cb00b2095400796cf012a0414163823100e24a94012800c80e3004404f924280b3003c08282c72b965b3c04a841f29be4e149c8888d0e161c7c1b58059251600dc22f84c72be2195477f404f883e0f5a007c30900e2029404c8947058e013c38983d307b2102c08f93b3268652c420f8711274e003c09585d0801f03a4054812b27761d44007818f0b760522007c67106e6003a054c74f01a50276095941480e30b1c027871307a60c24187840b00e204ac38983d92e962caca699523040218ac0ae4071858e013c38983d3083e0272027c0a9009e0b1c9d394b106122cac038924d0102116c63e92de80e32caca3883d900e209b4385808102c502a602793a728c252c41848763270a584412d80ad013e4ecc20593bb2ad219c408d80a90366026c095841f23c23d344d840a5a76616e204fd22304f61734a7f404f813a107c11894032722010c09595230e3e183c02785a301a50276a588099128e10d409583fd0816020c0458a9114062814503949313f9026616394b10612509c20d83d2812706cc04d94148123047c19f8988811f274404685eb138d02362ef89fa8117022c4f189dd0bd627ba045c9ef13ba27a400489db29e617c44f0405f80a2017a042c40f2bb5020e243945280eb0fdc05c406f83ae038a034c20d1951019e2ff82f080cb184423b4063805602ba030cff300c20fbc66d406196c60fbc7f9405f807a27c202ec9f113ae016e1f18a0480a301441f48c7a80a32bfc1f88bf68087069c021404fa7224884a6a8024809b1014631404b82b654ca021c3d506d64e5a020c2530586073c73e81fb1d5900fe9dd8205272d00f66348a04807700244f9402d8456431c0fe9044802b07f40ff8f428017002ca1a800b275a00541fc8000802b00b40058015000234d49d695d50d8e569ca7d930500630d3426f9720805b50d4005401b882a285a00ac00b286a082c109970a8017002c00d90a3007a00540009213071e43140be839721520a6476180f106de075c1d687f329d5006e1188014802f16ec12e4015802a107c005803d002a005c859801b217a0a4c76180f32776412c01d802d005e00ac04e946d0a9a4ff419890e928324384307806121c900b6afe8014803710cc00a40179d8621049dd904b01fe062c30890e302ea43a48cb96210952437487084d50872163429a854d03450056005803d2776412c76190a3242600541b78397071e42a486280170036161c17080a521b20ca478a401b8646224a00bc00b007a484c00a838f218a0e5c854836f1d8637649dd90b300364394064823720960a6485180f102e2013430590e3002e126424e90e121ba16549b3401ba09642cc14c8ec3214603c40b8804d0076006c871810324b20c541c387d50fde1dec1d784950b66037c92c802f013e0274016401b846e0a64250801784ea24e418a8893217900560058ec3214603c4909803d00760054017802b013e02749a38147029a4314041818f0a9a439400b801b2776412c0b8804d01ca00b487187a100c2161424690e0805b01346ec806121c2582424785852e2219543c58031093e18bc86e401b807a002c909801500564d1c8628017013e00b476190a31bb24eec8258171264e)))) (q (q (ReplayFast.packedGroup 6 0x16a052d3a700b5027ebaa80090006023c2f7808b8df60fbc1f08c9e80b704ac2ea404fae5a000c047804f0012016ca1a805d8256261202dc003011e013c0048281025603e2023d435082a0a02011c0090006023c09c964129ee50d43fc400980ae017c004808b06b6000c047805d014a281439886b1277e4d9444a81a1008e52a2001c00100ea000c118809f07ba015c50289f50da20b7c0ae851527d1000e02d80030002002404f8075004608c40328057140a4efc3588895020e10d41db80ed138603bc4fa40ed801201d4118806505be281402b86b1020e4efc44d87eb02ba008c0048231140a10d41d3837d04920c2427880ec820f0ff420693dd13a503b603a8231140a1cc4011800906b610d41d3837d049203440b080ed04360c24b90930481df002415c814313f503b650280090332596c0a683091385034610c826b115a04b4068405b8002027c02d800880bf019403a404d811e102c20683fd009a281cb9f810100be03bc14280ed0e4a1ffc44a8843244a1a2c623405f883a105409591b0809b102c20683fd00be03dc35a804d0e864a4a02fc0ef01f6017c0bd40fb96c60cf407b40ed968e0cf45cc408f952e015c16880ec80a7043c029403d8396102c4e9938506c6046c49d83f326f64df4a6f81a91e261a5c34f86a9014232ac07d8e2d0462023c175803d012f025c2f195ad28a65324b70408f8816274c07d823107e6537c9be937b014206a408d83630d3e3c4c6558e2d270a16ec08b815d2cba46a404740fb8496274a07ac0f501f633440328b5881f703d45388065172617b45c040f5847a015c07a830701d903d65388b8d0be62e02079c369020d034e1f9800e80ab1d8c02a40c183fa045205ac3f7021502b649d827881570fd405a403187f200c2054c1d70279023e07e91e0811b065c2a0403d8506117c01e405794022a440808c410156317a02ac3f505a5013e0eb80c0807b1b0c11d88f309664c3201dc159225e07fc7b04023804601ac027803b0012023c15c808d00ea119c5008a05007a27d442580c2809f013c0548433004601ac20e81a91e26015407d853f29be10bc16f815d00ae10f423092690b3e1684acb839d05d9015e29f97330159015601794e3083a537c2f0805508ba140c34b82df00ae0f4a056c2010af602b40a340a9809e28aa035c02300d604ac1a689d306aa0d4c0548075001203d45008a050a761ac49ee808b028a00ea054c02300d604ac20e81a9009e4f6cb2c853f0e161c4c95b94f725a61694515404f883a0a1c0274023885e008a027c41d1e2610cc02740238256008a027d22d2d1a06ac19082cd042a48740b3402380ea10742198023009e366c10c821d0fea543408f832124da06e2027c2df004610cc0ae92d1009e09fc05480d30bd603ca027c2a51d02013c045415983d65b120abc41501c10556a1a81538256514a0a8d34301bd03feafe802b272d037611880ff272e00ac06e414b841a052a0a7c94708324eda0a6c3e7294901c603890888297026c959413383d64182080c065049502fe125807580ea27e2043cf59214607d47b540378d8e4dfc043803680eb4a54503400980ea28240048a1480eb2864505830129e617ac508401d81de0404099801d017e0cec1fa8075046a0fbc095800d001e44e4ab182ee80eb03bc0998101067601d206ac1092ba6149c05c4075ac220fd4163800f01aa20ac1a4825b023e01d4920813782560a2206ac3630d19007608080bf1aa217bc2fa8d3f003a0352099cb6117ea3184acf8c6282032d8400080ef2cb2318c01c806518c21ac4aa5832d193903be07b804d940603bc05f8b61067a01340808137025604ca09bc3f115c63542099c411082a107c20e91131e76038c31f410181de02fc5b0804d067a04dc07780bf16c2013419e82d70266052c095810082970fc4571413381de02fc5b0804d1aa20fc409591d28203469c21980eb020103be077833d16c103be0a58133172e04ac0778b8f0bd62df20a5c00107e6527420a81378256193a099c2d7026604ac09b841d236104de09b949d23a504de077800106c64b7c65591b1105e3fd490e80b103e503ae8d380eb13423bf2099c3f118c1048e08d819081ab290c1258ad501aa34c2090c135282902fe05f8c5a823b40bcae7808280330064a7c936b0c8904660b796210625045e2ed85e1049608c407d411583f609c2089c2cd270d04360da84c5023e0d22085c36305e5041e1b58036820304040f581f72131040689781df218d037e14081d7286a03849dd87f901be4b2c015816b00ca0b9a06fc28103ae0384477843526a200ac06f893d0206046c0c8815c81fb12cc1d240fb8bc616ec00240b38622059451a4025aa46026c012811f006e005c09a93312686184ca4087510165013e027837480d717142e1806a81f31054a7d40f7962203e4581806501ee2c1207ccb110be22c0207bc5eb160103ce50d8009145d0326a298415262d0166064805881df0194164803880eb490408f80950e220d1442c8b2b00f601d409f40ed952e2a2c54285f1003a2a2205fcaeb017e0b3c56e40bf95d6007405f40b58866003203cc4ed11c90196011801d1521008e2a1807900ca0b7c2cc8001056a008a032c079043e08c400e94f30a861d8400280b502ba280493994ff05621a5434e80a32ba60004034820f04ce) (q (ReplayFast.packedGroup 6 0xff4021802500560004157824a804b023c1fe8043004a002421880df008e4d4c00c4047811e0ff40a84043884a0096012803987e6002401580010026023c00183fd085604ac01c801927f653dc023403980560004009956300910096001800907fa003c02e823304624b3c015808f00260056086802507a6515c092801501ee0fac0344025811e003c00183fd06d6010c01c804f004901761fe800f0256537c0048435243a3fd402f80630e260d8c03083d700aa01740114063801e00247fa921d02560ff4a6f83d507a601843a795d7017e008e011808e80c31a7ca6e8665030e52e430981292e760064047405f87fa002421a94df263d01769a995f724750126015808f02960122027c02b010a17bc1b8403b812a026c01d40498176011602e924c801304ac004805b0006013c02c8013008a00ac04780490136052c0d9811f01750126004805b0006013c02c8013008a00ac04783fd00924eec023404f8856002602c808f059a0ff49bb92bb06d6000c09581b3012a026c01d804f0011017603d932480b34ecc02ac0010055013e118807680934ecc000808f07fa0062022d3b30056000404783fd275a4fec00c403b83ae00ac00c93bb00e500e61508c64805701d40328049140d00a620582ca804b023c00a93f90007000c10f8003002606bc0d68025025600a4a7f80f2804b107c012400380ca009400180750072004cab6860f00564e54012812b086210ac1cf871f06ce0a22015c0030236176c0734029804a04ac215826107a50096032803b0056004c01280452686026c095801329fe00a2022d43500ea022c6534025805600ec0099435011e009403a8ca7023e0172012c02b009e00ac0958013079600ec09a815d286a023c0228761004a020c0fe8132804b004c01294c8809f02cc047403b8076023c0959415008b00ac9588012807f039433b403b8202017a015c10100e9008e4438018802306d4008402198c252746318bf50042105c501401b83ae004e02b8011083e004c008801b011e07dc0f880230c124222011c003085600fa009c011086608cc00d808f03ee07d40788023244200ac0278013277601dc79982cd270203d473e833d038627442f789ca8057008c00882330856544200dc08f0046006c0158013006704ac005402b80660b9a00dc0110046006c001842b0085006e008801b2776015408d803b004610cc307808f27fe4e5c0158127008a018c3a7803f0846016c1d095f9246a0c4c02c806f21ae42e485790c121a63d5c75e81810526144424d88f88077008c008803b0006018401fc431007d018621580108077037416680768067004421580230566000c03280110466023c09d80130c12319a00dc01b0047107c008401b80361d8c3b0808f004604bc0ce819b18f1008e008808f1b9e07f40ff8dad01fe35da00dc76105cd004604780110ec61c644778003082a106c00d839f00ea4eec16f80328037023c008812b003623ba008c023000a0044043808e804700440478601050235cc054813117be1054a7d82de8023023c00893bb00e10046a1a806b0046000c047803b02460b7c06b80108077019400289852312281a011d4350046019c4c2806b00ce49cc173402380d602040ae80610b2e008c089803a810301aca1a801102ba035c16f4071825654c2035c12b286a261403a40618e16064202ac3f3029d00ee20a83d88047257408983da8033008c0608f4503d2415a007c05b01560064205841d001e00eca1a808f02565054958806527f500ee00c840b00b610740079435011e02ac054828d026204aca7d82e6803302ac00c8055011e488402d807106b24d5c01d812b00d6018466b406ba4424f6c00c836b00b6537c38f8289011e0154038835926ae030484480e305cd006602d94df27b6488403882c7000202ac03581a906b210d400795cb054e0064a244077834e5d249cb40618002023c034806107de319200cc36b0e3e1c4c385805b00e20b1c3b186c7018e0c2c44684c708be006432a95a880e30d8c34683f700e258440d680db016a1c4409b4071acb20b1c1fb926d083a0d8cb08868d128e4904069406983ae3fcc5d5405b87f20fd4001402d8d9a009a008c0e10432023a001c02d083e00b42158002801302640384003802200242c880110012000c04785f71969004601680110006023c111805b002b0054129405b8022069c016c00300120044016805b011e01a4baa85f70b2101a6047803b194e01a4a1a811f00ed016e0018011011e016c27094350139016e040802d0006004402d800881031074016800902a600b400180112ada023ca7b924d259a02040a096b50121022e08f815280b7329c08f8154805b000c0048011005a016c047805d882a04ac98b804703fa01a47de405b8022000c08f81b10146543463e81b4808f0b8c98b402d80060044a1a84e1014e10540478241004703040f581ff1e7d0046001808f005a016c023802d0006023c008813929ee016c0048023286a031202dc009005a0174001802d29ee00440478157027100b621580110006023c01681f503fe107c863402d8022016c7aa8003286a0024047841f005a04aca7b81ec80b700440048003011e07dc20f802d1f1a53dcad3901e809f3e140fb8f5280230024001808f0022013c04585ed0b210046119843302820f7404f80a50022) (ReplayFast.packedGroup 5 0x2400793bb041e53dc34f937b025602bc08d8d9b26c6069c0ae84ed08ce14a429d81450d961a6c28a859d000e067c065913d29ae0ceca9d805101d61bac971949d002321c43bf9576801f00440068009015e0574095800e8023003400480af02ba16842528065023e04ac0008011002e052400a96dd00b2034200ac1d7081622b401240118002075c006812b02ba1684a0795d30f52087420a841b009a4cf41ce960d23c1003e090808e80130024006c41f0462023c00680148013007c001801100460064095800f001204fc06440238026007e095801f29f6008c4c2401f806e04ac125801f041a1614000836f0006075c00c88ad00523ef4a298269085214c406690108053026c9d6805b057e035405c85bf02b9007e00180010032007c01b8029012a04fc456943d016e016c01c4029803e04ac01194fa803f04aca29802f000604ac4c2943d115a3a14a2981d70852032420a8425202203a418e80b70a620224067879d0fe60a6c000836f0256098c1d64019825601f401485150c22040c0878109130a514c001901107ba006401d88ad287a032402d8415016e028400f949d01f62534013403b825600a430881030212000c00c802f28a500660478019002100a6119802902562614a29803b03ae0004001824b06de1614214842520220444298814b019a3ef201dc12b0052261403d808f247602ec06440298256041401494fb0046004a014c07f00fa01ec8068105012a00a40008003006e22b4a1e80b7082a00e620d82be806f04ac017840b001209ba014c07f00fa01ec8068105011e48ec04e4025809a107402d80368047016c0eb804d2c65006e4a686e680330b94a2940158026000c0da400d8256006c0eb800d002a00649dd929702ba003c004811d0055005600d81d72686006c006812b03ae4ecca1a8009008a4c5c015400d8256006c0eb9523001a026c10180f308564dda006c02b0466006c0d3800303ae00242158431001e012c020810d2e95002600480230052004c101802b0866023c00183fd085610c40068014804700a4047800300120ff4009802302ba549c00c8125007200ea011c3fd0052004c0478003001204ac01f80230032558c012843507e60122012c029011e0ff400480130046009421294df2bb207ac0fe80f5209e0c64826403f80524a5c009403b807606ca014c029005f0fcc02a4029801200f4118802500060ff4a6f81a91e2600bc01580010496046c9be937b270a00a434b8005008624fc493809704ca00fc14140438002046c12585bb022e4b4c2d04005805e00ac0008ff7023608c448891b302be057400295cf28a60524160808c804b))) (q (ReplayFast.packedGroup 4 0x4d740878af1066a3b24028894d003a009c07d40118d4e04ac1ee842900b60cd47138b23003a03ec008801a802f1c64353815d0a2a04ac08d9363089214ec294814508ce0054214805b066a2534713801d0f462c1c19e8b5a802b02c489e4005800e0024057800f034e057409594f70236366c9b193bb00ca047c002965d09d602b405e4005801202bc00781a702ba04aca7b811b1b364d8c255853b2776083c032811f002a005c2b795210b3e00d4456802f00b25964002803c802f002400793bb29ee366c0d3820f015e0574095811b26c612ac00a95d3000e14541068065023e118405681b9017a0284356862f0d8a478409583dd08520cd44a68021003200b400b401998ae55dc44e88530dd603dc19e8b5c802b14ec3a7838513aa036421a4007801202bc00781a702ba04aca7b811b1b364d8c25593bb041e08340c180650d1e1a6c34f86cb000e574c9bd88ad2a42005400f86410032506493494c4803f0e5c13280530869006628a812b0c82061c479811901fa0c3401083dd004e005e07d92e32369005608d839107660e14ac440078012003c6cd8467015e069c0ae86cb0d361a3c28a812b29ee046c9b184ab08924eec107820d0306001c93494c50dc601b401883132a7609cc00a8c632e5e21cc431886d18a900563d180c2800f) (q (ReplayFast.packedGroup 2 0x34001821a8003003409580032426002400980010496046c00282171b3616ec9b1807902b900160198003801204ac08f800504964ac4047800d0006024a002c007001202bc00781a702ba14546cd853b025653dc08d93632776083c106818300ca00143b186a70e1a1c64a3388ad0b3e005ca908011002a) (ReplayFast.packedGroup 0 0xac02b812b0006002c00680010006002420a800503b6023a002c001082a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35468 : (runProg 6 (evenMask 217) (s35468,get4 s35468 0) p35468).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [48] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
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
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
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
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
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
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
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
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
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
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h27 h46 h47 h52 h64 h78 h91 h96 h103 h112 h124 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u128 (R u112 (R u96 Z3300 96) 112) 128)
  have u126 := (R u128 (R u112 (R u96 Z3306 96) 112) 128)
  have u120 := (R u128 (R u112 (R u96 Z3310 96) 112) 128)
  have good : Claims4 f s35468 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3596,Z7098,(R u1 Z4 1)⟩,⟨Z732,(R (R (R (R Z4809 u27 27) u78 78) u91 91) u120 120),(R (R Z7838 u46 46) u52 52),Z732⟩,⟨Z1568,(R (R Z5446 u27 27) u91 91),Z1568,Z1568⟩,⟨(R u128 (R u112 Z2492 112) 128),Z6354,(R u128 (R u112 Z2492 112) 128),(R u128 (R u112 Z2492 112) 128)⟩⟩,⟨⟨(R u68 Z171 68),Z3839,Z7252,(R u68 Z171 68)⟩,⟨Z950,(R (R Z4952 u27 27) u91 91),Z950,Z950⟩,⟨Z1790,(R (R Z5539 u103 103) u124 124),Z1790,Z1790⟩,⟨(R u53 Z2725 53),Z6725,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4158,Z7413,(R u68 Z366 68)⟩,⟨Z1119,(R (R (R Z5091 u27 27) u91 91) u103 103),Z1119,Z1119⟩,⟨Z1974,(R (R Z5742 u103 103) u127 127),Z1974,Z1974⟩,⟨(R u57 Z2929 57),Z6842,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4552 u103 103) u127 127),Z7570,(R u4 Z566 4)⟩,⟨Z1313,(R (R Z5267 u103 103) u127 127),Z1313,Z1313⟩,⟨Z2187,Z6058,Z2187,Z2187⟩,⟨Z3337,(R Z6967 u46 46),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3647,Z7129,(R u65 Z22 65)⟩,⟨Z758,(R Z4843 u78 78),Z758,Z758⟩,⟨(R u96 Z1643 96),(R (R Z5464 u27 27) u91 91),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6456,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z218 65),Z3879,Z7302,(R u65 Z218 65)⟩,⟨(R u68 Z1004 68),(R Z4976 u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1836 4),(R Z5565 u127 127),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2747 117),(R Z6746 u52 52),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4322 u27 27) u91 91),(R Z7432 u52 52),(R u65 Z421 65)⟩,⟨Z1158,(R Z5135 u124 124),Z1158,Z1158⟩,⟨Z2046,(R Z5793 u124 124),Z2046,Z2046⟩,⟨(R u121 Z2945 121),(R Z6874 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z615,(R Z4692 u127 127),Z7637,Z615⟩,⟨Z1338,(R (R Z5318 u27 27) u91 91),Z1338,Z1338⟩,⟨(R Z2237 u111 111),Z6146,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3388,Z7016,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3732,(R (R Z7168 u46 46) u52 52),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u65 Z849 65),(R (R Z4872 u78 78) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1694 65),(R (R (R Z5484 u27 27) u91 91) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2608,Z6545,Z2608,Z2608⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4006 u78 78) u103 103),Z7344,(R Z276 u78 78)⟩,⟨(R u53 Z1043 53),(R (R Z5010 u103 103) u126 126),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1885 53),(R (R Z5662 u103 103) u127 127),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2763 53),Z6774,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z469,(R (R (R Z4357 u27 27) u91 91) u124 124),Z7455,Z469⟩,⟨Z1192,(R Z5171 u127 127),Z1192,Z1192⟩,⟨(R u121 Z2119 121),(R (R Z5836 u124 124) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2999,Z6904,Z2999,Z2999⟩⟩,⟨⟨Z655,(R Z4752 u78 78),(R Z7674 u46 46),Z655⟩,⟨Z1464,(R (R Z5371 u103 103) u126 126),Z1464,Z1464⟩,⟨(R u112 Z2275 112),Z6233,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3470,Z7053,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3786,(R Z7198 u46 46),(R u4 Z154 4)⟩,⟨Z901,Z4916,Z901,Z901⟩,⟨Z1746,(R (R (R (R Z5506 u27 27) u91 91) u124 124) u126 126),Z1746,Z1746⟩,⟨Z2659,(R Z6638 u46 46),Z2659,Z2659⟩⟩,⟨⟨(R Z330 u103 103),Z4088,(R Z7379 u46 46),(R Z330 u103 103)⟩,⟨Z1088,(R Z5035 u127 127),Z1088,Z1088⟩,⟨Z1954,(R Z5708 u103 103),Z1954,Z1954⟩,⟨(R u117 Z2845 117),(R Z6802 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z532,Z4478,(R Z7479 u46 46),Z532⟩,⟨(R Z1256 u27 27),(R (R (R Z5219 u27 27) u91 91) u124 124),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2166,Z5990,Z2166,Z2166⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6936,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z710,(R Z4790 u78 78),(R (R Z7764 u46 46) u52 52),Z710⟩,⟨Z1506,(R (R Z5414 u120 120) u127 127),Z1506,Z1506⟩,⟨(R u112 Z2385 112),Z6302,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3534,Z7074,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3613,Z7108,(R u1 Z9 1)⟩,⟨Z737,(R Z4814 u78 78),Z737,Z737⟩,⟨(R u96 Z1581 96),(R (R (R Z5451 u27 27) u91 91) u124 124),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u128 (R u112 Z2496 112) 128),Z6378,(R u128 (R u112 Z2496 112) 128),(R u128 (R u112 Z2496 112) 128)⟩⟩,⟨⟨Z175,Z3859,(R Z7261 u46 46),Z175⟩,⟨(R Z967 u91 91),(R (R Z4957 u27 27) u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1799,(R Z5547 u120 120),Z1799,Z1799⟩,⟨(R u53 Z2732 53),Z6732,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4214,Z7417,(R u68 Z373 68)⟩,⟨Z1123,(R (R Z5097 u27 27) u91 91),Z1123,Z1123⟩,⟨(R u47 Z1979 47),(R (R (R Z5750 u103 103) u124 124) u126 126),(R u47 Z1979 47),(R u47 Z1979 47)⟩,⟨(R u121 Z2933 121),Z6848,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4598,Z7581,(R u68 Z581 68)⟩,⟨Z1320,(R Z5282 u124 124),Z1320,Z1320⟩,⟨(R u47 Z2194 47),Z6078,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z3353,Z6976,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3684,(R Z7135 u52 52),(R u65 Z27 65)⟩,⟨(R (R Z783 u32 32) u48 48),(R (R Z4850 u78 78) u103 103),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R (R (R Z5469 u27 27) u91 91) u120 120),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R Z2582 u52 52),(R Z6486 u52 52),(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨Z237,Z3883,(R Z7316 u46 46),Z237⟩,⟨(R u68 Z1012 68),Z4993,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1854 68),(R Z5578 u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2751 117),Z6752,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4327 u27 27) u91 91) u103 103),Z7439,(R u65 Z428 65)⟩,⟨Z1172,(R Z5140 u103 103),Z1172,Z1172⟩,⟨(R u112 Z2071 112),(R Z5804 u124 124),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 Z2949 57),Z6886,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z640,(R Z4705 u127 127),Z7644,Z640⟩,⟨Z1409,(R (R (R Z5325 u27 27) u91 91) u126 126),Z1409,Z1409⟩,⟨(R Z2241 u111 111),(R Z6162 u52 52),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3415,(R Z7023 u46 46),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3738,Z7181,(R u68 (R u65 Z65 65) 68)⟩,⟨Z864,(R (R Z4879 u78 78) u120 120),Z864,Z864⟩,⟨Z1712,(R (R Z5494 u27 27) u91 91),Z1712,Z1712⟩,⟨Z2613,(R Z6553 u46 46),Z2613,Z2613⟩⟩,⟨⟨Z281,Z4056,Z7356,Z281⟩,⟨(R u117 Z1059 117),(R Z5018 u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1905 117),(R Z5678 u126 126),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R Z2805 u120 120) u126 126),Z6781,(R (R Z2805 u120 120) u126 126),(R (R Z2805 u120 120) u126 126)⟩⟩,⟨⟨(R Z488 u78 78),(R (R (R Z4366 u27 27) u91 91) u127 127),Z7461,(R Z488 u78 78)⟩,⟨(R Z1207 u32 32),(R (R Z5193 u27 27) u91 91),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2126 121),(R (R Z5867 u124 124) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3010 57),Z6912,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z663,(R Z4758 u78 78),Z7692,Z663⟩,⟨Z1472,(R Z5381 u127 127),Z1472,Z1472⟩,⟨Z2295,Z6248,Z2295,Z2295⟩,⟨Z3488,Z7058,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3806,Z7216,(R u4 Z158 4)⟩,⟨Z911,(R Z4926 u103 103),Z911,Z911⟩,⟨Z1760,Z5522,Z1760,Z1760⟩,⟨Z2663,(R Z6666 u52 52),Z2663,Z2663⟩⟩,⟨⟨(R u4 Z335 4),(R Z4108 u120 120),(R (R Z7393 u46 46) u52 52),(R u4 Z335 4)⟩,⟨Z1098,(R (R Z5054 u124 124) u126 126),Z1098,Z1098⟩,⟨Z1961,(R Z5719 u103 103),Z1961,Z1961⟩,⟨(R (R Z2881 u52 52) u64 64),(R Z6814 u46 46),(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4517 u103 103),(R Z7499 u52 52),(R Z544 u91 91)⟩,⟨(R u121 Z1279 121),(R Z5233 u126 126),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2175,Z6010,Z2175,Z2175⟩,⟨(R (R Z3181 u46 46) u64 64),Z6941,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u47 Z714 47),(R (R Z4795 u78 78) u120 120),(R (R Z7792 u46 46) u52 52),(R u47 Z714 47)⟩,⟨Z1510,(R (R (R Z5420 u27 27) u91 91) u103 103),Z1510,Z1510⟩,⟨(R u47 Z2414 47),Z6312,(R u47 Z2414 47),(R u47 Z2414 47)⟩,⟨Z3553,(R Z7078 u46 46),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3633,(R Z7114 u46 46),(R u1 Z13 1)⟩,⟨Z745,(R Z4818 u78 78),Z745,Z745⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R (R Z5455 u27 27) u91 91) u103 103),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u128 (R u112 Z2500 112) 128),Z6410,(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩⟩,⟨⟨(R u1 Z186 1),Z3866,Z7293,(R u1 Z186 1)⟩,⟨(R u4 Z973 4),(R (R (R Z4962 u27 27) u91 91) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1815,Z5553,Z1815,Z1815⟩,⟨(R u117 Z2738 117),Z6736,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z384,(R (R Z4254 u27 27) u91 91),Z7423,Z384⟩,⟨Z1127,(R (R (R Z5101 u27 27) u91 91) u127 127),Z1127,Z1127⟩,⟨(R u47 Z1995 47),(R Z5765 u124 124),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u121 Z2937 121),(R Z6859 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4619 u127 127),Z7592,(R u68 Z589 68)⟩,⟨Z1328,(R Z5290 u126 126),Z1328,Z1328⟩,⟨Z2217,Z6110,Z2217,Z2217⟩,⟨Z3373,Z6995,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3696,(R Z7143 u52 52),(R u65 Z31 65)⟩,⟨(R u112 (R u96 Z794 96) 112),(R (R (R Z4856 u78 78) u103 103) u124 124),(R u112 (R u96 Z794 96) 112),(R u112 (R u96 Z794 96) 112)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R Z5473 u27 27) u91 91),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2599,Z6510,Z2599,Z2599⟩⟩,⟨⟨Z249,Z3954,Z7327,Z249⟩,⟨Z1018,(R Z4999 u124 124),Z1018,Z1018⟩,⟨(R u68 Z1862 68),(R (R Z5583 u120 120) u127 127),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2755 53),(R Z6762 u52 52),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z440,(R (R Z4334 u27 27) u91 91),Z7445,Z440⟩,⟨Z1177,(R Z5156 u127 127),Z1177,Z1177⟩,⟨(R u57 Z2089 57),(R (R Z5815 u124 124) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2953 57),Z6891,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z646 u78 78),(R (R (R Z4736 u27 27) u78 78) u91 91),(R Z7648 u46 46),(R Z646 u78 78)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5336 u120 120),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2252,Z6182,Z2252,Z2252⟩,⟨Z3422,Z7041,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3754,Z7190,(R u4 (R u1 Z92 1) 4)⟩,⟨Z888,(R (R (R Z4899 u78 78) u120 120) u126 126),Z888,Z888⟩,⟨Z1726,(R (R (R Z5498 u27 27) u91 91) u127 127),Z1726,Z1726⟩,⟨Z2639,(R Z6562 u52 52),Z2639,Z2639⟩⟩,⟨⟨Z303,(R (R Z4064 u27 27) u91 91),Z7362,Z303⟩,⟨(R u117 Z1067 117),Z5023,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1919 u103 103),(R Z5694 u120 120),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2809 53),Z6786,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z493,Z4386,(R Z7466 u52 52),Z493⟩,⟨(R u96 Z1216 96),(R (R Z5210 u27 27) u91 91),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2140,(R (R (R Z5872 u124 124) u126 126) u127 127),Z2140,Z2140⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),Z6919,(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R Z675 u46 46),(R (R Z4767 u78 78) u127 127),(R (R Z7728 u46 46) u52 52),(R Z675 u46 46)⟩,⟨Z1487,(R Z5393 u120 120),Z1487,Z1487⟩,⟨(R Z2342 u111 111),Z6266,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3495,(R Z7064 u46 46),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3827,(R Z7225 u52 52),(R u68 Z163 68)⟩,⟨Z916,(R Z4936 u127 127),Z916,Z916⟩,⟨Z1764,(R Z5530 u126 126),Z1764,Z1764⟩,⟨(R (R Z2713 u120 120) u124 124),Z6713,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4120 u127 127),Z7401,(R u4 Z345 4)⟩,⟨Z1103,(R Z5070 u124 124),Z1103,Z1103⟩,⟨Z1966,(R (R Z5723 u103 103) u126 126),Z1966,Z1966⟩,⟨(R u57 Z2917 57),Z6823,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4522 u103 103),(R Z7510 u52 52),(R u4 Z551 4)⟩,⟨Z1290,Z5252,Z1290,Z1290⟩,⟨Z2179,Z6030,Z2179,Z2179⟩,⟨(R u47 Z3230 47),Z6952,(R u47 Z3230 47),(R u47 Z3230 47)⟩⟩,⟨⟨(R u47 Z718 47),(R (R (R Z4799 u27 27) u78 78) u91 91),(R Z7801 u52 52),(R u47 Z718 47)⟩,⟨Z1520,(R (R Z5425 u27 27) u91 91),Z1520,Z1520⟩,⟨(R u47 Z2418 47),Z6322,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3582,Z7085,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3641,Z7123,(R u1 Z17 1)⟩,⟨(R Z754 u111 111),(R (R Z4825 u78 78) u127 127),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u96 Z1638 96),(R (R (R (R Z5460 u27 27) u91 91) u103 103) u120 120),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6450,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u65 Z208 65),Z3875,Z7297,(R u65 Z208 65)⟩,⟨(R u4 Z984 4),(R Z4968 u103 103),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1825 4),(R Z5558 u127 127),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2742 117),Z6740,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4282,Z7427,(R u1 Z398 1)⟩,⟨Z1134,(R Z5114 u127 127),Z1134,Z1134⟩,⟨Z2033,(R (R Z5787 u124 124) u127 127),Z2033,Z2033⟩,⟨(R u121 Z2941 121),(R Z6865 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z599,(R Z4638 u124 124),(R Z7616 u52 52),Z599⟩,⟨Z1334,(R (R Z5312 u126 126) u127 127),Z1334,Z1334⟩,⟨Z2225,Z6129,Z2225,Z2225⟩,⟨Z3382,(R Z7005 u46 46),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z35,Z3726,(R Z7150 u52 52),Z35⟩,⟨(R u1 Z819 1),(R (R Z4865 u78 78) u124 124),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u1 Z1663 1),(R (R (R Z5479 u27 27) u91 91) u126 126),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2604,Z6537,Z2604,Z2604⟩⟩,⟨⟨Z257,(R (R (R Z3989 u27 27) u78 78) u91 91),Z7334,Z257⟩,⟨(R u53 Z1032 53),(R Z5003 u103 103),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1871,(R Z5655 u103 103),Z1871,Z1871⟩,⟨(R u53 Z2759 53),Z6768,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z461,(R (R Z4346 u27 27) u91 91),(R Z7449 u46 46),Z461⟩,⟨Z1181,Z5166,Z1181,Z1181⟩,⟨(R u57 Z2102 57),(R Z5827 u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2980 121),Z6896,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4742 u78 78),Z7662,(R Z650 u78 78)⟩,⟨Z1447,(R Z5364 u103 103),Z1447,Z1447⟩,⟨Z2266,Z6210,Z2266,Z2266⟩,⟨Z3428,Z7046,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3776,Z7194,(R u68 (R u65 Z118 65) 68)⟩,⟨Z894,Z4905,Z894,Z894⟩,⟨Z1736,(R (R (R Z5502 u27 27) u91 91) u127 127),Z1736,Z1736⟩,⟨Z2647,Z6602,Z2647,Z2647⟩⟩,⟨⟨Z315,(R Z4079 u103 103),(R Z7366 u46 46),Z315⟩,⟨Z1077,(R Z5028 u127 127),Z1077,Z1077⟩,⟨Z1947,(R (R Z5704 u120 120) u127 127),Z1947,Z1947⟩,⟨(R u53 Z2819 53),(R Z6791 u52 52),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z518 u27 27),(R Z4406 u120 120),(R Z7472 u52 52),(R Z518 u27 27)⟩,⟨Z1235,(R (R Z5214 u27 27) u91 91),Z1235,Z1235⟩,⟨(R Z2159 u46 46),Z5970,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6928 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z706,(R Z4785 u78 78),Z7748,Z706⟩,⟨Z1498,(R Z5407 u127 127),Z1498,Z1498⟩,⟨(R Z2347 u111 111),(R Z6280 u46 46),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3503,Z7070,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3832,Z7243,(R u68 Z167 68)⟩,⟨(R Z941 u27 27),(R Z4948 u120 120),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1782,(R Z5534 u103 103),Z1782,Z1782⟩,⟨(R (R Z2718 u120 120) u124 124),Z6720,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩⟩,⟨⟨(R u4 Z352 4),Z4134,(R Z7407 u46 46),(R u4 Z352 4)⟩,⟨Z1113,Z5080,Z1113,Z1113⟩,⟨Z1970,(R (R Z5728 u103 103) u120 120),Z1970,Z1970⟩,⟨(R u57 Z2922 57),Z6834,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4542 u103 103) u124 124),(R Z7527 u46 46),(R u4 Z560 4)⟩,⟨Z1302,(R Z5260 u103 103),Z1302,Z1302⟩,⟨Z2183,Z6042,Z2183,Z2183⟩,⟨Z3319,Z6961,Z3319,Z3319⟩⟩,⟨⟨Z722,(R (R (R Z4804 u27 27) u78 78) u91 91),(R Z7819 u46 46),Z722⟩,⟨(R u96 Z1537 96),(R (R (R Z5430 u27 27) u91 91) u127 127),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R (R u47 Z2423 47) u48 48),(R Z6334 u46 46),(R (R u47 Z2423 47) u48 48),(R (R u47 Z2423 47) u48 48)⟩,⟨Z3589,(R Z7093 u52 52),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3606,Z7101,(R u1 Z5 1)⟩,⟨Z733,(R (R (R (R Z4810 u27 27) u78 78) u91 91) u124 124),(R (R Z7844 u46 46) u52 52),Z733⟩,⟨Z1569,(R (R Z5448 u27 27) u91 91),Z1569,Z1569⟩,⟨(R u112 Z2493 112),Z6358,(R u112 Z2493 112),(R u112 Z2493 112)⟩⟩,⟨⟨(R u68 Z172 68),Z3841,(R Z7253 u46 46),(R u68 Z172 68)⟩,⟨Z956,(R (R Z4954 u27 27) u91 91),Z956,Z956⟩,⟨Z1791,(R (R Z5540 u103 103) u126 126),Z1791,Z1791⟩,⟨(R u53 Z2726 53),Z6726,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4169,Z7414,(R u68 Z367 68)⟩,⟨Z1120,(R (R Z5093 u27 27) u91 91),Z1120,Z1120⟩,⟨Z1975,(R (R Z5743 u103 103) u120 120),Z1975,Z1975⟩,⟨(R u121 Z2930 121),Z6843,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4569,Z7572,(R u68 Z574 68)⟩,⟨Z1316,(R Z5273 u120 120),Z1316,Z1316⟩,⟨Z2188,Z6061,Z2188,Z2188⟩,⟨Z3341,Z6972,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3651,Z7131,(R u65 Z23 65)⟩,⟨(R Z779 u32 32),(R (R Z4845 u78 78) u120 120),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u96 Z1644 96),(R (R Z5465 u27 27) u91 91),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6470,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z219 65),Z3880,(R Z7303 u46 46),(R u65 Z219 65)⟩,⟨(R u68 Z1006 68),(R Z4977 u126 126),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1848 68),(R Z5573 u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2748 117),Z6748,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4323 u27 27) u91 91),Z7434,(R u65 Z422 65)⟩,⟨Z1161,(R Z5136 u126 126),Z1161,Z1161⟩,⟨(R Z2052 u48 48),(R Z5794 u126 126),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z2946,(R Z6876 u52 52),Z2946,Z2946⟩⟩,⟨⟨Z637,(R Z4693 u120 120),(R Z7639 u46 46),Z637⟩,⟨Z1339,(R (R Z5321 u27 27) u91 91),Z1339,Z1339⟩,⟨(R Z2238 u111 111),Z6150,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3390,Z7017,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3733,Z7173,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u65 Z851 65),(R (R Z4873 u78 78) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1698 65),(R (R (R Z5485 u27 27) u91 91) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2609,Z6546,Z2609,Z2609⟩⟩,⟨⟨Z277,(R Z4018 u78 78),Z7347,Z277⟩,⟨(R u117 Z1053 117),(R (R Z5011 u103 103) u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u53 Z1888 53),(R Z5669 u124 124),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2785 117),(R Z6775 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z476,(R (R (R Z4358 u27 27) u91 91) u124 124),Z7456,Z476⟩,⟨Z1195,(R (R Z5189 u120 120) u127 127),Z1195,Z1195⟩,⟨(R u121 Z2121 121),(R (R Z5837 u126 126) u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3000 57),Z6907,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z657,(R (R (R Z4753 u27 27) u78 78) u91 91),(R Z7676 u52 52),Z657⟩,⟨Z1469,(R (R Z5372 u103 103) u127 127),Z1469,Z1469⟩,⟨(R u112 Z2279 112),Z6234,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3471,Z7055,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3787,(R Z7200 u52 52),(R u4 Z155 4)⟩,⟨Z903,(R Z4919 u126 126),Z903,Z903⟩,⟨Z1749,(R (R (R (R Z5507 u27 27) u91 91) u124 124) u127 127),Z1749,Z1749⟩,⟨Z2660,(R Z6646 u52 52),Z2660,Z2660⟩⟩,⟨⟨(R Z332 u103 103),Z4092,(R Z7384 u46 46),(R Z332 u103 103)⟩,⟨Z1090,(R Z5043 u120 120),Z1090,Z1090⟩,⟨Z1955,(R Z5709 u103 103),Z1955,Z1955⟩,⟨(R (R (R Z2857 u103 103) u120 120) u127 127),Z6808,(R (R (R Z2857 u103 103) u120 120) u127 127),(R (R (R Z2857 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z540 u91 91),Z4482,(R Z7481 u52 52),(R Z540 u91 91)⟩,⟨(R u121 Z1268 121),(R (R (R Z5220 u27 27) u91 91) u126 126),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2167,Z5992,Z2167,Z2167⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6937,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z711,(R Z4791 u78 78),Z7771,Z711⟩,⟨Z1507,(R (R Z5416 u124 124) u127 127),Z1507,Z1507⟩,⟨(R (R Z2399 u78 78) u126 126),Z6306,(R (R Z2399 u78 78) u126 126),(R (R Z2399 u78 78) u126 126)⟩,⟨Z3547,Z7075,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3620,Z7109,(R u1 Z10 1)⟩,⟨Z739,(R (R Z4815 u78 78) u103 103),Z739,Z739⟩,⟨(R u96 Z1582 96),(R (R (R Z5452 u27 27) u91 91) u126 126),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u128 (R u112 Z2497 112) 128),(R Z6386 u46 46),(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩⟩,⟨⟨(R u1 Z176 1),Z3860,Z7267,(R u1 Z176 1)⟩,⟨(R Z968 u91 91),(R (R Z4958 u27 27) u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1805,(R Z5548 u124 124),Z1805,Z1805⟩,⟨(R u53 Z2735 53),Z6733,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4218,Z7418,(R u68 Z377 68)⟩,⟨Z1124,(R (R (R Z5098 u27 27) u91 91) u120 120),Z1124,Z1124⟩,⟨(R u47 Z1982 47),(R (R (R Z5751 u103 103) u124 124) u127 127),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u121 Z2934 121),Z6850,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4610 u124 124),Z7582,(R u68 Z583 68)⟩,⟨Z1322,(R Z5283 u126 126),Z1322,Z1322⟩,⟨(R u47 Z2196 47),Z6082,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z3355,(R Z6978 u46 46),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3689,Z7137,(R u65 Z28 65)⟩,⟨(R (R Z784 u32 32) u48 48),(R (R Z4851 u78 78) u103 103),(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨(R u128 (R u96 Z1648 96) 128),(R (R (R Z5470 u27 27) u91 91) u124 124),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2585,Z6493,Z2585,Z2585⟩⟩,⟨⟨Z242,Z3884,Z7320,Z242⟩,⟨(R u68 Z1013 68),Z4994,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1857 68),(R Z5579 u126 126),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2752 117),Z6754,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4329 u27 27) u91 91),(R Z7440 u46 46),(R u65 Z430 65)⟩,⟨Z1174,(R Z5142 u103 103),Z1174,Z1174⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z5810 u127 127),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u57 Z2950 57),Z6888,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z641,(R Z4707 u127 127),Z7645,Z641⟩,⟨Z1410,(R (R (R Z5326 u27 27) u91 91) u127 127),Z1410,Z1410⟩,⟨Z2242,Z6170,Z2242,Z2242⟩,⟨Z3417,(R Z7025 u52 52),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3739,(R Z7184 u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨Z882,(R (R Z4881 u78 78) u126 126),Z882,Z882⟩,⟨Z1718,(R (R (R Z5495 u27 27) u91 91) u120 120),Z1718,Z1718⟩,⟨(R Z2634 u52 52),(R Z6554 u46 46),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z289,(R (R Z4061 u27 27) u91 91),Z7357,Z289⟩,⟨(R u117 Z1062 117),(R Z5019 u126 126),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1907 117),(R Z5679 u127 127),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2806,Z6782,Z2806,Z2806⟩⟩,⟨⟨Z490,(R (R (R Z4367 u27 27) u91 91) u127 127),Z7462,Z490⟩,⟨(R Z1208 u32 32),(R Z5197 u103 103),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 Z2128 121),(R (R Z5868 u126 126) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3011 57),(R Z6913 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z664,(R Z4760 u78 78),(R Z7693 u46 46),Z664⟩,⟨Z1476,(R Z5387 u124 124),Z1476,Z1476⟩,⟨(R Z2320 u46 46),Z6253,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3489,Z7059,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3809,Z7219,(R u68 Z160 68)⟩,⟨Z913,(R Z4933 u120 120),Z913,Z913⟩,⟨Z1761,Z5526,Z1761,Z1761⟩,⟨Z2665,(R Z6674 u46 46),Z2665,Z2665⟩⟩,⟨⟨(R u4 Z339 4),(R Z4116 u126 126),Z7398,(R u4 Z339 4)⟩,⟨Z1100,(R (R Z5055 u124 124) u127 127),Z1100,Z1100⟩,⟨Z1962,(R Z5720 u103 103),Z1962,Z1962⟩,⟨(R Z2883 u64 64),Z6818,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4518 u103 103),Z7502,(R Z545 u91 91)⟩,⟨(R u121 Z1280 121),(R Z5234 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2176,(R Z6014 u46 46),Z2176,Z2176⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z6942 u46 46),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u47 Z715 47),(R (R Z4796 u78 78) u124 124),Z7797,(R u47 Z715 47)⟩,⟨Z1517,(R (R Z5421 u27 27) u91 91),Z1517,Z1517⟩,⟨(R u47 Z2415 47),Z6314,(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3566,(R Z7080 u52 52),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3635,(R Z7116 u52 52),(R u1 Z14 1)⟩,⟨Z748,(R Z4820 u78 78),Z748,Z748⟩,⟨(R u96 Z1635 96),(R (R (R Z5456 u27 27) u91 91) u103 103),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u112 (R Z2502 u111 111) 112),Z6426,(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩⟩,⟨⟨(R u65 Z202 65),Z3868,Z7294,(R u65 Z202 65)⟩,⟨(R u4 Z976 4),(R (R (R Z4963 u27 27) u91 91) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1817 u103 103),Z5554,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2739 117),Z6737,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z387,Z4258,Z7424,Z387⟩,⟨Z1128,Z5106,Z1128,Z1128⟩,⟨Z2000,(R Z5767 u127 127),Z2000,Z2000⟩,⟨(R u121 Z2938 121),(R Z6861 u52 52),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4620 u127 127),(R Z7593 u46 46),(R u68 Z590 68)⟩,⟨Z1329,(R Z5291 u127 127),Z1329,Z1329⟩,⟨Z2219,Z6114,Z2219,Z2219⟩,⟨Z3375,Z6996,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3710,Z7145,(R u65 Z32 65)⟩,⟨(R u112 (R u96 Z804 96) 112),(R (R (R Z4857 u78 78) u103 103) u126 126),(R u112 (R u96 Z804 96) 112),(R u112 (R u96 Z804 96) 112)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z5476 u27 27) u91 91),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2600,Z6514,Z2600,Z2600⟩⟩,⟨⟨Z250,(R Z3986 u78 78),(R Z7328 u46 46),Z250⟩,⟨Z1023,(R Z5000 u126 126),Z1023,Z1023⟩,⟨(R u68 Z1863 68),(R (R Z5585 u124 124) u127 127),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2756 53),Z6764,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z452,(R (R Z4336 u27 27) u91 91),Z7446,Z452⟩,⟨Z1178,Z5157,Z1178,Z1178⟩,⟨(R u57 Z2095 57),(R (R Z5816 u126 126) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2954 57),Z6892,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z647 u78 78),(R Z4739 u78 78),(R Z7650 u52 52),(R Z647 u78 78)⟩,⟨(R u96 Z1431 96),(R Z5338 u126 126),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2256,Z6193,Z2256,Z2256⟩,⟨Z3424,Z7042,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3756,Z7191,(R u68 (R u65 Z115 65) 68)⟩,⟨Z890,(R (R (R Z4900 u78 78) u120 120) u127 127),Z890,Z890⟩,⟨Z1729,(R (R (R Z5499 u27 27) u91 91) u120 120),Z1729,Z1729⟩,⟨Z2644,Z6578,Z2644,Z2644⟩⟩,⟨⟨Z304,Z4068,Z7363,Z304⟩,⟨(R u117 Z1069 117),(R Z5025 u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1924,(R Z5696 u126 126),Z1924,Z1924⟩,⟨(R u53 Z2810 53),Z6787,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z514 u27 27),Z4388,Z7468,(R Z514 u27 27)⟩,⟨(R u96 Z1219 96),(R (R (R Z5211 u27 27) u91 91) u103 103),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2151,Z5914,Z2151,Z2151⟩,⟨(R (R Z3073 u52 52) u64 64),Z6920,(R (R Z3073 u52 52) u64 64),(R (R Z3073 u52 52) u64 64)⟩⟩,⟨⟨(R Z676 u46 46),(R (R (R Z4769 u27 27) u78 78) u91 91),(R Z7737 u46 46),(R Z676 u46 46)⟩,⟨Z1495,(R Z5394 u124 124),Z1495,Z1495⟩,⟨(R Z2344 u111 111),Z6270,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3496,(R Z7066 u52 52),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3828,Z7228,(R u68 Z164 68)⟩,⟨Z917,(R (R Z4937 u27 27) u91 91),Z917,Z917⟩,⟨Z1765,(R Z5531 u127 127),Z1765,Z1765⟩,⟨(R (R Z2714 u120 120) u124 124),Z6716,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩⟩,⟨⟨(R u4 Z346 4),Z4126,Z7402,(R u4 Z346 4)⟩,⟨Z1107,Z5074,Z1107,Z1107⟩,⟨Z1967,(R (R Z5724 u103 103) u127 127),Z1967,Z1967⟩,⟨(R u57 Z2918 57),(R Z6825 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4530 u103 103),Z7516,(R u4 Z554 4)⟩,⟨Z1296,(R Z5257 u127 127),Z1296,Z1296⟩,⟨Z2180,Z6034,Z2180,Z2180⟩,⟨(R u47 Z3231 47),(R Z6957 u52 52),(R u47 Z3231 47),(R u47 Z3231 47)⟩⟩,⟨⟨Z719,(R (R (R Z4801 u27 27) u78 78) u91 91),(R Z7806 u52 52),Z719⟩,⟨(R u96 Z1527 96),(R (R (R Z5427 u27 27) u91 91) u120 120),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u47 Z2419 47),Z6326,(R u47 Z2419 47),(R u47 Z2419 47)⟩,⟨Z3583,Z7087,Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3642,(R Z7124 u46 46),(R u1 Z18 1)⟩,⟨(R Z755 u111 111),(R (R Z4838 u78 78) u103 103),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R (R (R (R Z5461 u27 27) u91 91) u103 103) u124 124),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6453,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u65 Z212 65),Z3876,Z7298,(R u65 Z212 65)⟩,⟨(R u4 Z987 4),Z4970,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1827 4),Z5561,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2743 117),Z6742,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z404 1),Z4293,Z7428,(R u1 Z404 1)⟩,⟨Z1135,(R Z5127 u103 103),Z1135,Z1135⟩,⟨Z2036,(R (R Z5788 u126 126) u127 127),Z2036,Z2036⟩,⟨(R u121 Z2942 121),Z6869,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z602,(R Z4647 u127 127),Z7618,Z602⟩,⟨Z1335,(R (R Z5313 u27 27) u91 91),Z1335,Z1335⟩,⟨Z2230,Z6130,Z2230,Z2230⟩,⟨Z3384,Z7009,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3727,(R Z7154 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u65 Z840 65),(R (R Z4867 u78 78) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1680,(R (R (R Z5480 u27 27) u91 91) u127 127),Z1680,Z1680⟩,⟨Z2605,Z6538,Z2605,Z2605⟩⟩,⟨⟨Z264,(R (R (R Z3990 u27 27) u78 78) u91 91),Z7337,Z264⟩,⟨(R u53 Z1033 53),(R Z5004 u103 103),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u53 Z1874 53),(R (R Z5659 u103 103) u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2760 53),Z6769,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z462,(R (R Z4348 u27 27) u91 91),(R Z7451 u52 52),Z462⟩,⟨Z1182,(R Z5168 u120 120),Z1182,Z1182⟩,⟨(R u121 Z2112 121),(R Z5831 u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2981 121),(R Z6897 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z651,(R (R Z4748 u78 78) u124 124),(R Z7665 u52 52),Z651⟩,⟨Z1450,(R Z5365 u103 103),Z1450,Z1450⟩,⟨(R u112 Z2269 112),Z6214,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3430,Z7048,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3778,Z7195,(R u4 Z147 4)⟩,⟨Z895,(R (R Z4906 u27 27) u91 91),Z895,Z895⟩,⟨Z1738,(R (R (R (R Z5503 u27 27) u91 91) u120 120) u124 124),Z1738,Z1738⟩,⟨Z2648,(R Z6622 u52 52),Z2648,Z2648⟩⟩,⟨⟨Z321,(R Z4080 u103 103),Z7372,Z321⟩,⟨Z1079,(R Z5032 u120 120),Z1079,Z1079⟩,⟨(R Z1948 u46 46),(R (R Z5705 u124 124) u126 126),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2820 53),Z6795,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z520,(R Z4419 u127 127),Z7474,Z520⟩,⟨(R u57 Z1242 57),(R (R Z5216 u27 27) u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2161 u46 46),Z5982,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6933,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z707,(R Z4787 u78 78),Z7749,Z707⟩,⟨Z1499,(R Z5410 u126 126),Z1499,Z1499⟩,⟨(R u112 Z2375 112),(R Z6286 u52 52),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3505,Z7071,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3833,Z7248,(R u68 Z168 68)⟩,⟨(R Z942 u27 27),(R Z4949 u124 124),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1787,(R Z5536 u103 103),Z1787,Z1787⟩,⟨(R u53 Z2721 53),Z6721,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4146 u103 103),(R Z7409 u52 52),(R u4 Z353 4)⟩,⟨Z1114,(R Z5086 u126 126),Z1114,Z1114⟩,⟨Z1971,(R (R Z5729 u103 103) u124 124),Z1971,Z1971⟩,⟨(R u57 Z2926 57),(R Z6835 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4549 u103 103) u127 127),(R Z7553 u46 46),(R u4 Z561 4)⟩,⟨Z1305,(R (R Z5264 u103 103) u120 120),Z1305,Z1305⟩,⟨Z2184,Z6046,Z2184,Z2184⟩,⟨Z3323,Z6963,Z3323,Z3323⟩⟩,⟨⟨(R u47 Z723 47),(R (R (R Z4805 u27 27) u78 78) u91 91),(R Z7821 u52 52),(R u47 Z723 47)⟩,⟨(R (R Z1551 u78 78) u126 126),(R (R (R Z5443 u27 27) u91 91) u103 103),(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨(R (R u47 Z2424 47) u48 48),(R Z6336 u46 46),(R (R u47 Z2424 47) u48 48),(R (R u47 Z2424 47) u48 48)⟩,⟨Z3591,Z7095,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3609,(R Z7103 u46 46),(R u1 Z7 1)⟩,⟨Z734,(R (R (R (R Z4811 u27 27) u78 78) u91 91) u126 126),Z734,Z734⟩,⟨Z1573,(R (R Z5449 u27 27) u91 91),Z1573,Z1573⟩,⟨(R u128 (R u112 Z2494 112) 128),Z6361,(R u128 (R u112 Z2494 112) 128),(R u128 (R u112 Z2494 112) 128)⟩⟩,⟨⟨(R u68 Z173 68),Z3854,(R Z7255 u52 52),(R u68 Z173 68)⟩,⟨(R Z964 u91 91),(R (R (R Z4955 u27 27) u91 91) u103 103),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1793,(R (R Z5541 u103 103) u127 127),Z1793,Z1793⟩,⟨(R u53 Z2728 53),(R Z6727 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4194 u27 27) u91 91),Z7415,(R u68 Z371 68)⟩,⟨Z1121,(R (R Z5094 u27 27) u91 91),Z1121,Z1121⟩,⟨Z1976,(R (R Z5746 u103 103) u127 127),Z1976,Z1976⟩,⟨(R u121 Z2931 121),(R Z6844 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4590,(R Z7574 u46 46),(R u68 Z577 68)⟩,⟨Z1317,(R Z5276 u127 127),Z1317,Z1317⟩,⟨Z2189,Z6062,Z2189,Z2189⟩,⟨Z3351,Z6973,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3674,Z7132,(R u65 Z24 65)⟩,⟨(R Z780 u48 48),(R (R Z4847 u78 78) u126 126),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u128 (R u96 Z1645 96) 128),(R (R Z5467 u27 27) u91 91),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2560,(R Z6478 u46 46),Z2560,Z2560⟩⟩,⟨⟨Z225,Z3881,(R Z7305 u52 52),Z225⟩,⟨(R u68 Z1008 68),(R Z4978 u127 127),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1851 68),(R Z5574 u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2749 117),Z6749,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4325 u27 27) u91 91) u103 103),Z7435,(R u65 Z424 65)⟩,⟨Z1163,(R Z5137 u127 127),Z1163,Z1163⟩,⟨(R Z2056 u48 48),(R Z5795 u127 127),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2947 57),(R (R Z6879 u46 46) u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z638,(R Z4697 u124 124),(R Z7641 u52 52),Z638⟩,⟨Z1340,(R (R Z5322 u27 27) u91 91),Z1340,Z1340⟩,⟨Z2239,(R Z6154 u46 46),Z2239,Z2239⟩,⟨Z3412,(R Z7018 u46 46),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3735,Z7178,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u65 Z854 65),(R (R Z4875 u78 78) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1700 65),(R (R (R Z5486 u27 27) u91 91) u126 126),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2610,Z6549,Z2610,Z2610⟩⟩,⟨⟨(R Z279 u78 78),(R Z4029 u78 78),(R Z7349 u46 46),(R Z279 u78 78)⟩,⟨(R u117 Z1056 117),Z5013,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1891 53),(R Z5671 u127 127),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2786 117),(R Z6777 u52 52),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z482,(R (R (R Z4362 u27 27) u91 91) u126 126),(R Z7457 u46 46),Z482⟩,⟨Z1198,(R (R Z5191 u124 124) u127 127),Z1198,Z1198⟩,⟨(R u121 Z2123 121),(R (R Z5859 u120 120) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3001 57),Z6908,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z658,(R Z4754 u78 78),(R (R Z7683 u46 46) u52 52),Z658⟩,⟨Z1470,(R Z5379 u124 124),Z1470,Z1470⟩,⟨(R u112 Z2281 112),Z6236,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3472,Z7056,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3789,Z7202,(R u4 Z156 4)⟩,⟨Z905,(R Z4920 u127 127),Z905,Z905⟩,⟨Z1750,(R (R (R (R Z5508 u27 27) u91 91) u126 126) u127 127),Z1750,Z1750⟩,⟨Z2661,Z6654,Z2661,Z2661⟩⟩,⟨⟨(R Z333 u103 103),Z4101,(R Z7388 u46 46),(R Z333 u103 103)⟩,⟨Z1095,(R (R Z5052 u120 120) u126 126),Z1095,Z1095⟩,⟨Z1957,(R (R Z5716 u103 103) u127 127),Z1957,Z1957⟩,⟨Z2869,Z6809,Z2869,Z2869⟩⟩,⟨⟨Z541,Z4493,(R (R Z7484 u46 46) u52 52),Z541⟩,⟨(R u121 Z1270 121),(R (R (R Z5221 u27 27) u91 91) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2173,Z6002,Z2173,Z2173⟩,⟨(R (R Z3179 u46 46) u64 64),Z6939,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u47 Z712 47),(R Z4793 u78 78),Z7782,(R u47 Z712 47)⟩,⟨Z1508,(R (R Z5417 u126 126) u127 127),Z1508,Z1508⟩,⟨(R u47 Z2412 47),Z6309,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3548,Z7076,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3625,Z7111,(R u1 Z11 1)⟩,⟨Z742,(R Z4816 u78 78),Z742,Z742⟩,⟨(R u96 Z1587 96),(R (R (R Z5453 u27 27) u91 91) u127 127),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨(R u112 Z2498 112),(R Z6394 u52 52),(R u112 Z2498 112),(R u112 Z2498 112)⟩⟩,⟨⟨(R u1 Z180 1),Z3861,(R Z7279 u46 46),(R u1 Z180 1)⟩,⟨(R Z969 u91 91),(R (R Z4960 u27 27) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1813 u103 103),(R Z5550 u127 127),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2736 53),Z6734,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z378 68),Z4222,(R Z7419 u46 46),(R u68 Z378 68)⟩,⟨Z1125,(R (R (R Z5099 u27 27) u91 91) u124 124),Z1125,Z1125⟩,⟨Z1984,(R (R (R Z5752 u103 103) u126 126) u127 127),Z1984,Z1984⟩,⟨(R u121 Z2935 121),(R Z6852 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4617 u127 127),(R Z7586 u52 52),(R u68 Z586 68)⟩,⟨Z1325,(R Z5284 u127 127),Z1325,Z1325⟩,⟨Z2198,(R Z6094 u52 52),Z2198,Z2198⟩,⟨Z3357,Z6992,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3691,Z7139,(R u65 Z29 65)⟩,⟨(R u96 Z790 96),(R (R Z4853 u78 78) u103 103),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u96 Z1649 96),(R (R (R Z5471 u27 27) u91 91) u126 126),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2597,Z6494,Z2597,Z2597⟩⟩,⟨⟨Z243,(R (R Z3915 u27 27) u91 91),Z7321,Z243⟩,⟨(R u68 Z1015 68),Z4997,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1859 68),(R Z5580 u127 127),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2753,Z6755,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4330 u27 27) u91 91),(R Z7442 u52 52),(R u65 Z431 65)⟩,⟨Z1175,(R (R Z5145 u103 103) u124 124),Z1175,Z1175⟩,⟨Z2083,(R (R Z5813 u120 120) u127 127),Z2083,Z2083⟩,⟨(R u57 Z2951 57),Z6889,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z644,(R (R Z4717 u120 120) u127 127),Z7646,Z644⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5329 u103 103),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2245,Z6172,Z2245,Z2245⟩,⟨Z3418,(R (R Z7032 u46 46) u52 52),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3750,(R Z7186 u52 52),(R u4 (R u1 Z90 1) 4)⟩,⟨Z885,(R (R Z4882 u78 78) u127 127),Z885,Z885⟩,⟨Z1723,(R (R (R Z5496 u27 27) u91 91) u124 124),Z1723,Z1723⟩,⟨(R Z2635 u52 52),(R Z6556 u46 46),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z290,(R (R Z4062 u27 27) u91 91),(R Z7358 u46 46),Z290⟩,⟨(R u117 Z1064 117),(R Z5020 u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1914 117),(R Z5685 u126 126),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2807 53),Z6783,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z491 u78 78),Z4374,Z7463,(R Z491 u78 78)⟩,⟨(R u96 Z1210 96),(R Z5205 u124 124),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2136,(R (R (R Z5869 u120 120) u124 124) u126 126),Z2136,Z2136⟩,⟨(R u57 Z3013 57),(R Z6915 u52 52),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z666,(R Z4763 u78 78),Z7706,Z666⟩,⟨Z1479,(R Z5388 u126 126),Z1479,Z1479⟩,⟨Z2328,Z6254,Z2328,Z2328⟩,⟨Z3491,Z7062,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3823,Z7220,(R u68 Z161 68)⟩,⟨Z914,(R Z4934 u124 124),Z914,Z914⟩,⟨Z1762,Z5527,Z1762,Z1762⟩,⟨Z2695,(R Z6682 u52 52),Z2695,Z2695⟩⟩,⟨⟨(R u4 Z340 4),(R Z4118 u127 127),Z7399,(R u4 Z340 4)⟩,⟨Z1101,(R (R Z5056 u126 126) u127 127),Z1101,Z1101⟩,⟨Z1963,(R (R Z5721 u103 103) u120 120),Z1963,Z1963⟩,⟨(R u57 Z2914 57),Z6819,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z546,(R Z4519 u103 103),Z7506,Z546⟩,⟨(R Z1282 u91 91),(R Z5247 u103 103),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2177,(R Z6016 u46 46),Z2177,Z2177⟩,⟨(R Z3183 u46 46),(R Z6944 u52 52),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z716,(R (R Z4797 u78 78) u126 126),Z7798,Z716⟩,⟨Z1518,(R (R Z5422 u27 27) u91 91),Z1518,Z1518⟩,⟨(R u47 Z2416 47),Z6316,(R u47 Z2416 47),(R u47 Z2416 47)⟩,⟨Z3570,Z7082,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3637,Z7118,(R u1 Z15 1)⟩,⟨Z752,(R (R Z4822 u78 78) u120 120),Z752,Z752⟩,⟨(R u128 (R u96 Z1636 96) 128),(R (R (R Z5458 u27 27) u91 91) u103 103),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6434 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z206 65),Z3873,Z7295,(R u65 Z206 65)⟩,⟨(R u4 Z978 4),(R (R (R Z4964 u27 27) u91 91) u126 126),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1818,(R Z5555 u120 120),Z1818,Z1818⟩,⟨(R u117 Z2740 117),Z6738,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4274,Z7425,(R u1 Z389 1)⟩,⟨Z1129,(R Z5112 u124 124),Z1129,Z1129⟩,⟨Z2030,(R Z5782 u127 127),Z2030,Z2030⟩,⟨(R u121 Z2939 121),Z6863,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4626,Z7599,(R u68 Z592 68)⟩,⟨Z1330,(R Z5300 u124 124),Z1330,Z1330⟩,⟨Z2223,Z6124,Z2223,Z2223⟩,⟨Z3376,(R Z6997 u46 46),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3713,Z7146,(R u65 Z33 65)⟩,⟨Z811,(R (R (R Z4858 u78 78) u103 103) u127 127),Z811,Z811⟩,⟨(R u96 Z1653 96),(R (R (R Z5477 u27 27) u91 91) u120 120),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2601,(R Z6526 u52 52),Z2601,Z2601⟩⟩,⟨⟨Z251,(R Z3987 u78 78),(R Z7330 u52 52),Z251⟩,⟨(R u53 Z1027 53),(R Z5001 u127 127),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1864 68),(R (R Z5586 u126 126) u127 127),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2757 53),Z6766,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z453,(R (R Z4338 u27 27) u91 91),Z7447,Z453⟩,⟨Z1179,(R Z5163 u126 126),Z1179,Z1179⟩,⟨(R u57 Z2097 57),(R Z5824 u120 120),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2955 57),Z6893,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z648 u78 78),(R (R Z4740 u78 78) u103 103),(R Z7656 u46 46),(R Z648 u78 78)⟩,⟨(R u96 Z1432 96),(R Z5339 u127 127),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2258,Z6194,Z2258,Z2258⟩,⟨Z3425,Z7043,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3757,Z7192,(R u68 (R u65 Z116 65) 68)⟩,⟨Z891,(R (R (R Z4902 u78 78) u124 124) u127 127),Z891,Z891⟩,⟨Z1734,(R (R (R Z5500 u27 27) u91 91) u124 124),Z1734,Z1734⟩,⟨Z2645,(R Z6586 u46 46),Z2645,Z2645⟩⟩,⟨⟨Z306,Z4073,Z7364,Z306⟩,⟨Z1070,(R Z5026 u124 124),Z1070,Z1070⟩,⟨Z1937,(R Z5697 u127 127),Z1937,Z1937⟩,⟨(R u53 Z2817 53),Z6788,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z515,Z4391,Z7469,Z515⟩,⟨(R u96 Z1222 96),(R (R Z5212 u27 27) u91 91),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2152,Z5958,Z2152,Z2152⟩,⟨(R (R Z3074 u52 52) u64 64),Z6922,(R (R Z3074 u52 52) u64 64),(R (R Z3074 u52 52) u64 64)⟩⟩,⟨⟨(R Z677 u46 46),(R Z4778 u78 78),Z7742,(R Z677 u46 46)⟩,⟨Z1496,(R Z5395 u126 126),Z1496,Z1496⟩,⟨(R Z2345 u111 111),Z6274,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3498,Z7068,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3829,Z7232,(R u68 Z165 68)⟩,⟨(R Z938 u27 27),Z4940,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1771,(R Z5532 u103 103),Z1771,Z1771⟩,⟨(R Z2716 u124 124),Z6718,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4130 u27 27) u91 91),Z7405,(R u4 Z347 4)⟩,⟨Z1108,(R Z5077 u103 103),Z1108,Z1108⟩,⟨Z1968,(R Z5726 u103 103),Z1968,Z1968⟩,⟨(R u57 Z2920 57),(R Z6827 u52 52),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4533 u103 103),(R Z7518 u46 46),(R u4 Z555 4)⟩,⟨Z1299,(R Z5258 u103 103),Z1299,Z1299⟩,⟨Z2181,Z6038,Z2181,Z2181⟩,⟨(R Z3233 u64 64),Z6959,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u47 Z720 47),(R (R (R (R Z4802 u27 27) u78 78) u91 91) u103 103),(R Z7810 u52 52),(R u47 Z720 47)⟩,⟨(R u96 Z1528 96),(R (R (R Z5428 u27 27) u91 91) u124 124),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u47 Z2420 47),Z6330,(R u47 Z2420 47),(R u47 Z2420 47)⟩,⟨Z3585,Z7088,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3644,(R Z7126 u52 52),(R u65 Z20 65)⟩,⟨(R Z756 u111 111),(R Z4840 u78 78),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R (R (R Z5462 u27 27) u91 91) u103 103) u126 126),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6454,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z213 65),Z3877,Z7299,(R u65 Z213 65)⟩,⟨(R u68 Z999 68),Z4971,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1831 4),(R Z5563 u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2744 117),Z6743,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4314 u27 27) u91 91),Z7429,(R u65 Z415 65)⟩,⟨Z1137,Z5132,Z1137,Z1137⟩,⟨Z2040,Z5791,Z2040,Z2040⟩,⟨(R u121 Z2943 121),(R Z6870 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z603,Z4673,(R (R Z7628 u46 46) u52 52),Z603⟩,⟨Z1336,(R (R Z5315 u27 27) u91 91),Z1336,Z1336⟩,⟨Z2235,Z6132,Z2235,Z2235⟩,⟨Z3385,Z7010,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3729,(R Z7159 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u65 Z843 65),(R Z4868 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1689 65),(R (R Z5482 u27 27) u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2606,Z6541,Z2606,Z2606⟩⟩,⟨⟨Z270,(R (R (R Z3991 u27 27) u78 78) u91 91),(R Z7339 u46 46),Z270⟩,⟨(R u53 Z1038 53),(R (R Z5008 u103 103) u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1877 53),(R (R Z5660 u103 103) u124 124),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2761 53),Z6770,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z464,(R (R Z4350 u27 27) u91 91),Z7453,Z464⟩,⟨Z1186,(R Z5169 u124 124),Z1186,Z1186⟩,⟨(R u121 Z2115 121),(R (R Z5834 u120 120) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2982 121),Z6901,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z653,(R (R Z4749 u78 78) u126 126),(R Z7669 u46 46),Z653⟩,⟨Z1453,(R (R Z5369 u103 103) u120 120),Z1453,Z1453⟩,⟨Z2270,(R Z6218 u46 46),Z2270,Z2270⟩,⟨Z3456,(R Z7049 u46 46),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3780,Z7196,(R u4 Z152 4)⟩,⟨Z897,(R Z4910 u103 103),Z897,Z897⟩,⟨Z1743,(R (R (R (R Z5504 u27 27) u91 91) u120 120) u126 126),Z1743,Z1743⟩,⟨Z2649,Z6630,Z2649,Z2649⟩⟩,⟨⟨Z328,Z4086,(R Z7373 u46 46),Z328⟩,⟨Z1082,(R Z5033 u124 124),Z1082,Z1082⟩,⟨(R Z1949 u46 46),(R (R Z5706 u124 124) u127 127),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2821 53),Z6796,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z523,(R Z4470 u103 103),(R Z7475 u46 46),Z523⟩,⟨(R u57 Z1253 57),(R (R Z5217 u27 27) u91 91),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2163,Z5986,Z2163,Z2163⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6934,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z708,(R (R Z4788 u78 78) u103 103),(R Z7755 u46 46),Z708⟩,⟨Z1500,(R Z5411 u127 127),Z1500,Z1500⟩,⟨(R u112 Z2376 112),Z6294,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3527,Z7072,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3835,Z7250,(R u68 Z169 68)⟩,⟨Z944,(R Z4950 u126 126),Z944,Z944⟩,⟨Z1788,(R Z5537 u103 103),Z1788,Z1788⟩,⟨(R u53 Z2722 53),Z6722,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4150,Z7411,(R u68 Z361 68)⟩,⟨Z1115,(R Z5087 u127 127),Z1115,Z1115⟩,⟨Z1972,(R (R Z5730 u103 103) u126 126),Z1972,Z1972⟩,⟨(R u57 Z2927 57),Z6839,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4550 u103 103) u127 127),(R (R Z7562 u46 46) u52 52),(R u4 Z563 4)⟩,⟨Z1310,(R (R Z5265 u103 103) u124 124),Z1310,Z1310⟩,⟨Z2185,Z6050,Z2185,Z2185⟩,⟨Z3325,Z6964,Z3325,Z3325⟩⟩,⟨⟨(R u47 Z724 47),(R (R (R Z4807 u27 27) u78 78) u91 91),(R (R Z7828 u46 46) u52 52),(R u47 Z724 47)⟩,⟨Z1553,(R (R Z5444 u27 27) u91 91),Z1553,Z1553⟩,⟨(R (R u47 Z2426 47) u48 48),(R Z6342 u52 52),(R (R u47 Z2426 47) u48 48),(R (R u47 Z2426 47) u48 48)⟩,⟨Z3594,Z7096,Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3610,Z7107,(R u1 Z8 1)⟩,⟨Z736,(R (R (R (R Z4812 u27 27) u78 78) u91 91) u127 127),Z736,Z736⟩,⟨(R (R Z1574 u27 27) u32 32),(R (R (R Z5450 u27 27) u91 91) u120 120),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨(R u112 Z2495 112),Z6362,(R u112 Z2495 112),(R u112 Z2495 112)⟩⟩,⟨⟨(R u68 Z174 68),Z3858,Z7259,(R u68 Z174 68)⟩,⟨Z966,(R (R Z4956 u27 27) u91 91),Z966,Z966⟩,⟨Z1794,Z5545,Z1794,Z1794⟩,⟨(R u53 Z2729 53),(R Z6729 u52 52),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4195 u27 27) u91 91),Z7416,(R u68 Z372 68)⟩,⟨Z1122,(R (R Z5096 u27 27) u91 91),Z1122,Z1122⟩,⟨Z1978,(R (R (R Z5749 u103 103) u120 120) u127 127),Z1978,Z1978⟩,⟨(R u121 Z2932 121),(R Z6846 u52 52),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4592,(R Z7576 u52 52),(R u68 Z580 68)⟩,⟨Z1319,Z5277,Z1319,Z1319⟩,⟨Z2191,Z6066,Z2191,Z2191⟩,⟨Z3352,Z6975,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3675,(R Z7133 u46 46),(R u65 Z25 65)⟩,⟨(R (R Z781 u32 32) u48 48),(R (R Z4848 u78 78) u127 127),(R (R Z781 u32 32) u48 48),(R (R Z781 u32 32) u48 48)⟩,⟨(R u96 Z1646 96),(R (R Z5468 u27 27) u91 91),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R Z2581 u52 52),(R Z6480 u46 46),(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨Z228,Z3882,Z7309,Z228⟩,⟨(R u68 Z1010 68),(R Z4991 u103 103),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1853 68),(R Z5577 u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2750 117),Z6751,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4326 u27 27) u91 91) u103 103),Z7438,(R u65 Z427 65)⟩,⟨Z1167,(R Z5139 u103 103),Z1167,Z1167⟩,⟨(R u112 Z2067 112),(R Z5803 u120 120),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z2948 57),Z6885,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z639,(R Z4701 u126 126),Z7643,Z639⟩,⟨Z1394,(R (R (R Z5323 u27 27) u91 91) u120 120),Z1394,Z1394⟩,⟨(R Z2240 u111 111),(R Z6156 u46 46),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3413,(R Z7020 u52 52),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3737,Z7179,(R u68 (R u65 Z64 65) 68)⟩,⟨Z859,(R Z4877 u78 78),Z859,Z859⟩,⟨Z1706,(R (R (R Z5487 u27 27) u91 91) u127 127),Z1706,Z1706⟩,⟨Z2611,Z6550,Z2611,Z2611⟩⟩,⟨⟨(R Z280 u78 78),Z4052,Z7353,(R Z280 u78 78)⟩,⟨(R u117 Z1058 117),(R Z5017 u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1903 117),Z5672,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2789 117),Z6780,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z487 u78 78),(R (R (R Z4365 u27 27) u91 91) u127 127),(R Z7459 u52 52),(R Z487 u78 78)⟩,⟨(R Z1203 u32 32),(R (R Z5192 u126 126) u127 127),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2125 121),(R (R Z5865 u120 120) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3002 57),Z6910,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z660,(R (R Z4757 u78 78) u103 103),Z7691,Z660⟩,⟨Z1471,(R Z5380 u126 126),Z1471,Z1471⟩,⟨(R Z2292 u124 124),Z6246,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3475,Z7057,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3801,Z7215,(R u4 Z157 4)⟩,⟨Z908,(R (R Z4922 u27 27) u91 91),Z908,Z908⟩,⟨Z1755,(R Z5521 u103 103),Z1755,Z1755⟩,⟨Z2662,(R Z6658 u46 46),Z2662,Z2662⟩⟩,⟨⟨Z334,Z4103,(R Z7390 u52 52),Z334⟩,⟨Z1097,(R (R Z5053 u120 120) u127 127),Z1097,Z1097⟩,⟨Z1959,(R Z5717 u103 103),Z1959,Z1959⟩,⟨(R (R Z2880 u52 52) u64 64),Z6813,(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4511 u127 127),Z7491,(R Z543 u91 91)⟩,⟨(R u121 Z1271 121),(R Z5232 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2174,Z6006,Z2174,Z2174⟩,⟨(R Z3180 u64 64),Z6940,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z713,(R Z4794 u78 78),(R Z7785 u52 52),Z713⟩,⟨Z1509,(R (R Z5419 u27 27) u91 91),Z1509,Z1509⟩,⟨(R u47 Z2413 47),Z6310,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3550,Z7077,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3632,Z7112,(R u1 Z12 1)⟩,⟨Z743,(R Z4817 u78 78),Z743,Z743⟩,⟨Z1593,(R (R (R Z5454 u27 27) u91 91) u103 103),Z1593,Z1593⟩,⟨(R u128 (R u112 Z2499 112) 128),Z6409,(R u128 (R u112 Z2499 112) 128),(R u128 (R u112 Z2499 112) 128)⟩⟩,⟨⟨(R u1 Z182 1),Z3862,(R (R Z7288 u46 46) u52 52),(R u1 Z182 1)⟩,⟨Z970,(R (R Z4961 u27 27) u91 91),Z970,Z970⟩,⟨(R Z1814 u103 103),Z5551,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2737 117),Z6735,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4233,(R Z7421 u52 52),(R u68 Z379 68)⟩,⟨Z1126,(R (R (R Z5100 u27 27) u91 91) u126 126),Z1126,Z1126⟩,⟨(R u47 Z1986 47),(R Z5760 u127 127),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u121 Z2936 121),(R Z6854 u52 52),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4618 u127 127),Z7591,(R u68 Z587 68)⟩,⟨Z1326,(R Z5289 u124 124),Z1326,Z1326⟩,⟨(R u47 Z2207 47),Z6106,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3359,Z6994,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3692,(R Z7141 u46 46),(R u65 Z30 65)⟩,⟨(R u96 Z792 96),(R (R (R Z4855 u78 78) u103 103) u120 120),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R (R Z5472 u27 27) u91 91) u127 127),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2598,Z6502,Z2598,Z2598⟩⟩,⟨⟨Z248,Z3943,Z7323,Z248⟩,⟨(R u68 Z1016 68),(R Z4998 u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1860 68),(R (R Z5582 u120 120) u126 126),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2754 53),(R Z6760 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z436,(R (R Z4331 u27 27) u91 91),Z7444,Z436⟩,⟨Z1176,(R (R Z5147 u103 103) u127 127),Z1176,Z1176⟩,⟨(R u57 Z2086 57),(R (R Z5814 u124 124) u126 126),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2952 57),Z6890,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z645,(R (R Z4719 u120 120) u127 127),Z7647,Z645⟩,⟨(R Z1418 u27 27),Z5332,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2250,Z6174,Z2250,Z2250⟩,⟨Z3420,Z7038,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3753,Z7189,(R u4 (R u1 Z91 1) 4)⟩,⟨Z887,(R (R Z4896 u78 78) u126 126),Z887,Z887⟩,⟨Z1724,(R (R (R Z5497 u27 27) u91 91) u126 126),Z1724,Z1724⟩,⟨(R Z2637 u52 52),(R Z6561 u52 52),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z302,(R (R Z4063 u27 27) u91 91),(R Z7360 u52 52),Z302⟩,⟨(R u117 Z1065 117),Z5021,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1917 117),(R Z5686 u127 127),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2808 53),Z6784,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4380 u103 103),(R Z7464 u46 46),(R Z492 u78 78)⟩,⟨(R u96 Z1213 96),(R (R Z5208 u27 27) u91 91),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2138,(R (R (R Z5871 u120 120) u126 126) u127 127),Z2138,Z2138⟩,⟨(R u121 Z3039 121),Z6917,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z669,(R (R Z4766 u78 78) u126 126),(R Z7719 u46 46),Z669⟩,⟨Z1481,(R Z5389 u127 127),Z1481,Z1481⟩,⟨Z2330,Z6260,Z2330,Z2330⟩,⟨Z3493,Z7063,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3826,Z7221,(R u68 Z162 68)⟩,⟨Z915,(R Z4935 u126 126),Z915,Z915⟩,⟨Z1763,(R Z5528 u120 120),Z1763,Z1763⟩,⟨Z2696,(R (R Z6694 u46 46) u52 52),Z2696,Z2696⟩⟩,⟨⟨(R u4 Z341 4),(R Z4119 u127 127),Z7400,(R u4 Z341 4)⟩,⟨Z1102,(R (R Z5058 u27 27) u91 91),Z1102,Z1102⟩,⟨Z1965,(R (R Z5722 u103 103) u124 124),Z1965,Z1965⟩,⟨(R u57 Z2916 57),Z6820,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4520 u103 103),(R Z7508 u46 46),(R u4 Z548 4)⟩,⟨Z1288,Z5248,Z1288,Z1288⟩,⟨Z2178,(R Z6022 u52 52),Z2178,Z2178⟩,⟨(R (R Z3184 u46 46) u64 64),Z6946,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨Z717,(R (R Z4798 u78 78) u127 127),(R Z7799 u46 46),Z717⟩,⟨Z1519,(R (R Z5423 u27 27) u91 91),Z1519,Z1519⟩,⟨(R u47 Z2417 47),Z6318,(R u47 Z2417 47),(R u47 Z2417 47)⟩,⟨Z3581,Z7084,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3639,Z7122,(R u1 Z16 1)⟩,⟨(R Z753 u111 111),(R (R Z4824 u78 78) u126 126),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u96 Z1637 96),(R (R (R Z5459 u27 27) u91 91) u103 103),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6442 u52 52),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z207 65),Z3874,Z7296,(R u65 Z207 65)⟩,⟨(R u4 Z982 4),(R (R (R Z4965 u27 27) u91 91) u127 127),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1822 4),(R Z5556 u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2741 117),Z6739,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4278,Z7426,(R u1 Z392 1)⟩,⟨Z1132,(R Z5113 u126 126),Z1132,Z1132⟩,⟨Z2031,(R (R Z5785 u120 120) u127 127),Z2031,Z2031⟩,⟨(R u121 Z2940 121),Z6864,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z595,Z4629,(R Z7601 u46 46),Z595⟩,⟨Z1331,(R (R Z5311 u124 124) u127 127),Z1331,Z1331⟩,⟨Z2224,Z6126,Z2224,Z2224⟩,⟨Z3378,(R Z6999 u52 52),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3725,Z7147,(R u65 Z34 65)⟩,⟨(R u1 Z814 1),(R (R Z4864 u78 78) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1659,(R (R (R Z5478 u27 27) u91 91) u124 124),Z1659,Z1659⟩,⟨Z2602,Z6533,Z2602,Z2602⟩⟩,⟨⟨Z254,(R Z3988 u78 78),Z7333,Z254⟩,⟨(R u53 Z1030 53),(R Z5002 u103 103),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1865,(R Z5654 u103 103),Z1865,Z1865⟩,⟨(R u53 Z2758 53),Z6767,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z459,(R (R Z4345 u27 27) u91 91),Z7448,Z459⟩,⟨Z1180,(R Z5164 u127 127),Z1180,Z1180⟩,⟨(R u57 Z2100 57),(R Z5825 u124 124),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2956 57),Z6894,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z649 u78 78),(R Z4741 u78 78),Z7661,(R Z649 u78 78)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5362 u127 127),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R Z2264 u48 48),Z6206,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3427,Z7044,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3763,Z7193,(R u68 (R u65 Z117 65) 68)⟩,⟨Z892,(R (R (R Z4903 u78 78) u126 126) u127 127),Z892,Z892⟩,⟨Z1735,(R (R (R Z5501 u27 27) u91 91) u126 126),Z1735,Z1735⟩,⟨Z2646,(R Z6594 u52 52),Z2646,Z2646⟩⟩,⟨⟨Z310,(R Z4077 u103 103),Z7365,Z310⟩,⟨Z1076,(R Z5027 u126 126),Z1076,Z1076⟩,⟨(R Z1945 u46 46),(R (R Z5702 u120 120) u124 124),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2818 53),(R Z6789 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z517 u27 27),Z4398,(R Z7470 u46 46),(R Z517 u27 27)⟩,⟨(R Z1231 u120 120),(R (R Z5213 u27 27) u91 91),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R Z2157 u46 46),Z5966,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z3075 u64 64),Z6923,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z705,(R (R (R Z4784 u27 27) u78 78) u91 91),Z7743,Z705⟩,⟨Z1497,(R Z5396 u127 127),Z1497,Z1497⟩,⟨Z2346,(R Z6278 u46 46),Z2346,Z2346⟩,⟨Z3501,Z7069,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3830,Z7233,(R u68 Z166 68)⟩,⟨Z940,(R Z4941 u103 103),Z940,Z940⟩,⟨Z1773,(R Z5533 u103 103),Z1773,Z1773⟩,⟨(R (R Z2717 u120 120) u124 124),Z6719,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4131 u27 27) u91 91),Z7406,(R u4 Z351 4)⟩,⟨Z1110,Z5079,Z1110,Z1110⟩,⟨Z1969,(R Z5727 u103 103),Z1969,Z1969⟩,⟨(R u57 Z2921 57),Z6829,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4539 u103 103) u120 120),(R Z7520 u52 52),(R u4 Z557 4)⟩,⟨Z1300,(R Z5259 u103 103),Z1300,Z1300⟩,⟨Z2182,Z6040,Z2182,Z2182⟩,⟨Z3317,Z6960,Z3317,Z3317⟩⟩,⟨⟨(R u47 Z721 47),(R (R (R Z4803 u27 27) u78 78) u91 91),(R (R Z7813 u46 46) u52 52),(R u47 Z721 47)⟩,⟨Z1531,(R (R (R Z5429 u27 27) u91 91) u126 126),Z1531,Z1531⟩,⟨(R u47 Z2421 47),(R Z6333 u46 46),(R u47 Z2421 47),(R u47 Z2421 47)⟩,⟨Z3586,(R Z7091 u46 46),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3645,Z7128,(R u65 Z21 65)⟩,⟨(R Z757 u111 111),(R Z4841 u78 78),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R (R (R Z5463 u27 27) u91 91) u103 103) u127 127),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6455,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z214 65),Z3878,Z7301,(R u65 Z214 65)⟩,⟨(R u68 Z1002 68),(R Z4975 u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1833 4),(R Z5564 u126 126),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2745 117),(R Z6744 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4321 u27 27) u91 91),(R Z7430 u46 46),(R u65 Z418 65)⟩,⟨Z1146,(R Z5134 u120 120),Z1146,Z1146⟩,⟨Z2042,(R Z5792 u120 120),Z2042,Z2042⟩,⟨(R u121 Z2944 121),(R Z6872 u52 52),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z609,(R Z4690 u127 127),Z7633,Z609⟩,⟨Z1337,(R (R (R Z5316 u27 27) u91 91) u103 103),Z1337,Z1337⟩,⟨(R Z2236 u111 111),Z6142,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3386,(R Z7014 u52 52),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3730,(R Z7165 u52 52),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u65 Z845 65),(R Z4870 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1692 65),(R (R Z5483 u27 27) u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2607,Z6542,Z2607,Z2607⟩⟩,⟨⟨(R Z275 u78 78),(R (R (R Z3992 u27 27) u78 78) u91 91),Z7343,(R Z275 u78 78)⟩,⟨(R u53 Z1041 53),(R (R Z5009 u103 103) u124 124),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1879 53),(R (R Z5661 u103 103) u126 126),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2762 53),Z6773,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z466,(R (R (R Z4354 u27 27) u91 91) u120 120),Z7454,Z466⟩,⟨Z1189,(R Z5170 u126 126),Z1189,Z1189⟩,⟨(R u121 Z2117 121),(R (R Z5835 u124 124) u126 126),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z2998 u124 124) u126 126),Z6902,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z654,(R (R Z4750 u78 78) u127 127),Z7673,Z654⟩,⟨Z1458,(R (R Z5370 u103 103) u124 124),Z1458,Z1458⟩,⟨(R u112 Z2273 112),(R Z6226 u52 52),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3469,(R Z7051 u52 52),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3784,Z7197,(R u4 Z153 4)⟩,⟨Z899,Z4912,Z899,Z899⟩,⟨Z1744,(R (R (R (R Z5505 u27 27) u91 91) u120 120) u127 127),Z1744,Z1744⟩,⟨Z2658,Z6634,Z2658,Z2658⟩⟩,⟨⟨(R Z329 u103 103),Z4087,(R Z7375 u52 52),(R Z329 u103 103)⟩,⟨Z1087,(R Z5034 u126 126),Z1087,Z1087⟩,⟨Z1951,(R (R Z5707 u126 126) u127 127),Z1951,Z1951⟩,⟨(R u53 Z2822 53),Z6798,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z526,Z4475,(R Z7477 u52 52),Z526⟩,⟨(R u57 Z1254 57),(R (R (R Z5218 u27 27) u91 91) u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2164,Z5989,Z2164,Z2164⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6935,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u47 Z709 47),(R Z4789 u78 78),(R Z7759 u46 46),(R u47 Z709 47)⟩,⟨Z1505,(R (R Z5413 u120 120) u126 126),Z1505,Z1505⟩,⟨Z2379,Z6298,Z2379,Z2379⟩,⟨Z3531,Z7073,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3837,Z7251,(R u68 Z170 68)⟩,⟨Z947,(R Z4951 u127 127),Z947,Z947⟩,⟨Z1789,(R (R Z5538 u103 103) u120 120),Z1789,Z1789⟩,⟨(R u53 Z2724 53),Z6724,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4154,Z7412,(R u68 Z365 68)⟩,⟨Z1116,(R (R Z5088 u27 27) u91 91),Z1116,Z1116⟩,⟨Z1973,(R (R Z5731 u103 103) u127 127),Z1973,Z1973⟩,⟨(R u57 Z2928 57),Z6840,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4551 u103 103) u127 127),Z7568,(R u4 Z564 4)⟩,⟨Z1312,(R (R Z5266 u103 103) u126 126),Z1312,Z1312⟩,⟨Z2186,Z6054,Z2186,Z2186⟩,⟨Z3331,Z6966,Z3331,Z3331⟩⟩,⟨⟨(R u47 Z725 47),(R (R (R Z4808 u27 27) u78 78) u91 91),(R Z7835 u52 52),(R u47 Z725 47)⟩,⟨Z1567,(R (R Z5445 u27 27) u91 91),Z1567,Z1567⟩,⟨(R u112 Z2491 112),(R Z6344 u52 52),(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3595,Z7097,Z3595,Z3595⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35468 ok35468)
