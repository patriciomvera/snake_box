import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s29389 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3383707) (lf 120957285662756) (lf 90117)) (node (lf 8486322024707295297670) (lf 123153624596524) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 101553310987325458780586000) (lf 131949717749844) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13577312605488510795824) (lf 6789095451536813932558) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1646737) (lf 117653515960325) (lf 118760007204926) (lf 1646737)) (node (lf 62125695672337) (lf 8322138164) (lf 62125695672337) (lf 62125695672337)) (node (lf 66526426882133) (lf 1022435872199081998) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577781975) (lf 6789122476433113088020) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013723795) (lf 17046683655) (lf 12013723795) (lf 12013723795)) (node (lf 136901614297257) (lf 14630469710) (lf 136901614297257) (lf 136901614297257)) (node (lf 139653010940118) (lf 1022421580158320678) (lf 139653010940118) (lf 139653010940118)) (node (lf 3211543) (lf 999895884366217238) (lf 3211543) (lf 3211543))) (node (node (lf 1810581) (lf 1026943869403299936) (lf 1810581) (lf 1810581)) (node (lf 5973286981) (lf 1144026463994544204) (lf 5973286981) (lf 5973286981)) (node (lf 108807751456828358694338600) (lf 78074720927756) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3178841) (lf 999889287967440928) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1335431) (lf 117653515894789) (lf 14899527718) (lf 1335431)) (node (lf 12416524453) (lf 11677630510) (lf 12416524453) (lf 12416524453)) (node (lf 8855446076609772716176) (lf 1035947769384976474) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 679987) (lf 87970459942926) (lf 679987) (lf 679987))) (node (node (lf 13624270987) (lf 918834388602028086) (lf 14899789894) (lf 13624270987)) (node (lf 12282388627) (lf 1144046255204073524) (lf 12282388627) (lf 12282388627)) (node (lf 1117015867454570696) (lf 1022401787874983958) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1024123) (lf 8117423157731438084116) (lf 1024123) (lf 1024123))) (node (node (lf 819738705199775878) (lf 112159246745676) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1564849) (lf 17046683732) (lf 1564849) (lf 1564849)) (node (lf 123710025113761) (lf 124806381764656) (lf 123710025113761) (lf 123710025113761)) (node (lf 3457327) (lf 999906879482658838) (lf 3457327) (lf 3457327))) (node (node (lf 1318945) (lf 1144039658738401380) (lf 1318945) (lf 1318945)) (node (lf 6107521035) (lf 8855473095452583051340) (lf 6107521035) (lf 6107521035)) (node (lf 1941707) (lf 7674566187574735667212) (lf 1941707) (lf 1941707)) (node (lf 3440993) (lf 828750299346173984) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1613957) (lf 918829990421299246) (lf 118759067680816) (lf 1613957)) (node (lf 11068532859376786243596) (lf 1008901980485746734) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 102762974726248130400632900) (lf 1117018060235931748) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9224480056518695862450) (lf 101164599672846) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 79174434898054) (lf 13691314252) (lf 79174434898054) (lf 79174434898054)) (node (lf 30239992635415) (lf 1080963973643878454) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610245066907) (lf 1022425977399590938) (lf 122610245066907) (lf 122610245066907)) (node (lf 14093884496544902529086) (lf 6051225692985136201750) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10268893333) (lf 117656804573268) (lf 10268893333) (lf 10268893333)) (node (lf 1613893) (lf 126458870415456) (lf 1613893) (lf 1613893)) (node (lf 1859747) (lf 15235268670) (lf 1859747) (lf 1859747)) (node (lf 3309881) (lf 10067181590) (lf 3309881) (lf 3309881))) (node (node (lf 8338730055520019054755) (lf 95665833492524) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 59928551661581) (lf 1035951066443415630) (lf 59928551661581) (lf 59928551661581)) (node (lf 8389501029) (lf 7674701295563557027852) (lf 8389501029) (lf 8389501029)) (node (lf 3309929) (lf 8117459193125526880288) (lf 3309929) (lf 3309929)))) (node (node (node (lf 598021) (lf 1080959577141149742) (lf 8117540271112959230008) (lf 598021)) (node (lf 105015240155279) (lf 1116988373421981742) (lf 105015240155279) (lf 105015240155279)) (node (lf 135804250415255) (lf 1022425976460066828) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121147495) (lf 8117540248023215046670) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879456911) (lf 15301640197) (lf 11879456911) (lf 11879456911)) (node (lf 9076653869361651925158) (lf 1035927978175676470) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725987057741) (lf 15235022880) (lf 68725987057741) (lf 68725987057741)) (node (lf 3260681) (lf 7305631311597431685142) (lf 3260681) (lf 3260681))) (node (node (lf 10805797013) (lf 1026938369496236039) (lf 10805797013) (lf 10805797013)) (node (lf 56630687948871) (lf 139654620758136) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407143297191) (lf 1022438076188426328) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408207) (lf 96767358402586) (lf 3408207) (lf 3408207))) (node (node (lf 56628540203047) (lf 1015852) (lf 56628540203047) (lf 56628540203047)) (node (lf 8707800064226900869260) (lf 1080983764853276756) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449927759) (lf 7674512145478718750734) (lf 7449927759) (lf 7449927759)) (node (lf 3252619) (lf 7231871364596804927524) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 286727) (lf 3506559) (lf 792724800862027814) (lf 286727)) (node (lf 3825541159) (lf 136347764326444) (lf 3825541159) (lf 3825541159)) (node (lf 123709085556937) (lf 8486529212276024311894) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507124990128) (lf 8117261024846317568014) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 7379454317793767374980) (lf 125351036878855) (lf 891820485338775620) (lf 7379454317793767374980)) (node (lf 11879702697) (lf 125351037141044) (lf 11879702697) (lf 11879702697)) (node (lf 66526963769417) (lf 16845488142) (lf 66526963769417) (lf 66526963769417)) (node (lf 66527500640313) (lf 87970862596116) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 7748434236364146507923) (lf 112159112200268) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1116994424628641944) (lf 16107044942) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 53332555800609) (lf 1022431475763118118) (lf 53332555800609) (lf 53332555800609)) (node (lf 3211553) (lf 8117396137233185439766) (lf 3211553) (lf 3211553))) (node (node (lf 2214813711) (lf 123154363023456) (lf 2214813711) (lf 2214813711)) (node (lf 7047159881) (lf 8265123241897275113548) (lf 7047159881) (lf 7047159881)) (node (lf 893003) (lf 81373255860236) (lf 893003) (lf 893003)) (node (lf 3342681) (lf 747685506053357600) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1597579) (lf 125351036813319) (lf 101166881374256) (lf 1597579)) (node (lf 3154485291) (lf 125356003328046) (lf 3154485291) (lf 3154485291)) (node (lf 6107619411) (lf 8486529217773582450784) (lf 6107619411) (lf 6107619411)) (node (lf 2007267) (lf 7674593210272011567118) (lf 2007267) (lf 2007267))) (node (node (lf 1155085) (lf 963870381587218437) (lf 999920077514702928) (lf 1155085)) (node (lf 29140480991253) (lf 12214501430) (lf 29140480991253) (lf 29140480991253)) (node (lf 9150593986187843141784) (lf 1022413882503069718) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2056411) (lf 107762072190996) (lf 2056411) (lf 2056411))) (node (node (lf 963870385950048390) (lf 119855827861582) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12819243169) (lf 131955757547606) (lf 12819243169) (lf 12819243169)) (node (lf 123709622460577) (lf 16845766704) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244337) (lf 999907978994302998) (lf 3244337) (lf 3244337))) (node (node (lf 1319065) (lf 1117019160485757030) (lf 1319065) (lf 1319065)) (node (lf 14698504387) (lf 1117004866096398412) (lf 14698504387) (lf 14698504387)) (node (lf 1958091) (lf 87970325725196) (lf 1958091) (lf 1958091)) (node (lf 3424613) (lf 8117423164328507850784) (lf 3424613) (lf 3424613)))) (node (node (node (lf 319495) (lf 95663149137925) (lf 7231979461982978293816) (lf 319495)) (node (lf 34637904994343) (lf 8265105211006091182126) (lf 34637904994343) (lf 34637904994343)) (node (lf 1761367) (lf 1117024657305698416) (lf 1761367) (lf 1761367)) (node (lf 8121131093) (lf 999903580410855438) (lf 8121131093) (lf 8121131093))) (node (node (lf 1140973581) (lf 1105998) (lf 1140973581) (lf 1140973581)) (node (lf 93696104730988573316399126) (lf 100063880314934) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9224371956933029609626) (lf 15234973722) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1148555360443678910) (lf 7231817313704694988822) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 12416393365) (lf 125353251864660) (lf 12416393365) (lf 12416393365)) (node (lf 97926681079912863791333380) (lf 139653010145376) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678076773038304280612) (lf 1022431477910601798) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227973) (lf 7231844337501482516506) (lf 3227973) (lf 3227973))) (node (node (lf 55528357437477) (lf 12214255660) (lf 55528357437477) (lf 55528357437477)) (node (lf 100344827939107644646129676) (lf 126452159529038) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8389500973) (lf 999907978323214348) (lf 8389500973) (lf 8389500973)) (node (lf 3506539) (lf 8117504229121800667168) (lf 3506539) (lf 3506539)))) (node (node (node (lf 79791760605869320014184452) (lf 95665833492485) (lf 120958627840056) (lf 79791760605869320014184452)) (node (lf 131403384938639) (lf 13690830900) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804653068487) (lf 124803965845516) (lf 135804653068487) (lf 135804653068487)) (node (lf 8523800663) (lf 120955809267726) (lf 8523800663) (lf 8523800663))) (node (node (lf 14027071633) (lf 15436144742) (lf 14027071633) (lf 14027071633)) (node (lf 9076653868811560468630) (lf 13690896460) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305051) (lf 1022418281489170468) (lf 15101305051) (lf 15101305051)) (node (lf 3195149) (lf 999887088273063958) (lf 3195149) (lf 3195149))) (node (node (lf 10403094669) (lf 1080981567239487574) (lf 10403094669) (lf 10403094669)) (node (lf 127008023044291) (lf 1080976068271784012) (lf 127008023044291) (lf 127008023044291)) (node (lf 1071983720075411622) (lf 15235481688) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3211601) (lf 8117423161029972967450) (lf 3211601) (lf 3211601))) (node (node (lf 100616656707747) (lf 1144026463994478636) (lf 100616656707747) (lf 100616656707747)) (node (lf 44535523106831) (lf 1026943867054456916) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449731119) (lf 5903633721598635327502) (lf 7449731119) (lf 7449731119)) (node (lf 3449251) (lf 7674638258362913259556) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 286739) (lf 8925904940) (lf 8117423167627042734118) (lf 286739)) (node (lf 7046766629) (lf 95663149187118) (lf 7046766629) (lf 7046766629)) (node (lf 132505178579089) (lf 1117010363654537302) (lf 132505178579089) (lf 132505178579089)) (node (lf 132506990543024) (lf 6789122473134578204686) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 2885787659) (lf 136347495333895) (lf 999920076709396548) (lf 2885787659)) (node (lf 132503030849681) (lf 1008923970718318644) (lf 132503030849681) (lf 132503030849681)) (node (lf 103972048137830297449857048) (lf 1130507970007253012) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 136905775325369) (lf 7231952420594004721684) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10182981044251920580612) (lf 1026932874152804428) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 8523341879) (lf 14362001492) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401323098144) (lf 15235072038) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3227941) (lf 7674701301061115166742) (lf 3227941) (lf 3227941))) (node (node (lf 4228128783) (lf 1117018060839911524) (lf 4228128783) (lf 4228128783)) (node (lf 14027399365) (lf 8412724216084984234060) (lf 14027399365) (lf 14027399365)) (node (lf 909387) (lf 999881590043754508) (lf 909387) (lf 909387)) (node (lf 3473755) (lf 7231916398394055458848) (lf 3473755) (lf 3473755)))) (node (node (node (lf 7158066364012550996100) (lf 8926494764) (lf 7305793455477668479024) (lf 7158066364012550996100)) (node (lf 11745452171) (lf 11677958190) (lf 11745452171) (lf 11745452171)) (node (lf 14698569923) (lf 8855473106447699329120) (lf 14698569923) (lf 14698569923)) (node (lf 2023651) (lf 7010555459613533536270) (lf 2023651) (lf 2023651))) (node (node (lf 9887797121270329483268) (lf 1026920779524898870) (lf 999920078051573848) (lf 9887797121270329483268)) (node (lf 93091568007182266614972436) (lf 126456051843126) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12765696388745191374874) (lf 990874388038123542) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1711436586065690716) (lf 114359142055956) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 3825410071) (lf 131950455947342) (lf 3825410071) (lf 3825410071)) (node (lf 12416589985) (lf 123159932829786) (lf 12416589985) (lf 12416589985)) (node (lf 1013431976714698912) (lf 936849884207251512) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3424565) (lf 999913476552523798) (lf 3424565) (lf 3424565))) (node (node (lf 15100813465) (lf 131950456045680) (lf 15100813465) (lf 15100813465)) (node (lf 44535388921869) (lf 119852807913550) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056395) (lf 999890386136907788) (lf 2056395) (lf 2056395)) (node (lf 3359079) (lf 7305793446681575456800) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1368199) (lf 963865986695086126) (lf 104465953177656) (lf 1368199)) (node (lf 91277957943850287122169894) (lf 8265123225404600696878) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12618104419557713788950) (lf 1022398488668962828) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8389566517) (lf 999906878945787918) (lf 8389566517) (lf 8389566517))) (node (node (lf 2214731789) (lf 14362386518) (lf 2214731789) (lf 2214731789)) (node (lf 101717107859607) (lf 9150548930943806783542) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555817045) (lf 1022418281220735008) (lf 53332555817045) (lf 53332555817045)) (node (lf 3162371) (lf 999883789738131478) (lf 3162371) (lf 3162371))) (node (node (lf 14564139161) (lf 131950455947348) (lf 14564139161) (lf 14564139161)) (node (lf 125907840311491) (lf 131956831289446) (lf 125907840311491) (lf 125907840311491)) (node (lf 1099008066820260004) (lf 124807858159686) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3211591) (lf 999887088541499418) (lf 3211591) (lf 3211591))) (node (node (lf 125905424130211) (lf 688172) (lf 125905424130211) (lf 125905424130211)) (node (lf 130306155323589) (lf 139646433460302) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906676941) (lf 118756651761676) (lf 15906676941) (lf 15906676941)) (node (lf 3408241) (lf 118757993938976) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1384583) (lf 425989) (lf 8117450202418946539582) (lf 1384583)) (node (lf 8781442908838841073806) (lf 14630469684) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 9076798002144061571270) (lf 1022399588314824718) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986667575) (lf 5682272796012252938260) (lf 7986667575) (lf 7986667575))) (node (node (lf 1543675923) (lf 16644087928) (lf 1543675923) (lf 1543675923)) (node (lf 66524279119897) (lf 125358016593996) (lf 66524279119897) (lf 66524279119897)) (node (lf 123710025195735) (lf 936838889090973732) (lf 123710025195735) (lf 123710025195735)) (node (lf 3162383) (lf 7305658333195195957270) (lf 3162383) (lf 3162383))) (node (node (lf 14832328845) (lf 117656066375685) (lf 14832328845) (lf 14832328845)) (node (lf 1035945575462789254) (lf 963882476215369804) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 66527500755045) (lf 1859806) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375445) (lf 999913476820959258) (lf 3375445) (lf 3375445))) (node (node (lf 100617059360931) (lf 8322187308) (lf 100617059360931) (lf 100617059360931)) (node (lf 12322920481182758518798) (lf 1035953265466703956) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 17114718439) (lf 7010438366023221690382) (lf 17114718439) (lf 17114718439)) (node (lf 3375485) (lf 101166076067876) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1335429) (lf 112159112134700) (lf 108862791794726) (lf 1335429)) (node (lf 11342766245) (lf 1144009971319865390) (lf 11342766245) (lf 11342766245)) (node (lf 1008921229187940496) (lf 8855446081551400173658) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 958515) (lf 7969714093854136991758) (lf 958515) (lf 958515))) (node (node (lf 11476770955) (lf 139646432870407) (lf 114362497499206) (lf 11476770955)) (node (lf 1466419) (lf 1080987063388209204) (lf 1466419) (lf 1466419)) (node (lf 136903762043081) (lf 1022435872601735188) (lf 136903762043081) (lf 136903762043081)) (node (lf 1121531563521802424) (lf 828743702276407316) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5838921751) (lf 1080976068271767559) (lf 5838921751) (lf 5838921751)) (node (lf 17114325167) (lf 15435874388) (lf 17114325167) (lf 17114325167)) (node (lf 123710025212113) (lf 936845487771353136) (lf 123710025212113) (lf 123710025212113)) (node (lf 3457325) (lf 855766399552307222) (lf 3457325) (lf 3457325))) (node (node (lf 4228046863) (lf 125353252061284) (lf 4228046863) (lf 4228046863)) (node (lf 5302231115) (lf 9371954907919625748556) (lf 5302231115) (lf 5302231115)) (node (lf 109412288176133264657432618) (lf 84671790792716) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3277149) (lf 96767761055776) (lf 3277149) (lf 3277149)))) (node (node (node (lf 565253) (lf 95666437521454) (lf 891809490222497840) (lf 565253)) (node (lf 11068262641749675245580) (lf 1116988373153202222) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 51133264076869) (lf 1144037459111149664) (lf 51133264076869) (lf 51133264076869)) (node (lf 2056403) (lf 792711606722494478) (lf 2056403) (lf 2056403))) (node (node (lf 1171471) (lf 100064484622390) (lf 14899970140) (lf 1171471)) (node (lf 34638441930791) (lf 139650191573046) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610379350227) (lf 124804636934166) (lf 122610379350227) (lf 122610379350227)) (node (lf 1720444884832141422) (lf 120956211920916) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 5972893717) (lf 8926494798) (lf 5972893717) (lf 5972893717)) (node (lf 14161584323) (lf 136354072559706) (lf 14161584323) (lf 14161584323)) (node (lf 843875) (lf 15235219512) (lf 843875) (lf 843875)) (node (lf 3522871) (lf 999920073622388758) (lf 3522871) (lf 3522871))) (node (node (lf 11476967587) (lf 139646433460229) (lf 11476967587) (lf 11476967587)) (node (lf 51132727140421) (lf 1117010363385823310) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584194661) (lf 96766418878476) (lf 7584194661) (lf 7584194661)) (node (lf 3506535) (lf 999906880153747488) (lf 3506535) (lf 3506535)))) (node (node (node (lf 335879) (lf 1026916381478387758) (lf 999907981276004408) (lf 335879)) (node (lf 97318524510375) (lf 1008901982364893230) (lf 97318524510375) (lf 97318524510375)) (node (lf 119311441748119) (lf 1022408384273760268) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712114405) (lf 108861181181966) (lf 16712114405) (lf 16712114405))) (node (node (lf 5436088337) (lf 15033171973) (lf 5436088337) (lf 5436088337)) (node (lf 105015642742935) (lf 8486511180285328752694) (lf 105015642742935) (lf 105015642742935)) (node (lf 68725718605909) (lf 1022435873407041568) (lf 68725718605909) (lf 68725718605909)) (node (lf 3383707) (lf 6493974572352735019030) (lf 3383707) (lf 3383707))) (node (node (lf 6107127819) (lf 8322187269) (lf 6107127819) (lf 6107127819)) (node (lf 1026930679425286276) (lf 136355548954736) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 57731273252903) (lf 124809469624400) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375437) (lf 91269800181786) (lf 3375437) (lf 3375437))) (node (node (lf 125355399856260) (lf 15301640236) (lf 125355399856260) (lf 125355399856260)) (node (lf 121509793800333) (lf 117656066375764) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523751535) (lf 9396092940) (lf 8523751535) (lf 8523751535)) (node (lf 3391859) (lf 122056528953376) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1384581) (lf 8926117940) (lf 999913479236878398) (lf 1384581)) (node (lf 1450033) (lf 1015860) (lf 1450033) (lf 1450033)) (node (lf 9076798002144061472918) (lf 1022413881966198798) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130743) (lf 999881590580625428) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403094675) (lf 1015815) (lf 10403094675) (lf 10403094675)) (node (lf 11511308765289616048152) (lf 13691224140) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1144037465621479638) (lf 124805576458276) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3277077) (lf 6789194535126662774806) (lf 3277077) (lf 3277077))) (node (node (lf 1319053) (lf 1008926172358901850) (lf 1319053) (lf 1319053)) (node (lf 5436416071) (lf 1035940071327039564) (lf 5436416071) (lf 5436416071)) (node (lf 66528037642341) (lf 6493893502061884063756) (lf 66528037642341) (lf 66528037642341)) (node (lf 3408215) (lf 120956614574106) (lf 3408215) (lf 3408215))) (node (node (lf 6715398561535624495238) (lf 119855089664044) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 62127843434573) (lf 1117019159478976596) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856913457) (lf 999881590177972238) (lf 62129856913457) (lf 62129856913457)) (node (lf 3473789) (lf 108862657576996) (lf 3473789) (lf 3473789)))))) (node (node (node (node (node (lf 548869) (lf 3408255) (lf 14899511332) (lf 548869)) (node (lf 1384489) (lf 1080989262411497516) (lf 1384489) (lf 1384489)) (node (lf 101553901283135817486237712) (lf 1144046255204073556) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507191877809) (lf 7010456380421731205134) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1384601) (lf 117656670355508) (lf 120959030493246) (lf 1384601)) (node (lf 11215841098488869093392) (lf 139646433083444) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66526963769431) (lf 138003608616974) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577781943) (lf 7969714097152671875092) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161207443) (lf 17046757502) (lf 14161207443) (lf 14161207443)) (node (lf 136901614297241) (lf 15033172046) (lf 136901614297241) (lf 136901614297241)) (node (lf 139652943790294) (lf 1022424878693253158) (lf 139652943790294) (lf 139652943790294)) (node (lf 3326231) (lf 96767089967126) (lf 3326231) (lf 3326231))) (node (node (lf 1810573) (lf 1035951068658057312) (lf 1810573) (lf 1810573)) (node (lf 7047028805) (lf 8265105227498765598796) (lf 7047028805) (lf 7047028805)) (node (lf 108807751488355205353373736) (lf 6051198665889813790732) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3211609) (lf 90170691190816) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1597575) (lf 119855827861548) (lf 11140923430) (lf 1597575)) (node (lf 12416589993) (lf 117659421818926) (lf 12416589993) (lf 12416589993)) (node (lf 1728595) (lf 9371981937213971415130) (lf 1728595) (lf 1728595)) (node (lf 111830139851395718072385586) (lf 7674584203072756809742) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11476885643) (lf 100064618463286) (lf 13288407110) (lf 11476885643)) (node (lf 100067571941522) (lf 139646433460276) (lf 100067571941522) (lf 100067571941522)) (node (lf 1008925627905540248) (lf 1022405086409916438) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1040507) (lf 999903580813508628) (lf 1040507) (lf 1040507))) (node (node (lf 963853893275631750) (lf 1144026464464650316) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1564833) (lf 119861129461846) (lf 1564833) (lf 1564833)) (node (lf 123709890961617) (lf 11811971120) (lf 123709890961617) (lf 123709890961617)) (node (lf 3506479) (lf 107762206408726) (lf 3506479) (lf 3506479))) (node (node (lf 6509830169) (lf 1080990363332509798) (lf 6509830169) (lf 6509830169)) (node (lf 13758980291) (lf 9150621000632472748108) (lf 13758980291) (lf 13758980291)) (node (lf 1941675) (lf 7969714092754625363980) (lf 1941675) (lf 1941675)) (node (lf 3490145) (lf 101165807632416) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1105927) (lf 918829990555516974) (lf 120958090969136) (lf 1105927)) (node (lf 1433647) (lf 1116988373153251374) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400632852) (lf 1144039658134405220) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007157) (lf 7674701296663068655630) (lf 2007157) (lf 2007157))) (node (node (lf 95667176464518) (lf 638981) (lf 95667176464518) (lf 95667176464518)) (node (lf 34638307581975) (lf 1116992771199713334) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245001371) (lf 1022431474957811738) (lf 122610245001371) (lf 122610245001371)) (node (lf 140204310257855) (lf 6493947550754970746902) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10805780631) (lf 119855827861588) (lf 10805780631) (lf 10805780631)) (node (lf 55531042021443) (lf 131956428636256) (lf 55531042021443) (lf 55531042021443)) (node (lf 1876069) (lf 16845881406) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 6493974574551758274586) (lf 3350935) (lf 3350935))) (node (node (lf 1351717) (lf 1144009971319816236) (lf 1351717) (lf 1351717)) (node (lf 59929625468941) (lf 1080987063388209230) (lf 59929625468941) (lf 59929625468941)) (node (lf 7315693645) (lf 999903580276637708) (lf 7315693645) (lf 7315693645)) (node (lf 3359083) (lf 999907979665391648) (lf 3359083) (lf 3359083)))) (node (node (node (lf 204817) (lf 1116988374025961518) (lf 999917876880801848) (lf 204817)) (node (lf 131403519221903) (lf 1144009971320455214) (lf 131403519221903) (lf 131403519221903)) (node (lf 122609976631495) (lf 1022431474018287628) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121147479) (lf 999917874062229518) (lf 8121147479) (lf 8121147479))) (node (node (lf 14026940559) (lf 15301910628) (lf 14026940559) (lf 14026940559)) (node (lf 9076653869361651925142) (lf 1080963974449463350) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718556749) (lf 16845635616) (lf 68725718556749) (lf 68725718556749)) (node (lf 3293449) (lf 7674566193072293806102) (lf 3293449) (lf 3293449))) (node (node (lf 10805797005) (lf 1026938371845161046) (lf 10805797005) (lf 10805797005)) (node (lf 98530627489893313900199942) (lf 17046683772) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805189808295) (lf 124809469689944) (lf 135805189808295) (lf 135805189808295)) (node (lf 3440975) (lf 101165404979226) (lf 3440975) (lf 3440975))) (node (node (lf 88858040197222780681601030) (lf 17046683692) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8707854109071898132620) (lf 1117012562409111636) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449927727) (lf 666610817155891214) (lf 7449927727) (lf 7449927727)) (node (lf 3375481) (lf 91270471270436) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 548871) (lf 100064618266629) (lf 96768163708966) (lf 548871)) (node (lf 7046766631) (lf 139646433460268) (lf 7046766631) (lf 7046766631)) (node (lf 132505178579145) (lf 8855473100950141190230) (lf 132505178579145) (lf 132505178579145)) (node (lf 1085498367919390896) (lf 999883789201260558) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1138699) (lf 126452763508788) (lf 108864805060676) (lf 1138699)) (node (lf 132503030849705) (lf 136347495596084) (lf 132503030849705) (lf 132503030849705)) (node (lf 66526963769369) (lf 1022401787740766228) (lf 66526963769369) (lf 66526963769369)) (node (lf 13872496543863466164312) (lf 6789194534027151147028) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1220629) (lf 112159246417996) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 16643981390) (lf 1564735) (lf 1564735)) (node (lf 53332555735073) (lf 1022435873809694758) (lf 53332555735073) (lf 53332555735073)) (node (lf 3244321) (lf 999900282412793878) (lf 3244321) (lf 3244321))) (node (node (lf 4228128795) (lf 1035953267547095140) (lf 4228128795) (lf 4228128795)) (node (lf 13490512069) (lf 8412697194487219961932) (lf 13490512069) (lf 13490512069)) (node (lf 892971) (lf 5903633720499123699724) (lf 892971) (lf 892971)) (node (lf 3359067) (lf 91270202834976) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1335443) (lf 131950321729580) (lf 8117423173124600873008) (lf 1335443)) (node (lf 3020251171) (lf 126455514972206) (lf 3020251171) (lf 3020251171)) (node (lf 14698602707) (lf 8855464099248444571744) (lf 14698602707) (lf 14698602707)) (node (lf 2007251) (lf 8117315068041846112270) (lf 2007251) (lf 2007251))) (node (node (lf 42334217707533) (lf 963870384875814966) (lf 120960238452816) (lf 42334217707533)) (node (lf 31339638464533) (lf 117659958689846) (lf 31339638464533) (lf 31339638464533)) (node (lf 1117015867454455960) (lf 1022418280549646358) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 14020088513050675347548) (lf 999907978860085268) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1253401) (lf 123154362794062) (lf 1253401) (lf 1253401)) (node (lf 1515697) (lf 136353804124246) (lf 1515697) (lf 1515697)) (node (lf 1013431976714764496) (lf 1022421581366280248) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3260721) (lf 891795196571336726) (lf 3260721) (lf 3260721))) (node (node (lf 1319057) (lf 126452763689062) (lf 1319057) (lf 1319057)) (node (lf 14698504331) (lf 9372062994310682837068) (lf 14698504331) (lf 14698504331)) (node (lf 1958059) (lf 7231862344203410636812) (lf 1958059) (lf 1958059)) (node (lf 3457381) (lf 999903581618815008) (lf 3457381) (lf 3457381)))) (node (node (node (lf 581639) (lf 95666437783598) (lf 8117423177522647384120) (lf 581639)) (node (lf 26941189316623) (lf 8855401021365870575662) (lf 26941189316623) (lf 26941189316623)) (node (lf 48934106587207) (lf 1144046255204171888) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121131061) (lf 855762001505796110) (lf 8121131061) (lf 8121131061))) (node (node (lf 2214731791) (lf 1089620) (lf 2214731791) (lf 2214731791)) (node (lf 101717107957911) (lf 1144014369366638646) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224362949183415074970) (lf 1022407286104293408) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1148555360443547838) (lf 7674539171474529533974) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 14563877013) (lf 125351037140999) (lf 14563877013) (lf 14563877013)) (node (lf 97926681115941660810297348) (lf 131956697071716) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 107598678076771388835266596) (lf 1022435875957178438) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260741) (lf 7674566195271317061658) (lf 3260741) (lf 3260741))) (node (node (lf 55528894308389) (lf 1008906378532012076) (lf 55528894308389) (lf 55528894308389)) (node (lf 121510062301387) (lf 1144040757645852750) (lf 121510062301387) (lf 121510062301387)) (node (lf 7315497005) (lf 108861046964236) (lf 7315497005) (lf 7315497005)) (node (lf 3539307) (lf 999913477223612448) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1106053) (lf 95666438111278) (lf 14899675192) (lf 1106053)) (node (lf 131404458745999) (lf 639028) (lf 131404458745999) (lf 131404458745999)) (node (lf 122609976533143) (lf 15234859020) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523800631) (lf 122055320993806) (lf 8523800631) (lf 8523800631))) (node (node (lf 14027202705) (lf 16107217008) (lf 14027202705) (lf 14027202705)) (node (lf 1515577) (lf 117661435084876) (lf 1515577) (lf 1515577)) (node (lf 14832853197) (lf 1022421580024102948) (lf 14832853197) (lf 14832853197)) (node (lf 3244301) (lf 720658410730946582) (lf 3244301) (lf 3244301))) (node (node (lf 1269909) (lf 1080981567373705302) (lf 1269909) (lf 1269909)) (node (lf 963880284776317062) (lf 1117004865827618892) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1108012517094375590) (lf 124809469722716) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3244369) (lf 999903581216161818) (lf 3244369) (lf 3244369))) (node (node (lf 100617059377319) (lf 8322138156) (lf 100617059377319) (lf 100617059377319)) (node (lf 12322920481182758551622) (lf 1035951066443415636) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16175194343) (lf 6051207674188580175886) (lf 16175194343) (lf 16175194343)) (node (lf 3506553) (lf 96768029491236) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 77978150488493595035746308) (lf 100064484048940) (lf 104464745218086) (lf 77978150488493595035746308)) (node (lf 3825606697) (lf 1008901980485484590) (lf 3825606697) (lf 3825606697)) (node (lf 132506252353737) (lf 1144031961553010774) (lf 132506252353737) (lf 132506252353737)) (node (lf 974965) (lf 7010483402019495477262) (lf 974965) (lf 974965))) (node (node (lf 5033271307) (lf 8321925125) (lf 120959433146436) (lf 5033271307)) (node (lf 16174686377) (lf 1008926169741606964) (lf 16174686377) (lf 16174686377)) (node (lf 123709622509769) (lf 1022425976996937748) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905641107641) (lf 7674674278363839266836) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10182981059645284720644) (lf 1026932871938015239) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 8523341871) (lf 14630469716) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401323032608) (lf 1022418282294476848) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3309863) (lf 7969849206241004863510) (lf 3309863) (lf 3309863))) (node (node (lf 1812127759) (lf 1117018059967332359) (lf 1812127759) (lf 1812127759)) (node (lf 14564270277) (lf 8486511192379956658252) (lf 14564270277) (lf 14564270277)) (node (lf 909355) (lf 82472767504396) (lf 909355) (lf 909355)) (node (lf 3490139) (lf 7674638256163890004000) (lf 3490139) (lf 3490139)))) (node (node (node (lf 106501) (lf 139646432804869) (lf 882802290967740464) (lf 106501)) (node (lf 95668988559498) (lf 139649654702126) (lf 95668988559498) (lf 95668988559498)) (node (lf 14698569875) (lf 1035951067919859808) (lf 14698569875) (lf 14698569875)) (node (lf 2023635) (lf 7674638246268285353998) (lf 2023635) (lf 2023635))) (node (node (lf 13758472331) (lf 1035927978913873974) (lf 120960775323736) (lf 13758472331)) (node (lf 11363716796102272647188) (lf 131953610063926) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12765696388745191309338) (lf 1022438071759241238) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 14020088513050675347548) (lf 999917874464882708) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 5972893719) (lf 136348368306254) (lf 5972893719) (lf 5972893719)) (node (lf 104465954111648) (lf 125358956118106) (lf 104465954111648) (lf 104465954111648)) (node (lf 1013431976446263456) (lf 1022431476971077688) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3408183) (lf 114359276273686) (lf 3408183) (lf 3408183))) (node (node (lf 15100813457) (lf 1144046255204073479) (lf 15100813457) (lf 15100813457)) (node (lf 51132458688581) (lf 136347495596110) (lf 51132458688581) (lf 51132458688581)) (node (lf 1663147) (lf 91268860657676) (lf 1663147) (lf 1663147)) (node (lf 3408231) (lf 7674728328156437577760) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1630343) (lf 963865986829303854) (lf 7969876246530466807864) (lf 1630343)) (node (lf 91277957880799342247591950) (lf 9150566940944269787182) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 12618104419557713690646) (lf 1022399588180606988) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 7852564565) (lf 107761669537806) (lf 7852564565) (lf 7852564565))) (node (node (lf 3288473613) (lf 14362402902) (lf 3288473613) (lf 3288473613)) (node (lf 135802102669463) (lf 963870384137617462) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332555817037) (lf 1022424878290599968) (lf 53332555817037) (lf 53332555817037)) (node (lf 3416479) (lf 693636812966674454) (lf 3416479) (lf 3416479))) (node (node (lf 7969822190145161576596) (lf 136348368306260) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 125907840344261) (lf 136354877866086) (lf 125907840344261) (lf 125907840344261)) (node (lf 1062975421309026468) (lf 15235334214) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3260743) (lf 720660609754202138) (lf 3260743) (lf 3260743))) (node (node (lf 92370051022980) (lf 14362001452) (lf 92370051022980) (lf 92370051022980)) (node (lf 114912724033677) (lf 981902372551442516) (lf 114912724033677) (lf 114912724033677)) (node (lf 131957302001868) (lf 120955675049996) (lf 131957302001868) (lf 131957302001868)) (node (lf 3457393) (lf 999920074293477408) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1646727) (lf 1089588) (lf 107764890763326) (lf 1646727)) (node (lf 8781505959783715651726) (lf 15033172020) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8191327264458147414166) (lf 1022401787338113038) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17114800375) (lf 5903633724897170210836) (lf 17114800375) (lf 17114800375))) (node (node (lf 1812111379) (lf 16644104312) (lf 1812111379) (lf 1812111379)) (node (lf 11511025036863824265240) (lf 126457528238156) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 140202833862875) (lf 1022431475628900388) (lf 140202833862875) (lf 140202833862875)) (node (lf 3178773) (lf 8117315072439892623382) (lf 3178773) (lf 3178773))) (node (node (lf 1810587) (lf 117656670666838) (lf 1810587) (lf 1810587)) (node (lf 1035945575395639430) (lf 981896874993287244) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66528037642343) (lf 2056414) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424597) (lf 114359544709146) (lf 3424597) (lf 3424597))) (node (node (lf 127005338427555) (lf 139646433132588) (lf 127005338427555) (lf 127005338427555)) (node (lf 12322920480632667160590) (lf 1080989262411497556) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16040911023) (lf 7231799294908138962958) (lf 16040911023) (lf 16040911023)) (node (lf 3391869) (lf 999903581887250468) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1597573) (lf 112159246352428) (lf 114360350015526) (lf 1597573)) (node (lf 11879653543) (lf 100067235512366) (lf 11879653543) (lf 11879653543)) (node (lf 1080978823225868432) (lf 1008926171620704346) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 974947) (lf 8117288046444081840142) (lf 974947) (lf 974947))) (node (node (lf 13624254603) (lf 12214902838) (lf 118760544075846) (lf 13624254603)) (node (lf 3691421747) (lf 1080989262411497524) (lf 3691421747) (lf 3691421747)) (node (lf 136903762043033) (lf 124809469132820) (lf 136903762043033) (lf 136903762043033)) (node (lf 1121531563521802424) (lf 101165002326036) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 84023517546404981246148614) (lf 1080976069815566412) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 140200551833775) (lf 16107044948) (lf 140200551833775) (lf 140200551833775)) (node (lf 123710025212065) (lf 1022435874480783408) (lf 123710025212065) (lf 123710025212065)) (node (lf 3522861) (lf 104463671476246) (lf 3522861) (lf 3522861))) (node (node (lf 1288063580436119574) (lf 125353386279012) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 6107537483) (lf 8486529206778466173004) (lf 6107537483) (lf 6107537483)) (node (lf 1958125) (lf 6051252709085342334988) (lf 1958125) (lf 1958125)) (node (lf 3318163) (lf 7969822190140798730272) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1155205) (lf 819750798753185838) (lf 108863462883376) (lf 1155205)) (node (lf 11068532859376786292772) (lf 95665833754670) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 51133264076821) (lf 8855473108646722584676) (lf 51133264076821) (lf 51133264076821)) (node (lf 1859795) (lf 96766553096206) (lf 1859795) (lf 1859795))) (node (node (lf 5301985295) (lf 100064618840118) (lf 14764802140) (lf 5301985295)) (node (lf 34638441930775) (lf 9371864823832450269238) (lf 34638441930775) (lf 34638441930775)) (node (lf 122610379350219) (lf 15234940950) (lf 122610379350219) (lf 122610379350219)) (node (lf 14093884496544902529086) (lf 14899380244) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3825475609) (lf 9060712526) (lf 3825475609) (lf 3825475609)) (node (lf 13624729795) (lf 14630748250) (lf 13624729795) (lf 13624729795)) (node (lf 1876195) (lf 936853182742134846) (lf 1876195) (lf 1876195)) (node (lf 3178809) (lf 120956346138646) (lf 3178809) (lf 3178809))) (node (node (lf 12013838499) (lf 139646903238780) (lf 12013838499) (lf 12013838499)) (node (lf 44535388872717) (lf 1008926169741606990) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389533805) (lf 7674674273965792755724) (lf 8389533805) (lf 8389533805)) (node (lf 3539303) (lf 882793494874718240) (lf 3539303) (lf 3539303)))) (node (node (node (lf 598023) (lf 1035923580733145134) (lf 108863999754296) (lf 598023)) (node (lf 97318524510351) (lf 9371972905825460846638) (lf 97318524510351) (lf 97318524510351)) (node (lf 122610110881991) (lf 1022413881831981068) (lf 122610110881991) (lf 122610110881991)) (node (lf 16645005540) (lf 8117504219226196017166) (lf 16645005540) (lf 16645005540))) (node (node (lf 5436219409) (lf 15033475168) (lf 5436219409) (lf 5436219409)) (node (lf 135802505322647) (lf 8855446061760190873654) (lf 135802505322647) (lf 135802505322647)) (node (lf 68725718605901) (lf 124809469231136) (lf 68725718605901) (lf 68725718605901)) (node (lf 3178761) (lf 6789122477532624715798) (lf 3178761) (lf 3178761))) (node (node (lf 14698111123) (lf 9060712532) (lf 14698111123) (lf 14698111123)) (node (lf 1026932878448541828) (lf 16107143280) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 108203214782563847118798918) (lf 124808529248336) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3457357) (lf 7010555466210603302938) (lf 3457357) (lf 3457357))) (node (node (lf 125355601207428) (lf 15435874348) (lf 125355601207428) (lf 125355601207428)) (node (lf 130305886822541) (lf 1144031961552699476) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584211023) (lf 5534689832924518449166) (lf 7584211023) (lf 7584211023)) (node (lf 3424627) (lf 14899478560) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1646725) (lf 9060335668) (lf 114361960628286) (lf 1646725)) (node (lf 26941189365777) (lf 17046683700) (lf 26941189365777) (lf 26941189365777)) (node (lf 9076798001593970114710) (lf 1022425976594284558) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783975) (lf 82473304375316) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013707411) (lf 1106044) (lf 12013707411) (lf 12013707411)) (node (lf 12416639145) (lf 139651667968076) (lf 12416639145) (lf 12416639145)) (node (lf 123160269373654) (lf 15235055652) (lf 123160269373654) (lf 123160269373654)) (node (lf 3293461) (lf 7010555464011580047382) (lf 3293461) (lf 3293461))) (node (node (lf 14832377997) (lf 1035947770123173978) (lf 14832377997) (lf 14832377997)) (node (lf 5973286983) (lf 1080976068271833164) (lf 5973286983) (lf 5973286983)) (node (lf 62129454227529) (lf 7674485122781442850828) (lf 62129454227529) (lf 62129454227529)) (node (lf 3424599) (lf 14899429402) (lf 3424599) (lf 3424599))) (node (node (lf 8486285992611741450374) (lf 1144034160575987756) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 62128917192783) (lf 126452159529044) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129454063665) (lf 82472901722126) (lf 62129454063665) (lf 62129454063665)) (node (lf 3506557) (lf 114360215797796) (lf 3506557) (lf 3506557)))))) (node (node (node (node (node (lf 90119) (lf 3441023) (lf 11006705700) (lf 90119)) (node (lf 2751782949) (lf 1144040757645852716) (lf 2751782949) (lf 2751782949)) (node (lf 101553901350691461298454544) (lf 136347764326484) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507057660081) (lf 7231817309306648477710) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1646745) (lf 119855827861556) (lf 14899724350) (lf 1646745)) (node (lf 11216124826914795094032) (lf 117653516222516) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 66526963769429) (lf 124804100063246) (lf 66526963769429) (lf 66526963769429)) (node (lf 16577650871) (lf 8117288049742616723476) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013756563) (lf 112159246368844) (lf 12013756563) (lf 12013756563)) (node (lf 16711622825) (lf 15301640270) (lf 16711622825) (lf 16711622825)) (node (lf 1843297) (lf 1022425978204897318) (lf 1843297) (lf 1843297)) (node (lf 3490079) (lf 7674674279463350894614) (lf 3490079) (lf 3490079))) (node (node (lf 990879889287708812) (lf 1080987064797626464) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 5973352521) (lf 8486466156383682871372) (lf 5973352521) (lf 5973352521)) (node (lf 909421) (lf 7231790286609372577804) (lf 909421) (lf 909421)) (node (lf 3277145) (lf 6789149504627947126816) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1204363) (lf 123154362794028) (lf 8117396151526836600880) (lf 1204363)) (node (lf 828759099802173604) (lf 119858445107246) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 5839167571) (lf 9372026973210245202010) (lf 5839167571) (lf 5839167571)) (node (lf 2023669) (lf 738668411193950222) (lf 2023669) (lf 2023669))) (node (node (lf 13624369291) (lf 100061195714565) (lf 999917878491414608) (lf 13624369291)) (node (lf 31339638579237) (lf 112162400469046) (lf 31339638579237) (lf 31339638579237)) (node (lf 1117015867454570648) (lf 1022407285433204758) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1007707) (lf 855765300040679444) (lf 1007707) (lf 1007707))) (node (node (lf 7896026202252887867526) (lf 9060384846) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12819308721) (lf 123159664394326) (lf 12819308721) (lf 12819308721)) (node (lf 123709890961569) (lf 15235153968) (lf 123709890961569) (lf 123709890961569)) (node (lf 3522863) (lf 7969885235038023893014) (lf 3522863) (lf 3522863))) (node (node (lf 6509830161) (lf 1080990363466727526) (lf 6509830161) (lf 6509830161)) (node (lf 14698520779) (lf 9150666036628746534988) (lf 14698520779) (lf 14698520779)) (node (lf 1958115) (lf 8117288045344570212364) (lf 1958115) (lf 1958115)) (node (lf 3514795) (lf 7674701306558673305632) (lf 3514795) (lf 3514795)))) (node (node (node (lf 122887) (lf 95666437734446) (lf 14899609648) (lf 122887)) (node (lf 26941189349415) (lf 95665833803822) (lf 26941189349415) (lf 26941189349415)) (node (lf 102762974708232082422267924) (lf 1080990362728530022) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8389599349) (lf 7969849201842958352398) (lf 8389599349) (lf 8389599349))) (node (node (lf 95667109314694) (lf 1089614) (lf 95667109314694) (lf 95667109314694)) (node (lf 93696104730989123407855654) (lf 100063880265782) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956933029675210) (lf 1022435873004388378) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 140203773386943) (lf 6789095455934860443670) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12416393367) (lf 123151745449991) (lf 12416393367) (lf 12416393367)) (node (lf 55531042086981) (lf 136354475212896) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731139018789) (lf 1022425980218163268) (lf 57731139018789) (lf 57731139018789)) (node (lf 3547567) (lf 6789122479731647971354) (lf 3547567) (lf 3547567))) (node (node (lf 29140078338083) (lf 426028) (lf 29140078338083) (lf 29140078338083)) (node (lf 100344827939109294114947140) (lf 123153624596558) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315693613) (lf 104463000387596) (lf 7315693613) (lf 7315693613)) (node (lf 3391851) (lf 891800694129475616) (lf 3391851) (lf 3391851)))) (node (node (node (lf 335889) (lf 1116988373152940039) (lf 118759604551736) (lf 335889)) (node (lf 96218744414351) (lf 12214255668) (lf 96218744414351) (lf 96218744414351)) (node (lf 122609976631447) (lf 1022435872064864268) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121147447) (lf 118756785979406) (lf 8121147447) (lf 8121147447))) (node (node (lf 11879456909) (lf 15301927012) (lf 11879456909) (lf 11879456909)) (node (lf 9076626847213796245654) (lf 1116992771468492854) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12839366271999406669900) (lf 1022408385884373028) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 3326217) (lf 7969714098252183502870) (lf 3326217) (lf 3326217))) (node (node (lf 1319067) (lf 1035945571099918422) (lf 1319067) (lf 1319067)) (node (lf 98531217785703672605851654) (lf 1008918473160114252) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108016365720846534) (lf 124809066119256) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3457359) (lf 7674701303260138422298) (lf 3457359) (lf 3457359))) (node (node (lf 88859811120682653817520134) (lf 981896874993221676) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8707854107422429315212) (lf 119855089664084) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735119) (lf 81373390077966) (lf 8523735119) (lf 8523735119)) (node (lf 3408249) (lf 6789194542823244169252) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 155659) (lf 9060384773) (lf 8117396146029278461990) (lf 155659)) (node (lf 3288670245) (lf 11677368366) (lf 3288670245) (lf 3288670245)) (node (lf 132506252353741) (lf 9150621006130030886998) (lf 132506252353741) (lf 132506252353741)) (node (lf 1085498367919390896) (lf 84671925010446) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1006739467) (lf 131950321729588) (lf 114362363281476) (lf 1006739467)) (node (lf 11879702673) (lf 8322187316) (lf 11879702673) (lf 11879702673)) (node (lf 103971162662587912732344344) (lf 1022405086275698708) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 13872496543863466164280) (lf 7674638249566820237332) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 46732801122323) (lf 963882479503720524) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228309039) (lf 1015886) (lf 4228309039) (lf 4228309039)) (node (lf 53332287299617) (lf 1022438072832983078) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277089) (lf 828744801788035094) (lf 3277089) (lf 3277089))) (node (node (lf 2214780943) (lf 1035953267681312868) (lf 2214780943) (lf 2214780943)) (node (lf 14027399367) (lf 8855419052257054507084) (lf 14027399367) (lf 14027399367)) (node (lf 909411) (lf 6493929530858903093260) (lf 909411) (lf 909411)) (node (lf 3391835) (lf 6789194540624220913696) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597587) (lf 131948911886343) (lf 999903582692556848) (lf 1597587)) (node (lf 3020251147) (lf 131953073193006) (lf 3020251147) (lf 3020251147)) (node (lf 14430134467) (lf 9150612004428334268512) (lf 14430134467) (lf 14430134467)) (node (lf 2007219) (lf 747675610448707598) (lf 2007219) (lf 2007219))) (node (node (lf 9887652990688889487364) (lf 981884783385329718) (lf 14899871824) (lf 9887652990688889487364)) (node (lf 64324987297813) (lf 119858981978166) (lf 64324987297813) (lf 64324987297813)) (node (lf 1794139) (lf 1022425977131155478) (lf 1794139) (lf 1794139)) (node (lf 1711436586065756268) (lf 108861583835156) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1677910037) (lf 125353386082382) (lf 1677910037) (lf 1677910037)) (node (lf 1515681) (lf 14362312790) (lf 1515681) (lf 1515681)) (node (lf 8302034753247350751392) (lf 1130507972423172152) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3309873) (lf 108861718052886) (lf 3309873) (lf 3309873))) (node (node (lf 15100813457) (lf 126452897906790) (lf 15100813457) (lf 15100813457)) (node (lf 981896882577490058) (lf 1144026463994871884) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1859787) (lf 7674584201973245181964) (lf 1859787) (lf 1859787)) (node (lf 3506533) (lf 855771897110446112) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1171591) (lf 95666572001326) (lf 999903583229427768) (lf 1171591)) (node (lf 34637904994319) (lf 9150548926545760272430) (lf 34637904994319) (lf 34637904994319)) (node (lf 48934106488855) (lf 1144050653250683000) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566565) (lf 104463134605326) (lf 8389566565) (lf 8389566565))) (node (node (lf 3288473615) (lf 1106004) (lf 3288473615) (lf 3288473615)) (node (lf 105015777091751) (lf 8043744286519220420662) (lf 105015777091751) (lf 105015777091751)) (node (lf 9224371956382669815962) (lf 1022408385615937568) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1148555359906676926) (lf 7969687076654419230742) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 12416458905) (lf 125353386082388) (lf 12416458905) (lf 12416458905)) (node (lf 97926681115943860034904068) (lf 15301836900) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 134705543946405) (lf 1022438074980466758) (lf 134705543946405) (lf 134705543946405)) (node (lf 3342661) (lf 7969714100451206758426) (lf 3342661) (lf 3342661))) (node (node (lf 55528894341157) (lf 13690830892) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912724082829) (lf 1144046255204073550) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175177957) (lf 114358605185036) (lf 16175177957) (lf 16175177957)) (node (lf 3285391) (lf 114359947362336) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1187975) (lf 95666572329006) (lf 12348883000) (lf 1187975)) (node (lf 7010555477762724118670) (lf 688180) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 135804653068439) (lf 1022398488803180558) (lf 135804653068439) (lf 135804653068439)) (node (lf 7986798679) (lf 14899331086) (lf 7986798679) (lf 7986798679))) (node (node (lf 7674638256168252850316) (lf 16107233392) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 66524279136309) (lf 119860458373196) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101305037) (lf 1130507971080994852) (lf 15101305037) (lf 15101305037)) (node (lf 3260685) (lf 87970996813846) (lf 3260685) (lf 3260685))) (node (node (lf 14832328853) (lf 1117010364258517078) (lf 14832328853) (lf 14832328853)) (node (lf 1035937878814244998) (lf 112158508171340) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9076870067985174806694) (lf 124809334554716) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260753) (lf 855768598575562778) (lf 3260753) (lf 3260753))) (node (node (lf 127005338443943) (lf 119852807913516) (lf 127005338443943) (lf 127005338443943)) (node (lf 100949364581849158054887438) (lf 1080987063388209236) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 17114734831) (lf 6493929531958414721038) (lf 17114734831) (lf 17114734831)) (node (lf 3187075) (lf 8117396144929766834212) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138821) (lf 1089580) (lf 107763280150566) (lf 1138821)) (node (lf 7046832169) (lf 1035923578652360750) (lf 7046832169) (lf 7046832169)) (node (lf 132506252353681) (lf 8412724223781565628506) (lf 132506252353681) (lf 132506252353681)) (node (lf 958563) (lf 7231844330904412749838) (lf 958563) (lf 958563))) (node (node (lf 9597722763) (lf 139646432870405) (lf 14899773508) (lf 9597722763)) (node (lf 16174686353) (lf 1144034160575987764) (lf 16174686353) (lf 16174686353)) (node (lf 136904298930391) (lf 936830092997951508) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905708437720) (lf 7969822183543728963604) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 83572884127876) (lf 1035940073407561804) (lf 83572884127876) (lf 83572884127876)) (node (lf 12819292335) (lf 15033172052) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401054597152) (lf 1022425978875985968) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3375405) (lf 8117423158830949711894) (lf 3375405) (lf 3375405))) (node (node (lf 4228079639) (lf 1117018060974129252) (lf 4228079639) (lf 4228079639)) (node (lf 14564335817) (lf 8855446073854818779212) (lf 14564335817) (lf 14564335817)) (node (lf 811083) (lf 6493947545257412608012) (lf 811083) (lf 811083)) (node (lf 3539291) (lf 8117360113933724549152) (lf 3539291) (lf 3539291)))) (node (node (node (lf 172037) (lf 139646903238700) (lf 107763951239216) (lf 172037)) (node (lf 26941055131661) (lf 9371864819434403758126) (lf 26941055131661) (lf 26941055131661)) (node (lf 981902380672499858) (lf 1080987064193646688) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023603) (lf 8117360104038119899150) (lf 2023603) (lf 2023603))) (node (node (lf 13758505101) (lf 1116992772072472630) (lf 14899937368) (lf 13758505101)) (node (lf 1499191) (lf 136351656640566) (lf 1499191) (lf 1499191)) (node (lf 104576584816600607743361050) (lf 124809469149206) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1711436585663037532) (lf 118757188632596) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 2214797333) (lf 136348502523982) (lf 2214797333) (lf 2214797333)) (node (lf 4765294659) (lf 126458467762266) (lf 4765294659) (lf 4765294659)) (node (lf 1013430876934635680) (lf 1022435875017654328) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3424567) (lf 8117540252421261557782) (lf 3424567) (lf 3424567))) (node (node (lf 3422871587) (lf 136348502556792) (lf 3422871587) (lf 3422871587)) (node (lf 42336231399437) (lf 8322187342) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444023323630321834) (lf 7674638245168773726220) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3424615) (lf 7969876233336327274528) (lf 3424615) (lf 3424615)))) (node (node (node (lf 139271) (lf 981880385338818606) (lf 8117450199120411656248) (lf 139271)) (node (lf 91277957943850287122169870) (lf 981880384600621102) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12618104419007622332438) (lf 1022401787203895308) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 7852564533) (lf 8117459183229922230286) (lf 7852564533) (lf 7852564533))) (node (node (lf 5435957261) (lf 14630821978) (lf 5435957261) (lf 5435957261)) (node (lf 105015642841239) (lf 9371909859828724056118) (lf 105015642841239) (lf 105015642841239)) (node (lf 68725987057755) (lf 1022425977802244128) (lf 68725987057755) (lf 68725987057755)) (node (lf 3514795) (lf 84672461881366) (lf 3514795) (lf 3514795))) (node (node (lf 1269787) (lf 136347495596039) (lf 1269787) (lf 1269787)) (node (lf 918844288368394372) (lf 15436054630) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1099004218327990436) (lf 1022435876628267088) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3293511) (lf 87971265249306) (lf 3293511) (lf 3293511))) (node (node (lf 1026913085091496068) (lf 14630469676) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 121510062301325) (lf 1080981565829988436) (lf 121510062301325) (lf 121510062301325)) (node (lf 1957999) (lf 122055186776076) (lf 1957999) (lf 1957999)) (node (lf 3482023) (lf 990879885931806752) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1187973) (lf 425991) (lf 7969885257028256448574) (lf 1187973)) (node (lf 8781505959783715618958) (lf 16107044916) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 9076798002144061571222) (lf 1022405085873045518) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130791) (lf 6789077440436839301140) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570207763) (lf 1015813) (lf 5570207763) (lf 5570207763)) (node (lf 11511308765289750364184) (lf 131955086458956) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 140202833862871) (lf 1022435873675477028) (lf 140202833862871) (lf 140202833862871)) (node (lf 3195157) (lf 999890386807996438) (lf 3195157) (lf 3195157))) (node (node (lf 1319061) (lf 117656804884566) (lf 1319061) (lf 1319061)) (node (lf 1646665) (lf 1008918473160163404) (lf 1646665) (lf 1646665)) (node (lf 62129454243913) (lf 1859688) (lf 62129454243913) (lf 62129454243913)) (node (lf 3473749) (lf 118757591285786) (lf 3473749) (lf 3473749))) (node (node (lf 127005875298467) (lf 1008923970718318636) (lf 127005875298467) (lf 127005875298467)) (node (lf 1712209) (lf 1117018059967332436) (lf 1712209) (lf 1712209)) (node (lf 17114718383) (lf 7305586271203111387150) (lf 17114718383) (lf 17114718383)) (node (lf 3416479) (lf 104464611000356) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1138823) (lf 9060335660) (lf 118758396592166) (lf 1138823)) (node (lf 12416524455) (lf 112161863598126) (lf 12416524455) (lf 12416524455)) (node (lf 1080987069898653840) (lf 9371972930014716657754) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 974931) (lf 999887087736193038) (lf 974931) (lf 974931))) (node (node (lf 10403045515) (lf 12214919222) (lf 999920076843614278) (lf 10403045515)) (node (lf 3557187619) (lf 1117018059967332404) (lf 3557187619) (lf 3557187619)) (node (lf 136904298930377) (lf 15234924564) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905708208312) (lf 7231979442191768993812) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 118209782161559) (lf 1117004866834595916) (lf 118209782161559) (lf 118209782161559)) (node (lf 139650796011694) (lf 16643981396) (lf 139650796011694) (lf 139650796011694)) (node (lf 123710025179345) (lf 1022438073504071728) (lf 123710025179345) (lf 123710025179345)) (node (lf 3359023) (lf 7674728322658879438870) (lf 3359023) (lf 3359023))) (node (node (lf 1288063580436119566) (lf 1144039658134208517) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 6107553867) (lf 8855464088253328293964) (lf 6107553867) (lf 6107553867)) (node (lf 1941731) (lf 6493974566855176880140) (lf 1941731) (lf 1941731)) (node (lf 3375457) (lf 8117396142730743578656) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1220741) (lf 11678031918) (lf 114361021104176) (lf 1220741)) (node (lf 11068532859376786292748) (lf 963865983540953134) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 48933972254741) (lf 1035953266943115364) (lf 48933972254741) (lf 48933972254741)) (node (lf 1859763) (lf 999900281875922958) (lf 1859763) (lf 1859763))) (node (node (lf 81605370723237347941498886) (lf 1144014369366392837) (lf 1818728) (lf 81605370723237347941498886)) (node (lf 31339772698647) (lf 1008906378532208694) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610379350171) (lf 1022405086678351898) (lf 122610379350171) (lf 122610379350171)) (node (lf 1720444884832141374) (lf 9932963860) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 5972959257) (lf 139647037456462) (lf 5972959257) (lf 5972959257)) (node (lf 14161600707) (lf 139652607492186) (lf 14161600707) (lf 14161600707)) (node (lf 1892579) (lf 138003609010238) (lf 1892579) (lf 1892579)) (node (lf 3227961) (lf 122055857864726) (lf 3227961) (lf 3227961))) (node (node (lf 11476983971) (lf 11677319212) (lf 11476983971) (lf 11476983971)) (node (lf 51132727140365) (lf 1144034160575987790) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584194637) (lf 8117396131735627300876) (lf 7584194637) (lf 7584194637)) (node (lf 3211625) (lf 107762877497376) (lf 3211625) (lf 3211625)))) (node (node (node (lf 204805) (lf 1035923580867362862) (lf 999913478834225208) (lf 204805)) (node (lf 105015240155303) (lf 1035923580129165358) (lf 105015240155303) (lf 105015240155303)) (node (lf 122610110881943) (lf 1022418279878557708) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023543) (lf 999913476015652878) (lf 2023543) (lf 2023543))) (node (node (lf 9731956877) (lf 15033171975) (lf 9731956877) (lf 9731956877)) (node (lf 135801968320663) (lf 9150611981338590085174) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332555767885) (lf 138003608764448) (lf 53332555767885) (lf 53332555767885)) (node (lf 3211529) (lf 7010483406417541988374) (lf 3211529) (lf 3211529))) (node (node (lf 14698111115) (lf 139646433132549) (lf 14698111115) (lf 14698111115)) (node (lf 1026932878649892996) (lf 139654083887216) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 108203214782563847118798886) (lf 15235416144) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490125) (lf 8117360110635189665818) (lf 3490125) (lf 3490125))) (node (node (lf 1368103) (lf 16107044908) (lf 1368103) (lf 1368103)) (node (lf 8707854109071898132676) (lf 1008926169741606996) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584210991) (lf 5682263785514463297550) (lf 7584210991) (lf 7584210991)) (node (lf 3473779) (lf 10738270240) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1253521) (lf 8926167092) (lf 8117540274411494113342) (lf 1253521)) (node (lf 62125695688749) (lf 1144026463994478644) (lf 62125695688749) (lf 62125695688749)) (node (lf 1777753) (lf 936826794463068174) (lf 1777753) (lf 1777753)) (node (lf 17114783959) (lf 5903651739295679725588) (lf 17114783959) (lf 17114783959))) (node (node (lf 14161191059) (lf 17046683653) (lf 14161191059) (lf 14161191059)) (node (lf 12416639129) (lf 688206) (lf 12416639129) (lf 12416639129)) (node (lf 1144037465621479638) (lf 1022413883576811558) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3326229) (lf 7305703369191469744150) (lf 3326229) (lf 3326229))) (node (node (lf 1810593) (lf 1080983766262743130) (lf 1810593) (lf 1810593)) (node (lf 7047028807) (lf 1117004865827668044) (lf 7047028807) (lf 7047028807)) (node (lf 62129454227497) (lf 8117206980551277395980) (lf 62129454227497) (lf 62129454227497)) (node (lf 3473751) (lf 10335617050) (lf 3473751) (lf 3473751))) (node (node (lf 8486322021408760414342) (lf 1035951066443415596) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 62128917192781) (lf 1144040757645852756) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510992464) (lf 5903651735997144842254) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3539325) (lf 999917875538624548) (lf 3539325) (lf 3539325)))))) (node (node (node (node (node (lf 155655) (lf 3473791) (lf 8117360117232259432486) (lf 155655)) (node (lf 3288670247) (lf 1144046255204073516) (lf 3288670247) (lf 3288670247)) (node (lf 101553901350691461164236816) (lf 139646433460308) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132507124990160) (lf 7674539167076483022862) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1646761) (lf 123154228576308) (lf 12751536190) (lf 1646761)) (node (lf 11216124826914660876304) (lf 119852807913524) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 66526426865689) (lf 15234875406) (lf 66526426865689) (lf 66526426865689)) (node (lf 2039929) (lf 999887088138846228) (lf 2039929) (lf 2039929))) (node (node (lf 14161240211) (lf 112155823800325) (lf 14161240211) (lf 14161240211)) (node (lf 16711622809) (lf 15435874382) (lf 16711622809) (lf 16711622809)) (node (lf 53332555800657) (lf 936839988602601510) (lf 53332555800657) (lf 53332555800657)) (node (lf 3522847) (lf 7969822184643240591382) (lf 3522847) (lf 3522847))) (node (node (lf 2214813719) (lf 1080987064931844192) (lf 2214813719) (lf 2214813719)) (node (lf 7047094345) (lf 9150548943038434689100) (lf 7047094345) (lf 7047094345)) (node (lf 893027) (lf 7674512144379207122956) (lf 893027) (lf 893027)) (node (lf 3293529) (lf 7305658338692754096160) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1335435) (lf 125353251864620) (lf 828759095439196208) (lf 1335435)) (node (lf 1400875) (lf 123156980039726) (lf 1400875) (lf 1400875)) (node (lf 6107603027) (lf 1144034160576266330) (lf 6107603027) (lf 6107603027)) (node (lf 2056437) (lf 90169483231246) (lf 2056437) (lf 2056437))) (node (node (lf 7453250302387237781643) (lf 100064618512438) (lf 118761215164496) (lf 7453250302387237781643)) (node (lf 31339638579221) (lf 12214452278) (lf 31339638579221) (lf 31339638579221)) (node (lf 1117012018962432152) (lf 1022408384944848918) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2089211) (lf 104463537258516) (lf 2089211) (lf 2089211))) (node (node (lf 963870386017198214) (lf 117656804573262) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12819308705) (lf 126458199326806) (lf 12819308705) (lf 12819308705)) (node (lf 123709890896033) (lf 11812167728) (lf 123709890896033) (lf 123709890896033)) (node (lf 3211569) (lf 8117459187627968741398) (lf 3211569) (lf 3211569))) (node (node (lf 1297089471455625232) (lf 1117019160351539302) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 13758980235) (lf 1080976069077368908) (lf 13758980235) (lf 13758980235)) (node (lf 2056431) (lf 999887087601975308) (lf 2056431) (lf 2056431)) (node (lf 3375461) (lf 7969849211738563002400) (lf 3375461) (lf 3375461)))) (node (node (node (lf 188423) (lf 95666571952174) (lf 11812012080) (lf 188423)) (node (lf 26941189349391) (lf 1144009971320127534) (lf 26941189349391) (lf 26941189349391)) (node (lf 102762974726246480931749908) (lf 1117019159747559526) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8121131109) (lf 8117423154432903200782) (lf 8121131109) (lf 8121131109))) (node (node (lf 1187857) (lf 638983) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407855638) (lf 981884780365381686) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675162) (lf 138003608715290) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1148555360443678942) (lf 7010456384819777716246) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 14563877015) (lf 123154362794068) (lf 14563877015) (lf 14563877015)) (node (lf 97926090784102505085681668) (lf 15033401440) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678076773038304280644) (lf 15235317828) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3195205) (lf 7010483408616565243930) (lf 3195205) (lf 3195205))) (node (node (lf 29140078370853) (lf 123151745187884) (lf 29140078370853) (lf 29140078370853)) (node (lf 100344827939109294114947084) (lf 1144037459110920270) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8389501005) (lf 107761535320076) (lf 8389501005) (lf 8389501005)) (node (lf 3457387) (lf 108862389141536) (lf 3457387) (lf 3457387)))) (node (node (node (lf 598033) (lf 1116988374160179246) (lf 990893080071340088) (lf 598033)) (node (lf 105015105872015) (lf 100061195714612) (lf 105015105872015) (lf 105015105872015)) (node (lf 118211661586583) (lf 124809469067276) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523800679) (lf 999920073085517838) (lf 8523800679) (lf 8523800679))) (node (node (lf 14026940557) (lf 15436128358) (lf 14026940557) (lf 14026940557)) (node (lf 9076653869361651826838) (lf 13690847308) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709890977997) (lf 1022413883442593828) (lf 123709890977997) (lf 123709890977997)) (node (lf 3178765) (lf 8117288050842128351254) (lf 3178765) (lf 3178765))) (node (node (lf 14832378011) (lf 1080981565829988357) (lf 14832378011) (lf 14832378011)) (node (lf 98531217821732469624815622) (lf 1035940071326990412) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1108016365720846502) (lf 14496325720) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3490127) (lf 7969849208440028119066) (lf 3490127) (lf 3490127))) (node (node (lf 96218610196643) (lf 1080976068271767596) (lf 96218610196643) (lf 96218610196643)) (node (lf 8707854109071898083468) (lf 1144034160575987796) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735087) (lf 5682272792713718054926) (lf 8523735087) (lf 8523735087)) (node (lf 3424633) (lf 7231916400593078714404) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 548875) (lf 95666437472300) (lf 101166210285606) (lf 548875)) (node (lf 3825541157) (lf 918829986595897390) (lf 3825541157) (lf 3825541157)) (node (lf 123709085556881) (lf 9371981935014948159574) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507124760752) (lf 6493974567954688507918) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1812045835) (lf 136348368306228) (lf 118760409858116) (lf 1812045835)) (node (lf 16174686383) (lf 139646433132596) (lf 16174686383) (lf 16174686383)) (node (lf 103972048106303450790821912) (lf 1022413882368851988) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 13872496543863466033208) (lf 96766955749396) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10182836929063844724740) (lf 981896878013235276) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 69823216672815) (lf 17046683726) (lf 69823216672815) (lf 69823216672815)) (node (lf 1585320401323098192) (lf 124805710676006) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3293473) (lf 101165136543766) (lf 3293473) (lf 3293473))) (node (node (lf 4228128791) (lf 1080989263955099748) (lf 4228128791) (lf 4228128791)) (node (lf 14564270279) (lf 981896877275037772) (lf 14564270279) (lf 14564270279)) (node (lf 1007727) (lf 8117243009348296425484) (lf 1007727) (lf 1007727)) (node (lf 3440987) (lf 7010555469509138186272) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597603) (lf 136348368306220) (lf 104465416306736) (lf 1597603)) (node (lf 11745452195) (lf 136351119769646) (lf 11745452195) (lf 11745452195)) (node (lf 14430134419) (lf 1026943868665102432) (lf 14430134419) (lf 14430134419)) (node (lf 2056439) (lf 91268994875406) (lf 2056439) (lf 2056439))) (node (node (lf 9887797105876965343236) (lf 1008906381149601846) (lf 13959495760) (lf 9887797105876965343236)) (node (lf 11363716797751741530148) (lf 123157516910646) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 12765696388745191374922) (lf 1022431474689376278) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 1711436586065756252) (lf 999913476418306068) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 2214797335) (lf 126452897726542) (lf 2214797335) (lf 2214797335)) (node (lf 1450145) (lf 139652339056726) (lf 1450145) (lf 1450145)) (node (lf 1013431976714764448) (lf 1022425979412856888) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3375413) (lf 8117504223624242528278) (lf 3375413) (lf 3375413))) (node (node (lf 1843361) (lf 131950321827952) (lf 1843361) (lf 1843361)) (node (lf 1679437) (lf 117653516222542) (lf 1679437) (lf 1679437)) (node (lf 1859755) (lf 7674593209172499939340) (lf 1859755) (lf 1859755)) (node (lf 3539301) (lf 104464342564896) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1237127) (lf 963865983540641797) (lf 855785091249979448) (lf 1237127)) (node (lf 34637770711055) (lf 963865986091106350) (lf 34637770711055) (lf 34637770711055)) (node (lf 12618104419557713788998) (lf 1022395190134030348) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8389566549) (lf 7674728318260832927758) (lf 8389566549) (lf 8389566549))) (node (node (lf 5435957263) (lf 14362001413) (lf 5435957263) (lf 5435957263)) (node (lf 105015777091735) (lf 8855401025763917086774) (lf 105015777091735) (lf 105015777091735)) (node (lf 1810525) (lf 1022413883174158368) (lf 1810525) (lf 1810525)) (node (lf 9408965512754617893054) (lf 8117261029244364079126) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14563942553) (lf 126452897726548) (lf 14563942553) (lf 14563942553)) (node (lf 125907571876035) (lf 139653278580836) (lf 125907571876035) (lf 125907571876035)) (node (lf 1099008066820260036) (lf 124809469542470) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3162439) (lf 8117288053041151606810) (lf 3162439) (lf 3162439))) (node (node (lf 88253503491431971867082756) (lf 639020) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 121510062301381) (lf 136347764326478) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175177933) (lf 999917873928011788) (lf 16175177933) (lf 16175177933)) (node (lf 3375473) (lf 999917875270189088) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1253511) (lf 100064484048948) (lf 7969876249829001691198) (lf 1253511)) (node (lf 8781505959783715651750) (lf 14362001460) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 135804116066455) (lf 675618016075104270) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986798647) (lf 9530310670) (lf 7986798647) (lf 7986798647))) (node (node (lf 1204243) (lf 16643981317) (lf 1204243) (lf 1204243)) (node (lf 66524279119913) (lf 123158993305676) (lf 66524279119913) (lf 66524279119913)) (node (lf 123160135155916) (lf 1022425978070679588) (lf 123160135155916) (lf 123160135155916)) (node (lf 3326221) (lf 999889287296352278) (lf 3326221) (lf 3326221))) (node (node (lf 1269901) (lf 1117010364392734806) (lf 1269901) (lf 1269901)) (node (lf 8486466154191170060422) (lf 1144026463994495052) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454243941) (lf 15235514460) (lf 62129454243941) (lf 62129454243941)) (node (lf 3342673) (lf 104463939911706) (lf 3342673) (lf 3342673))) (node (node (lf 127005875314855) (lf 123151745450028) (lf 127005875314855) (lf 127005875314855)) (node (lf 12322920481182758551566) (lf 123153624596564) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16175194287) (lf 6789077437138304417806) (lf 16175194287) (lf 16175194287)) (node (lf 3219847) (lf 828752498369429540) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204357) (lf 1105964) (lf 7969885243834116915238) (lf 1204357)) (node (lf 7046897705) (lf 95665833541678) (lf 7046897705) (lf 7046897705)) (node (lf 1080987069898653896) (lf 8486511200076538052698) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 958547) (lf 7674566188674247294990) (lf 958547) (lf 958547))) (node (node (lf 10403029131) (lf 139646903238708) (lf 13154189380) (lf 10403029131)) (node (lf 1080961229026295952) (lf 1035951066443415604) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 123709622509721) (lf 1022431474555158548) (lf 123709622509721) (lf 123709622509721)) (node (lf 136905708437688) (lf 8117396136133673811988) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1237015) (lf 1035940073541779532) (lf 1237015) (lf 1237015)) (node (lf 17114325175) (lf 15301640276) (lf 17114325175) (lf 17114325175)) (node (lf 123710025212121) (lf 936845486160740400) (lf 123710025212121) (lf 123710025212121)) (node (lf 3440941) (lf 999903580947726358) (lf 3440941) (lf 3440941))) (node (node (lf 4228079631) (lf 125352647884805) (lf 4228079631) (lf 4228079631)) (node (lf 1663051) (lf 1008918475039309900) (lf 1663051) (lf 1663051)) (node (lf 614443) (lf 8117261023746805940236) (lf 614443) (lf 614443)) (node (lf 3244381) (lf 999895885037305888) (lf 3244381) (lf 3244381)))) (node (node (node (lf 303109) (lf 139646432804871) (lf 999907980739133488) (lf 303109)) (node (lf 26941055082509) (lf 1008901980485697582) (lf 26941055082509) (lf 26941055082509)) (node (lf 46734814781461) (lf 9372026976508780085344) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056419) (lf 999895883829346318) (lf 2056419) (lf 2056419))) (node (node (lf 918813498284261508) (lf 100063880069125) (lf 14496366680) (lf 918813498284261508)) (node (lf 31339772796967) (lf 12214829110) (lf 31339772796967) (lf 31339772796967)) (node (lf 12765696388194831515674) (lf 138003608682518) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2089087) (lf 999920073488171028) (lf 2089087) (lf 2089087))) (node (node (lf 3825410069) (lf 8322138117) (lf 3825410069) (lf 3825410069)) (node (lf 13356277955) (lf 131956025983066) (lf 13356277955) (lf 13356277955)) (node (lf 827491) (lf 124806918635576) (lf 827491) (lf 827491)) (node (lf 3473719) (lf 118757322850326) (lf 3473719) (lf 3473719))) (node (node (lf 11208532131) (lf 1144050653250650119) (lf 11208532131) (lf 11208532131)) (node (lf 51132458688525) (lf 139646433132622) (lf 51132458688525) (lf 51132458688525)) (node (lf 1941613) (lf 8117360102938608271372) (lf 1941613) (lf 1941613)) (node (lf 3457383) (lf 8117450185926272122912) (lf 3457383) (lf 3457383)))) (node (node (node (lf 204807) (lf 1008901983103090734) (lf 107764488110136) (lf 204807)) (node (lf 91277957943849737030778894) (lf 9371927869829187059758) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 122610110882003) (lf 1022407284762116108) (lf 122610110882003) (lf 122610110882003)) (node (lf 7852433461) (lf 999907978457432078) (lf 7852433461) (lf 7852433461))) (node (node (lf 3288604689) (lf 14630838362) (lf 3288604689) (lf 3288604689)) (node (lf 100617327796375) (lf 9371927874227233570870) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398294605) (lf 1022431475360464928) (lf 51133398294605) (lf 51133398294605)) (node (lf 3547567) (lf 6051252714582900473878) (lf 3547567) (lf 3547567))) (node (node (lf 6107127827) (lf 136348502523988) (lf 6107127827) (lf 6107127827)) (node (lf 8412634141899923931268) (lf 139653412798566) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074083391570215076) (lf 1022438075651555408) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3342663) (lf 90170288537626) (lf 3342663) (lf 3342663))) (node (node (lf 1026913085091496068) (lf 15033172012) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 130306155323533) (lf 1117010363385823316) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584211047) (lf 14899314700) (lf 7584211047) (lf 7584211047)) (node (lf 3359091) (lf 120957017227296) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1253509) (lf 112159112134708) (lf 108864402407486) (lf 1253509)) (node (lf 8781505959233624260750) (lf 16643981364) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076770979996205891734) (lf 1022408384407977998) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712130775) (lf 7969669061156398088212) (lf 16712130775) (lf 16712130775))) (node (node (lf 10134659219) (lf 1089660) (lf 10134659219) (lf 10134659219)) (node (lf 11511308765289750265880) (lf 136353133035596) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 140202699612375) (lf 124809469263908) (lf 140202699612375) (lf 140202699612375)) (node (lf 3227925) (lf 91269531746326) (lf 3227925) (lf 3227925))) (node (node (lf 14832378005) (lf 1144031961552699397) (lf 14832378005) (lf 14832378005)) (node (lf 4899528773) (lf 1026932871938080844) (lf 4899528773) (lf 4899528773)) (node (lf 62129454243881) (lf 5903597691702104670220) (lf 62129454243881) (lf 62129454243881)) (node (lf 3359063) (lf 999920073890824218) (lf 3359063) (lf 3359063))) (node (node (lf 127005875364007) (lf 1008926169741606956) (lf 127005875364007) (lf 127005875364007)) (node (lf 53331750412365) (lf 1080990361923141716) (lf 53331750412365) (lf 53331750412365)) (node (lf 1974385) (lf 8117243010447808053262) (lf 1974385) (lf 1974385)) (node (lf 3441021) (lf 999907979933827108) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1204359) (lf 8926167084) (lf 120957419880486) (lf 1204359)) (node (lf 11879653541) (lf 11677581358) (lf 11879653541) (lf 11879653541)) (node (lf 1080987069898621072) (lf 9150621008329054142554) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 811091) (lf 720654012684435470) (lf 811091) (lf 811091))) (node (node (lf 11476787339) (lf 918834384642424837) (lf 120959567364166) (lf 11476787339)) (node (lf 12282388643) (lf 126452159529012) (lf 12282388643) (lf 12282388643)) (node (lf 136904298930329) (lf 16845537300) (lf 136904298930329) (lf 136904298930329)) (node (lf 136905573990584) (lf 7969849205141493235732) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 118209782145171) (lf 112159112527948) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564857) (lf 1015892) (lf 1564857) (lf 1564857)) (node (lf 123710025179297) (lf 124809469362224) (lf 123710025179297) (lf 123710025179297)) (node (lf 3440943) (lf 7969876227838769135638) (lf 3440943) (lf 3440943))) (node (node (lf 1288063580033433614) (lf 1144039658604183652) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 6107521091) (lf 9150611993433217990732) (lf 6107521091) (lf 6107521091)) (node (lf 2056429) (lf 7305631306099873546252) (lf 2056429) (lf 2056429)) (node (lf 3408225) (lf 999900283083882528) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1351813) (lf 11678048302) (lf 999917876343930928) (lf 1351813)) (node (lf 11068532857727317475340) (lf 981880382318870574) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 51132995510293) (lf 1080989263216902244) (lf 51132995510293) (lf 51132995510293)) (node (lf 1728691) (lf 828740403741523982) (lf 1728691) (lf 1728691))) (node (node (lf 783705509597364358) (lf 13691297868) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 34638307680279) (lf 1035927976699084854) (lf 34638307680279) (lf 34638307680279)) (node (lf 121510733373595) (lf 1022408385213284378) (lf 121510733373595) (lf 121510733373595)) (node (lf 1720444884832075838) (lf 5903651740395191353366) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 5973155865) (lf 117653516222469) (lf 5973155865) (lf 5973155865)) (node (lf 8338874188302428700867) (lf 125359358771296) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859779) (lf 124807321288766) (lf 1859779) (lf 1859779)) (node (lf 3277113) (lf 14899396630) (lf 3277113) (lf 3277113))) (node (node (lf 12013854883) (lf 1008901980485435436) (lf 12013854883) (lf 12013854883)) (node (lf 51132458639373) (lf 1026943867054456910) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584194605) (lf 101164465455116) (lf 7584194605) (lf 7584194605)) (node (lf 3260777) (lf 7969885240535582031904) (lf 3260777) (lf 3260777)))) (node (node (node (lf 335877) (lf 1080959577006932014) (lf 114361557975096) (lf 335877)) (node (lf 97318524477583) (lf 1080959576402952238) (lf 97318524477583) (lf 97318524477583)) (node (lf 119311441649815) (lf 1022421578413490188) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523817079) (lf 114358739402766) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805715087) (lf 15033491552) (lf 10805715087) (lf 10805715087)) (node (lf 7010591510958326464662) (lf 9150620988537844842550) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057749) (lf 124805308022816) (lf 68725987057749) (lf 68725987057749)) (node (lf 3227913) (lf 7231844335302459260950) (lf 3227913) (lf 3227913))) (node (node (lf 119857170497674) (lf 139646903238740) (lf 119857170497674) (lf 119857170497674)) (node (lf 1630279) (lf 16644014200) (lf 1630279) (lf 1630279)) (node (lf 108203214782563297027211302) (lf 16846028880) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3359055) (lf 999895884634652698) (lf 3359055) (lf 3359055))) (node (node (lf 56628003266595) (lf 16643981356) (lf 56628003266595) (lf 56628003266595)) (node (lf 8117504253868195217548) (lf 1035947767908483156) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523735143) (lf 5903624714399380570126) (lf 8523735143) (lf 8523735143)) (node (lf 3506547) (lf 6789149506826970382372) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1384593) (lf 5637570567) (lf 999917877283455038) (lf 1384593)) (node (lf 62125695688745) (lf 123151745400884) (lf 62125695688745) (lf 62125695688745)) (node (lf 53332287348821) (lf 1022431474152505358) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114783927) (lf 84672327663636) (lf 17114783927) (lf 17114783927))) (node (node (lf 10403111059) (lf 17046741118) (lf 10403111059) (lf 10403111059)) (node (lf 16711622839) (lf 14362001486) (lf 16711622839) (lf 16711622839)) (node (lf 139653010940122) (lf 1022418281623388198) (lf 139653010940122) (lf 139653010940122)) (node (lf 3162391) (lf 8117360108436166410262) (lf 3162391) (lf 3162391))) (node (node (lf 1220749) (lf 119855828140122) (lf 1220749) (lf 1220749)) (node (lf 5436416069) (lf 112158508220492) (lf 5436416069) (lf 5436416069)) (node (lf 66528037642313) (lf 999877191997177868) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490135) (lf 8117306070738196004896) (lf 3490135) (lf 3490135))) (node (node (lf 8486322024707362447494) (lf 1080987063388209196) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 62128917192777) (lf 1117024657037197396) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488510992432) (lf 6493947546356924235790) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3359103) (lf 990882084955062308) (lf 3359103) (lf 3359103)))))))
set_option maxRecDepth 524288 in
private def p29389 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7347fa47f3a3361fca8fac1e10ab901ae40a88730082472c471806b107947ce45f84e3119501ae0e6801500ea01ac05f801900f247cc0fd832123c147ce01f8e2706423f8c1258feaa3e319342e085370d421e9c39787f10a960acc21f86b2a3df19342e086ad8d421ab28f6c53d23c547ae33991d8a3d314640c247198faa1c627f8c1cd1fe1479e01d8041081a0f9a8f2c39d219d1abe35086aea3c719d48eb51e18bd618223b2c7d50ec9477e25e815ea02b40542ac908aa3bb0a8c32047178f521fa438b50499d3a0aac824471d90021c728edc2051a1d306e60d8068a3b317b436451d78bd6159a8eac4dd21d1474e267850e8f171e2c400879d0a1d474633b84950d29473e2f7828f0c11473617f86790d2d472e29d91ca8f6b1ed43f48762a39719642a747ab8faa1eaa8e4c4d509411b7e3f086df00d1471e20291b7a36e01a28e2c7a90fd21fda12ec25d03f51bfe3f686fe8feb127c04447d98fea1f6431151c389aa4572370c6e100d147063c186f58fde1bd288dc069015a306e31386dc971f1c2c0d34b7589aa2dd241dc2bd10752e265ee84e317112dd626d84d916e92dfe5c78b7f172e135c5f74b7f89a2134c5bf4b8f98362e3c26e8be48dd3446c37451bf893e46f620a8088a3772adc5b1830f146146e616388050e6b1fa439a513d8caa1f6e3f487db0c451bc63f686f08c5f19b4227913d0ab5189e3f786e88b4f189c31785a70d2d1b8637081110f9a1be288fc069223e1e128dbc6df0fc21daa2d3c5a713430cac30447118fc21c424cfc99f134202228dac0e3011146ce190860ca363054404451af851e0cca8d6c2950526022287dd0cf0c9e43ea8d5c42b067a0daa8d4c2e905c203fc0a28122a34f1a9c33d85f10d9143ae875878aa32719c48c9477b8fd21dea8d2c7a50ecd468e0a88223234303ac04447b78faa1eda3ffc7f110021ffc35c519f8f3e14428cec429095d466e3fa879ea3331fc43afc8010ebd44fe29c913ea32f199c2ef86b8a32b16b431d84caa3270464164519186c2156a8c7c0e10181463623582e8a317078412b5189a23e01a28c3c70b0e7b1f8439e47c58f8a1fd43b047878f0e1d063cd8740a30b10a422851838b9e181a36cc5d90db146062ec86b8a2ff17bc30647c78f8e16628bec5ed0d8d45ee2f7826ea2f3046479f516f8cfa1b1a8a9c64f15151b4e36987f2a28b0fe4300478d8d4a0e6c2e391448db31a943c686d922a543fe8b7877a8db31e2c35c86d90c2643fa8bbc8010f15454e35284b3096216448a946bf8d461afa8bac5e50d7d45ce2f686cca1fb02ec72447a38cd61af23c6c6a10ffe200c36c86d30fe21e3487e46d58daa1e8a39fc0690e7e0be28b8c0ff025145a62ec90f4894b11fc22844a18b9245a435c447989420214252447388f218cc23946bb8bce1a8c335830f0d7545be3f488048d571a8c355916d8e4a45ae35186670bbe1aea2afc5390abd1ad632786b4a2d31c94358516786361b228b2c2190aa1458e29e854103f51f0e36c87c30b3145862cc87f110021f0a3c9c6d50f25457e2e384db22bb1a8c8ae86ab0fe21b643c587ff21c145761ce85e50d46184c30b86b9083a12ba8adc7f50f1945661d383a30061455e35c841d883a1e328aad1411009454e30e86b8a2a314fc2a08030a29f19a435c475b8faa1d6a8a6c5ff22971fcc3fa87d0a293432c3e75147884e135c257514590061b4c3c687ff0db21fc426d86ab0c2e12ba8a1c5d9225b1a8c35d4725a25a1ffa36bc6d70e4945063f487b4a1a343442cc513f86c2157a89ec7b70faa1df289dc5990f221f543e351398b16165c300824707dd44de0a38120a26b109422746b98d461ae2899c78b10021d62898c0c50186027406f80e11f1e3bec0c38f5aa25f1e2c896c8010fe11c863ea8720a2571c843ea8806a2530314061802500fa048a893c1f90be607f2892c0f70229448e02881f90be6442a890c2f700d21cfe39f911f8f9a1b8288ec33706d9075601f821903a9446e3f78708a23310ac263511781fa03ec32050c58d06431288ac38d0835444e31a863f08e13f1629e85610b6907560db81d49f77014c8894fb19f623f141bb8fba9f630df41c18fb0a2270cec1b550c3a1860dc41c5838d07b900060078001087e0d1a888c051043a0222261c4c30b6911a61d285b488c711a42318640a21f0e3420f510d9fba17ec7e6510980a24422885c21900a206dc0fe510983fa0064044510780a2086c0ff5105801e0014000806906c61b6c3a7c7ed0e9d440e353867321f144062048088a1ff1fc435950fd896212cc30b90fb8b121aca87cc5f506321b2287bc305060e022287ac6a30cd60c4436050f380fa128a878c75d0b321b543e450ef853e0bec0f482e0a1db437428750eb90021e7220ec6d31005105e20b808108390f1e1fb8399078d431e86384cca1b314dc32a85c521b143a623f850ea1cf14ec2a750e58d0a1902871c6a9074a132a870c6a30bca0e7435c861d095d437e1c98694a1bb432c3ce50db8ca2172435650d9839a152a86bc3f70a1d4356351878b0f1a1b6436987f110061aac2c286b8a1a7166440190d18fea1f12867c6a5084e136425750cd866e0e2c32c8358a19720043ff50c98daa2022863c431086600c2862c53d0be607dc2b650c386760dca860c67f0d9d42fe1cc836107d5) (ReplayFast.packedGroup 6 0x113477652978ba20d4c87352958f26188a937c34524dd4a4e04e80bea5231b4c3f2528f81fe4a360a28120a51702ec03e80c31cd94a260d990f6a50f191c2b8868ca50b135423f919f8fce467a941c6510d5d1ee61ce84290f661ee48ad91a50efe12dc1f9819308a94a061398275045e07f293fc4290902433c93ec44f24f71dec3c7527984161b7a93bc09d018949d692e8760a4e73f747e886891f4549c6371872d0509151e2e18546a4df135c91187bea4db200c935d15b0f7d44ae89590bca4d3172435947e7a2b61b4c3f3526789361a72932c09d231d498e04e80c0a4c317d492fc6730d8d497636986b2a4b319b492c8804a4b70a341448088a4b31dec227925788fa1a7292ac5f522dd494e2699234a4a30c64927c5f50d994936270924b8b8e1aca8e3c64f238d492633e90f88fab0fdc3ea52478c8a49162e384db246e490e89786b2a483038c0615231873a48c4867523f8eca1e4291ec48509a2143a91dc1890a2548e636a850ea1d3137c87452378852136c91ac39b095d48ce27384c4a4631e443b283eea45f13a4262522d9ef6061c79f522b9c42063c6fd5229843e076a913c427244b0e74257522388821dcc3c75221805a048290fc0ff0241487632286aca4371924242868aa4331b8c39682868d57171c27086aaa41f11cc238842f02414726278842b0989471e26f86ae8a8f0d142a351bf8aa646a610f81d2a33b11347a051918ec61dec227516781c2030a8a3c2290f8d44e680e8559213544ae8358689216944a619b836ea1f71e4c25750c78ae21a2a861c4810d151efe1cd87bea17f012c8e34edf8bd244e2250c6a109412006026920e8c5f14e431747ef8d4247223f6c413237d1fa676f91a88fcf1a8487d47e18d52431a3efc30d2255153e29d854e8fbb19b48c847d780a6430a3eac5e1217d1d9e29c87668fa71a9c8b3425d80a209723e6c6a523391f2602791288f471a8c3d147bf8d4a451a2a3c5370a8d043e01a810e8ab714e42ad41cf806e073a1a4c03906910d1e01c8346869700e41a540ad806602b2057c033015d02c601980b08237011c08d40bd808a02f20f2c04903c9078e02481e2822700d4089434d80720d32088c03502210d96025836486cf012c1b3436380960d8a35ec6a30d79157629c855c8f6320043e447a590021ec23bbc8010eed1d2e3e6874a8ddb1f34376476d8f9a1efa395c7cd0e551d4e3e6876c8e931f343a947458fc21d2237bc7e10ded1ce63a287388e371d1438d47078e8a1c1a3bfc7a50efd1d763d2875c8e0b1e9438247c78faa1f1a3e0c7d50fa51ea63f487e68e631fa439847738fd21dca3a6c7e90f511d0e3a1874c8f131d0c3c4476f8e861dba3abc7430ead1e6e3cd87c08e5b1e6c39647138f361c4a3a3c7ef0e8d004e3f680128c471f7c31147cb8fba188a3e4c7d70c4516663e585988dcb1f242cc40698dca01a2371c6e300d11b7636e80688db71b6c03451758d4645d2359c6a10d651ac635086b089671a9425944b78d4a12da257c6a5095d12c635284b0896b1a9425a45498a6e15222a5c5370a950cee029833aa40301349005137809e44da8f5c6a723d5476635391d8a31f01348c751d78a7a475a8f3c5cf23cd46ae02991aaa2e71a9c8b9517d8d4e45f28b7c6a722dd448e10c9122a24f014489351658a764592892c03d22494476029911ca2e3013c8b852178bca453a88cc6a9223143e635390f883f301440fc41fb80a207ea0fec05103f90806028820086df014c1b7437380a60dca1b6c05306d90dae029836a86e3014c1b846cb8d4e1b2a364c6a70d911b3635386cc8d8f1a9c36346cf8d4e1b3a860c6a7218107fe02881fe89931aa426444c78d52131a266c6a90999131635484c489971aa426541c18a82070219fc53f067d031602680c48adb14f42b64123809e048a092c04f024904a60278128824f013c09340c3809a030a05fc04d017d030602680c0816f00ec05b4115807a0452090c04f0241154629d85508aab14ec2aa456b8a7a15aa2b4c53d0ad1159e29e85668acb14f42b241d3807e074a0edc03f03b5075e01f81d683b300fc0ec435780820d5a1aac04106a90d6e020835a86b301041ac435d80820d7286dc6a121b5154e29d85528aaf14ec2ab5205809a48128ffc6a123fd309e3508c269e9300fc7a452158b9a472a8cac6a92329458e0289162a19b010486647c58f8a1662909c36121451b4605d83611cb1004e3688012a38f0de48e35211831238ea907c0bf013e483605085b4a41739bc0c48f7ca41307842b99022a40f411c82086892051029e3208109014d4326216842f0061029e2d785ad014e45423b3c5df0ab91b0635185e507de1b048648766a40b038c900433b86760db2901c6290c621a52900c0a10181478e29e81f723c547fe3528b3aa257179c05d90f52256095a8fec6590d2947ee2e281cd0475309e35286a3184d437e0298472a02b0e641fb83ee86073934125901286030c0c1804fb7a02a425a2a7c65921be153a34fcfb70a8a3dfa34ec69d0c4a1a7a3fac49d0fe90c061808088a3f33e0474382ab1f3d3d26038802103ad3b7e027805105d1385670a8edf03263d228fbcf4f1dce064c70d406ba39e01aa8fad0cb0f4d466e29c85e30cde47d2035c8730082472c471806b102a20f42d391eb23360c4c47f519b807e)) (q (ReplayFast.packedGroup 6 0xdcaa0dd41d2836507e0a2869ca83b0b741688698a8370494015869d283308740fe54178ac61a52892c141224950560db81d2a82707542b354118c0a180c2da540f874a139c264530da61a2012a06c60f06621a72a05c12108e55026335912ca80f0e9426254058056075a8cfc4d5090a467aa01c7e30d1d5006a00869d093a127c308d1ad0c1f18442cd860ea803105428e841327ff43dc34e53fd8b9e103430347dd8a721f729fdc6b3225e48929fcc78b244943ae875923ca7ef1acc948868aa7eb0a6c33887b0a7e70fec1ce85db0b76135435987f90fe21fec3b291770daa0fbc91d84b2a7e3156c345835f08fa11c2367c4f70d9d4a762ed85390ae64a729f7c145024d1e963d287f0a7db1fe43e085fc971f1b7c5c753eb8e4a45d2951d095254642d29f4c8050f521a2a9f3d0cb232d44662789118a7cb07ec170523389e248ca393c0d3050602b43138726a7c71a2c94d855aa7c31a042b253df8bd6181a9eec5ed22dd1eb63d587908ebb1d743d653db89e61b1a9ecc29b0f614f5e26a92250f261fec35853d586c218ba9e9c1b703f14f4632886ac9403452435c49f98ab242ea4f8c42b25cd27be8a485fc8f77137c35a4739a33607843dd8739059127b64f789f913da13544f849f989a2137c4fc49ef93de27dc26c8a00a79f04949e6c103020219029e5c5f304dd4e860a393a087cf166c2d483e087bf0f9c2d083dea793043c17993c78e821bea37ec377066a044437e8346a78b001405753c3828a08741688308a78300cc06a86da8e071d5c3814f298096011c79453bf8be21b3a9dec50d21694eee03e84a8a27344e485b43d587aa10829dcc0e7083d1d0e2cd85a907c51bf63a186fca76f17ec85e53b5810e01fc20f53b38ade0d228a6c5bb22994ec61be86dea75f0ad408c936f1e6d4eb634185f303ee159a173c3cd07ae16d216fc2e70c6a0b7a9d5c029016d1f2e3db87caa75303749c853a7820a19029d2c0f102214e8e29184a2a743117c09142d385a60b2c320539f88d60daa9cec6f502214e6e00680ae817b023405e5399812a037406042e58c7a18c41725397843e075a8a6d14d0d654e5611081d6a72719e41705391812a02da9c7d38f17d613545ef538f89be136460b538d885611d2616cc2d08fe2fd2545c6530caa191c545538b8cca198c5695389819a032c7c9538781b2033c7075385870a356a685cd4b1a1615646b25383887604429c0c2cf024d1e6e371879b0b054dfe214842517cd4df62e4864f0d5944a61c59128a6f71ea44025379a1ce4a5c8945377808200ec1f053758d7e437428947df83c21f7a9b9c35f08a94dc639286b0a6df050c093536d81be030a380c10f0dea1c029b5c5e722594da60c98e12a6cf0a6c987535788fe4d5c25253658c8a1aba9b1c42526394d863279268a6bf11fc28853358b864cd29aec65f0d794d6e0fb82e8a6b303fc09153578a221ddc3ce535585360b1a9a9c22926154d4640487fb269f1afc35e85850c261aca9a6c119058d4d2e58483f715e94d2632f9330a68f4d0c5595345839a19542a4534386221e8a9a0c3130d794cfe18985e70d7d1f4e33f85f50fa54cf633087daa6770a7c0fd40b181a202c299cc1cd055d279e2e389e6940717042e48a02a66f109c2585335868a152a999c39d0bd20fca36bc0bb0732095c36b8598a6631acc39286bca65f04640938f3ea65b1a0432051658cb24592995c595095d4ca63289268a64f171c5ca53258ce61b2a991c09500614bbe2fa92eea57b196495e532185361944987531f8bca43d298ec1192637120422853198b8e490a98bc66f0ce2302a98ac14102414c4e335878f0f261f6c404858d21e9279e2e489e6a62319ac965530f8a7219bc3ed51478bd2451a986c7a90d1d4c2e05d85e904a93c4e0c3818b1e25161e2c386b2a6131ec43f85015817617a480a5307823219c4252c42509494c16322924ca60704648c24bd58852109c5ea5301823219c48c252ff873a02ec2f483eea5fb051c09352fb861a28b297cc21d03fd4bde2c686b8a5eb01f421052f38c9e1aba978c14302414bbe18c86cea5d317948ba83f725d24052976c07d09554bae2e88358a5d3064428952e7874a13ac26552e58ee61ea43ed8443054e1a3a971c387042e46de8db84028fff197c32287fea5c3497440152df8b82193435952dd813e0312965c427259548ce1d29232a5b713a429751658cea459296cc64f0cd211fc96bd2d10a214b56320833986720d5286ac67b0be21b1a3ffd0d5095e16242c887ff0d654b4e32b87daa597193c26c87e721aa12bc40192caa1ff43fc22852d18f3e1e7436990cb259f1acc2c286b8a59b432c25792cb8b221ae2964c3450ca6109422087710eee113c963c35f0ac94aee96286b8a2cb15942b5859b0be6459495d81f8a58b1c9435652c38be61592960c1bb03a54afe0718272a57b19d434a869708fa0c14227835f0aca15ac2cd9127257706dc2a852b9866e0daa95bc4e1249a0fdc95ad2390ff51dd62e1847f0ca6109426e834508820f143ad8774a56702ec72046238efe188a958c5f10cf60e3c2b252af835a14d2956c1871e354aae090802501894aa60b880eca54f3f347e383e91c414a967208e6f0d123992951c43d1d754a868ad84aea53f0d1c3a18068a53b1f74345929b8f4a1f8a94ccfd11f8e) (ReplayFast.packedGroup 6 0x52408a47dd8bc21f729e9c5cd27bd4e7e1c6939e817b032405e5389819e4e229c3c0db270d4e060a2938093cf16ec4f34a038b76280a3b3c6670ecd097610d825c843308649e942d7808a0b5a2b1c38b0ac553761c9911ea77f19ec9df5123871a0cea2d3c59f0b4d06de0db9122a23b0e2c88e54db8cf61592a6cc53921a645aa71ec18d1c794b869709408a9af4b14a0451c182724702a6ac67322f9534e1d284eb0991534632c91cca99f1a0c2b654cd817617a4189912d100e1c843b282570b2e0fca8c6d0c503ee4632a65c633099546c611191b0a99317cc2b453aba7560d5a399c7d90e660b12a63c35528f20d62a62c395094d530e1c68370a9831a2417b54bf8d0215aaa5ec04702661b7aa5dc6590aa152e61188269241952de028803103ea0482a5ac0e324c54e0e079813927050d1e09f86890921002e01c87450dbe002c1a354b381c24a4a374c6e9034d52c6395870ca95f19dc23d547d81ce51f2a56c0a5014616d2a55c0e9084152a62e785b4878b171c1cd84db0789529e33e91d89003096c0708800a94b0e641e254a3a2961802a50c62b0c661a62a4fc38d06d94eee35385f50d8e18c42da427581024eea136c2750b5609b2a4ec5dd04a9526e26484cb08561402a48d2eb07c50676a48819ca933460486e8514a92f037c9315495a8764d642655493885613dc26254918e0a2022a47c3fb2915523631682e2a91702ec72f529d8cda120494e53d18b764f42a44c6452575521e2f585648c5f0d842b7862ea90b0e4c1ee53a5825a4e92a41c145059e0482a40c62728b951fe2e68550a8fb0f4c05b53a7820e4e9aa3dc08d019202baa3cc5d10aa151de1c78088a8eb1a443499116a8e7012c5c754718bee105a9cec02d273951be04780d51836517aa36c025018151ae07180c0a73b117c1b5470382361c0c1b34783891e4e743c1546983fa449c2b25467871a0daaa32c33707160d52a31c393094551863e985f5234e5064137545f81aa0eec057545d811e02baa2dc0df018151662e6860885b74f3409142d585aa0b6c3205457871e0daaa2ac0f70245514e33f86caa8a30e5429484a8a763012c9d8544f802e007c044544d83760a8a9e3c015003a0222089d3c70225512e1df80ae90cb0e5443254498fb21ecc2af544780960cd494f40998132026c2da544588ba2dd2a21c395028e11742515391806a069c384870b0dea1b7c003811097130864a0a4b7f80fe021c05b802906a91b8601a86e096eb051c9ac43d787ae4e423a8c7470ea1098e1318b7f1712137c2708b7284c72dd45bf425b84b6098c2da43cd887e1bf2120c0e7079a026c05b42398472162c1205441828e1174091543f80920df42ac86e303cb1c4c0f2543d81e604e421d91c182224704246543b88ca040c09150f381fe44da3a4c37106e6020401480be86c7020487940038e9246240018362a873107c20c94378b9e0f9295cc38b257150d612f81fb004e02faa19c44d197150c604e9150a85f33142868cc2a7f3109c9fc542d8a1a34d2646cc8d02723362a15c57317e12fe63e08790974b14f4a158bf9068a2e945d1c56f174550ae2bc857117420d145fb51dba842476c67c5429827a04d464c409581ba0252a13c0d1011e02b2a12c53b0a824e5aa11c14b09555086108820b19c9507606880d918c534861ec835a9a1f356c2868d64812b025405f4cfd99fa34841038d0e99fb08541058cfc9ac735642868d62a83732642868c9697f314ec29e8bff16f32fd42b78bf896ef2df45bc857116ed30c629d8541272930a6a0d8c290af230c2a0dc5710ae630aa669c54519a532b602580471959486606b9218a82f18c431d853d0a7e0db423b54139aea35a43448d38a7874f0c286850b1ac14f0e6ab85091aa912c621484b0a23f14ec29f8358a21735a46ae850d19c132261e789b787220d5a4c9c2bd194525860fe826e87ab039c1ea49559a9e358c2268cb4929703ac20f489182ba056c01848898bb2197c896487f820a057a16bc04705ae37ea2a6d11f091911be2cd85a304e50b760a3845f02490b5e0248e2f08de0b4472082d7009639648928de50a9a39940a3845f071e129c86686591ca6075416e8e6e8a9b44946f280491c5e11bc1688e4105ae012c72c887f087a394c1c5854c90ff0124717887f0556389c0ea86591cde1a244aa454da24a379416b804b1cb2433419b854d1cdd219607484188ac70cdc1ac446f80963964432846f010a049a237c46f1cca012c72c8e6f0ac604940a081451bca390434e868912aa10f495c8e528ac70b5c0258e59005a03dc1b78de50ac6153616b80491c5e4f0c720868912aa224421e82ab1ca6389c2a683588ac7012c72c80491c5e158431290cd0cb2504c7298e27087a15144a5446f809639640248e2f1cde0b5c0a3838f024a129c07b90cd0d2619646f28e531c82075416ece270556151444442d7809238bc0258e591912321c16b814708be0e3c25382dd024a00b49e6856306dd0b7616e82d10d2d119e233846f0c810b5e16b804b1cb221962358e6c85af39940248e2f0096396416b8563282e39bc4b082d905a207dc72691a71c821a244328313136d25866438c89067b4f3409442d79cca0124717804b1cb2322464391291ca6506c16b910b1c4e1554737854512962584240899285af0b7416b8641067a))) (q (q (ReplayFast.packedGroup 6 0x1a1c23c95bb16492a4e3248b4716622d0c26c85bb15261aca94dc39925354a1e2b9855aa2ff197c8c0514f8bb2453a8abc28f22fd15262f39156854b15c494382a50a9157463ed878f095d573e3b2860d07ea4bfaae6c5e907321f0aae5c2eb2b93068419955c785fa06a4199555b873a556aae2c4fb0d95570e147826c838b07145a355c189d6501aadfc5e7291156f60f882e0ab771204840448786a20cfa178c649090e0bc434754f3a9e253cc262554782ba0eac266550d960627de2f286b8838b071432f8a731606179435c88030da6436c4eb41c5838a2d2246cc5392a8d157e2b89344889f177c2af41c5862e0712129c3a5292507164fb958f168e19fc8ec82b50fa62d0c2dd88d913ae29cc5818a27164a08a486d85db04fa02ec21284810cc61fe43fb87190e421f043bd87a92a1a08ec12986010bfe4c6c227951501aa0714098943ea4ff0d8493f55b9a2ee479260bd12f2acd27de18b89f72b6e19fc8d391ff0c922d1c5a185bb1662109c26c86b3182e1fdc17582e1053243245a04c178b76192435987f70fe21ea48bb9551182e489c5e049f7ab6e07748d389f6a86b086ca1a4a938fe245dcac349f78c922d1c4fb84d9168616ec35987f90f6e15745a049f793ee56e454987a521b556e660c855d182d56de33f831723b12e5e5cb8bc507f230d2adac4e32495550614f9540ab6720143d155b1a92616a4ac555af8b525362ad6c4f727b956ae24090b4ab5313140b984cca9b310ac27b84cc8d9f17d433e86ce9f1f177ca6c4e319f1e3bec0c68e30a2af455c3df55a79d7242cc21e9092a0cb1a1c224848108f24192995d15b265556968658888a3af1a0c8eb55a39fa23cdc0c38f74ab4317642dd92c4ab3f1074912559d8bb25222acdc17302de0f8aacccb31168e2d24acbc65f25955656315847aab2711d4239842d06d956461d284eb2925563e33e84f70d9556367e88e65031a3cdaac5c4f722dd562633f86c8ab0f2cc4a1cd1e51605398e05d8e62a6ef01ec020803b00ea50e49bb55859c8e3c540c68fa8aa4f0fec2ed9526a1d70fec8759582a7b319949ec558389a2489a2b2c5f10ac956061c9835ca1e343c4a52557f8cfa11c2937c42724dd51261b09448aafb0d14599557b88664b9aabcc425263555de2739575874a0f8a99ec5390bc20e743e3442f823e10bc08450c98a724cf2233c0532192119c084557388fa1102ab8c5ad0c8155be32786a1084a54daab6c3f50a5955ae24a8677271955a6042841aa357045c0ee82e884ef0a7c8d581f1037216a413b556789b24cdaab2c56f1e554d36338934caac719d42b255618ba252eaaafc3990f8d55760c98e66aab717a43e3555980a2014c2b64c458bae3112aabc08703f515762eb85730cc21572aaac0350072111aaa9c76b0e8a0d22aa8c5730cc21a32a82c5db0bfd1b963368539073a0d84a8286e4aa6f14e4a9b51dd805a00bc8ee554f87f25292aa6c7b70fb9552e29c85e10f8d55262158640aa8f17843e15545823a125c0a9554386a2439aaa0c2a10061430e32490c2aa7f4ae42b555158c925452a83c6492a0d54f61ac83deaa7707dc17050c38cc6430aa9cc35f07d954de33687daaa0f14e43309506aa6b17c433d8566aa1303e408a505587260d5225ac4d709693c2e1b087b90fb93a467858e9120a94306a84815e863717d418d90c0aa6707742b343b18762180298dc663263554c6016815eaa5f4e9c0af44698b9e11a2a96cf951c6a063477f552b87320f22072c0e5016d54a62408c12a537172c3e3505381fe520a785d055087610fc8294e3d9c7a3e7a748ce9108723a5271ece3d1e1545162ed91449893078494d4c458ae617fa61fcc49187e15c46224c478af2311a74fc43f1d3d1cce29c866f03c21ccaa93c7c10c0112d6213839b096954962cd95238b520f72a90c39306b1547e2ee85feaa3b19d42b3551b830e3e52a8cc4e92231545e2a8855507160cdc2e88354aa2b198c240868eaa27052c08a5511843a07ea9e5c14702454d6e0fb93caa0c31a0c9ad5055a0c23a5c21e905484ef09bc8c78276a227444c89b847aaa1f07c4136529b8cc2175c2b9855d25361a32a86c5bf0479542e2f083610f72157aa84c0290869541e35284270fb14a76324929caa0b1dfc22a55038f6e157a950d14f08524a8440155018f861f3a128c1e1058a0944a7fc7210e6d53f62f98566a9f713d492a51ab845e07c40e04fbba3563eec26554f98b8219342a454f789d253d6a788891098e132421994f3875600c2a78c43107521312a77c53d129e4542880c40f220153b633986c8a9d71ab43929342a9d3436c392933e833b179c05d819d225948ce2159232a9cf166c31286c8a9cb08a413e90db23f61ff638d87fca58b4b1489651bd882646f2a15c5792855538e17686650d191b5e2f486d6a89314e4a245391826a4e42a6cc6a329b14b862dd92e0a9af16eca6b478382721e0aa23c377288d50fe105943e8007012c00153c9826e4f2293fc66324fd4c76338931ca6271a8c9895131809a44c2a60c13f2981522632f94888e7319bc39c53798ba24de29b1c67126c549be329926ea9b717c4a6d434787120d1aa1ac0e12869538609a81108fcf13643f352878cc24a1aa6fc393094d51460a7945087af03741eb545582825152a21c51d288521962948864a7bf) (ReplayFast.packedGroup 6 0x4cbe0c88e68a51710cc5a0928b16314b5e58c84331682137c289879f25171b4c8e349db89be193c242865f25ad10ce2198b5725162c9c58c8b07242e200c369937d13b545e62dd92ba88674a2c593847115e64cbc59a962509e610ccb32812922f22ac2997cb1925162c9c212847115e6193c26c8b0727f616dc2dd8b51081a17b4303528b88e22bcc58c864f2466593c59a842725162d5c9ee8b0716a2592c9fd528b88e22bcc9198b3516324b2cb2b866b16a62ac4474c4950d9f0bfc34e4471963256d43f8917708e2594459a44718d9e4a2c58c95b50ff21d943f890cb160e13c421583af163223a45ab89f70cba197c5a984952ad611c48929465254523a61cc84f108564f74ac594fb2c5a2d442ea8a2b11d20fe405d95392afd4a2e3678b192b6a1fc48658b27160e485c5ab84f324a25994515928b265d47561c7836e8d9f2c64ada87fb0daa2d043678b2723aa2c1a367cb41163256d43fd86d50fe2432c3fc876509c62c1c80a92e914562d5c18c86ceacf319dc34d53518bca4aea4f7c5d913de4602929d2710426085434651a389a61e349a886bd0f261874929454f8b9a51648fe854f0c0e468c34b56778fe6144ab3ac18f0232420c18b8ab0ace70094091567181fe59be04e815eacdb49a44ed566b831a0fc2b34c3e91e65599e2e489daaccb0c5ca29532f964e4cbc55856639cda063479f51d587ee4752b30c3632c51597e5a883fb160d59761fd85bb0a1e1fcc359565b85fe596633c8698acaf109cb2787feacab197c35c56538536195c3ec54d989d62cd292ac6bf0fce200a474cb19092a2d4c92a93dd16ae197c4748af324662cd49658b5491d349542918525092a2d4c249849708fa2c649ee88e8a4ab12545a98b190a46149428b8493092e11f42768af316a2133c2de864916aa1acc3f891772ca22cd492a88e991d22d5a92ac67d0d8e495458385a9145602ec1fc94d924ee397ab28d1e5160d23a632f864911ce23a45aa95b50fee1fc43d490cb0d1e0bac3088b5111120c2c189833324b628aab27c4e309b22bcc9198b34ac9b11f428a564b8b762d52b08c4952c2159262e78af8abbb19242dd84d92bba430ab23c76507e5591609381210cee4f3222cc69308b21902b21d0411d1e10f481a5641884e1102b1fc483256d577e99481cd2bbe1fdab1ec429244958eea7c91c525bd589e2e79626ac7303c4370563787361f1a2afc5c50abd550e2e8954288d31aa423454c1842e5302b1ac6692bf94dde8f39376a6371aa498d53358ca64cd2227c667089d56d632795b4aad713c4ab545478ca6151a9a2c5c526894b9632592e4ac67173c3044a3b949e29741b08a3aac37170cb0d563189e6166c2d0962fa7b618cc262562389e613a40d796232c5b562c2d491c8ac5716a42625629872a1062b13c40d0c19589627995c0ac4714c4af991a5810a4692b10c0bb1cd1545e10c9516ac3f176c5e8561dab1616a42749492ac370d14a5256198ff21d6ca52561788723aa2976c08125d943c61cc90f0a94b0fdca52561589ba2eb2b09c7c10e45469603e841a8e47176c1fd85fc8acb17c42b3856503ba0d7c12b83f1234a1c8a9eec4f527b945162de9144ac2314cc33e8473071a564ab07c3890a990d5e19b8356ac1b120c5ec560b87f61802b04c3fd0b7a1802b03c5d90bf95816968850eaabf171caaf55238b520f92a71c64b29c54ff62e7840d0726548c9fe526da4da44b2acfd59f2bf9580e241850eac0317bc13855ff87f6143aafec5e5225957ee0a58184abe3179caf855f9abe6054429755f78b4216a430454fd8d0253f2afac07f00fa0c22af9c52f298a14c2af8c5e5147557be206860e8ad317ac2b455ed89da57ae2068530a0cb0c44832556d8d1617f423e956ca6a709f49a9515981660e9c1f142bf8ba2456415f80308283050409242bf86a20f720e2c1c5057e2abaaf4c42b2b81579e05d9332a6ab0bb49aa55afab5e562a935d30324d61de298dc53d26354f862f993e0abcb49dc73484bd1cd9578e2f593e0a60719942409302a5670bb495955e1874a13aca4d5599803e5662aead23724f64c0aac3c5eb28b10afe15f8b470c922cc426c95870f261fec93489d6ab6716a413842bf857e2d1a832d3630ef656ca15fd065057e0c2c3248321063e57545a483191686275c5138a7304fa0bb481455d59686535e2ec94d6aa6717c433d9532aaf704a48b8957aa0cb0afc18f86650c9257545928a7305da4192aefc731055d5756aea8aef2b6a1fc4865950d2b5a2d229bbc5cf26ed575627583a50616524c5a487a310061b4c4eb90db14e556ee2cd95baaba716ec35955bb8e860f941c8841eab3301bc08a5439861a14e4aea532d80fa0a5a984c53726124b7a98ec2371ba531261768c48a63710ac99652c7900a44b293fc3f916052a4e1cc92c707d51dde1ce927e857f56640e28b47155e1a84add87771662109c54995d3294e0afc592931b0ef2456ca1c4a93ab762a4c3bbc1c5155e563c5928425263a1ddc3f1951505da29caa81d5030ef9576e1888aaeab772d240e28aaf06225666add95992b1e576aaeed25d0fc9576e5a48b4713ae17240e28aaf0cca192458185e525891f7e11487deabb34e64a5a83e2abaf176497055d583c21b5aae9c427168e19248d38b4121921e3ca1c5599952656eca539598ab77)) (q (ReplayFast.packedGroup 6 0x235c5aa842b08f619dc2554b558a0a2396037807309451f3633e842b2d61108e46484d50a0a15a4029847d073a108c28783fb11da1f3448185e52542234caf184330cce4b2c46647cd80de01cca6a84aa88470e74029804f0f3e1e748ad90cb244a1f34870842311a6240c33e847a8ad3232447d85690c9e23322b4cdbb0ad2205e46f87eb89be23322b4c47d1b76237c95b87eb0a8601bc029805100e6205c3f887fb21961b54288850f01b20fec4768569094623342198b55232e235c27b8902902f49a440b47eb91f62394326805300a211f43f58903218e3984479865f2c4220143d4868b0ae248e6a5f84329cc301b46dd80731cc2107c472805123da4e7421950c79b7614023f5c8e50b8219340368dbb00e6398420f83f500a6013479784330fd619cc86388d306c2396405d8c17107d431e27b88cd26be235a3f5cf2f086619346dd88df00de01cc23e88f3095219842b884f70d16235c3f584d524713986472847d11f6193473088f32c261fdc3f887a9219658844818f2f0866198486356218bca5952b09d1ef11c9398647288fb1cc201448f68433273a19346dd88df08fa4adc8c188c0a73b17046dd88df1206465c40186d30f762332730c8e511f636ec46f805300a223b47308903273a10cc33a856aa73b17048cb856f2c26201a730cdbb11be23b41fd88e51e5e10cc2b790ae9b7723246dd88d709e613c448185e511a619a447d8e61102d3f260e994ba9cc31724466864f257536ee7308dba9f8301bc03984a69e5f17c433d95589cc3233426c88fa9cab482c7ee4dbb9192147428b8f2f0a3e014c028801f003a013423e8fc11caa39840c38e0902be13c4469811906c222742198dbb299d3f060c68fc107d23f22797c053009a013c7938f2f1b830fa46fb4dbb809a17ccb10883e85bb0e3c9ce82dc9b5f36bc6e08dbb059a08740fc56b1809e014c23d51138c6a444ab57c685053e1902878c65921e10676189819cad5b113479f531581ee4c52a3bc05328ed586e26e961aa9ff464ca7f8256a27f17a40f0913ead5705149ac53d78d4a4f5c30f955aad53172496256a789b6492ab52c669257548fe27994f68ea31d441b343f3873a58f491f83f29c93062472456a3a6de0ccab50c38d06dd5a7e18c91aead3b19a489655498cda5522ab8c6a92ae21332969c42725a55a6e13e9144ad3302cc1f25697ab6a471499a56958ff21eac9a25693a34e07eab48c5bb0d5955262f0913eaa2f0e7425953e38d525522878c67b0be2536ca8b85668e2313cc36542838a6e43c20e7ce411e1e06347d14009841a0a0c39487110dbe00240e751838bda460a383cafd2c7a2c4225bc707096d1e5633183610bc24f8a383c7950e0e067a5f9c0bb17e6489ab25c5372c955a1eb4383dcad1f17049af53f18cc24fc2b46c5cf081a5a2e1d284e707b95a2611b9218ad0f060c1f056858fe245dcac18bccad0740d42a28fea9cc3386c28f8e60a39313a48e4568186160b8a948d291243959fe18b91a6acfb136496f53e38ae24f8ab3dc30f2bad59d618792c4acdb08fc069823aa9f3083ca7c5667acce144c06b80d10479599e06d80d50479597e85685291fb54b368bb92ccacaf560c20ec41d13ed594655284e31551593e24281c4ac9717148a3562d864a183aa66c1dd299955fe57a92331651461e2f285e7143d0bce09d81a7230e0bcaa66c35f299928e62f38a38aad71c9435f55538b821eea8d5d1ab08a943c61a285c309ba43c2a9dc4252a755536403933e888f109c1a284d7088d1c06078812d0e0154ee23f8440a1e30fdc8785503aa061152a9cc4e929b306bc2984c1188fe3042a4ec66925955196335959ea857176435f53f7845209f4a4e535f884e13649fd52d789d613ea945c3fb0f761fcc8744f0b8cda3c2a593cb270f7d4a16075841aa4df55343c84c418bde11a260bc31923b12ffe2dd87ba8d5f1fcc35744b5896a44bcada4bf78c5a1894a9d4bf38f221d949994b79982e1eea5abc1e1061a404a5aac4270fee1fc43b9917708824894867837f08060e7caa94b538bda4f6a5a0c725238d2cd633085bb0ae64fda3d2c5bb0aba1e943594b27a47e4bfa58cc39512952c1e1888ab495e72fcc5ff857117ed2ac6a158b78945715cc2b78c408eeb2d349378af888e31964238454f87ee0e643ba44718bda19cc2a7443388662d52228c7bf0f5a4cd2219cb1908662d0426f864f25ae1144238830b14562d5c59a928b164d28ae2388451163210cc5a084df13b60c445a98ab105fe471c3fd86d524ae1442238c45125ae10cc5a08b19145611c459a8b57238e1fc48659175160d11c658c84331682137c841847115e62c9c94294d8966b529cb2f4a2ba5ae10cc5a08a2b16ae2c1c1fd8b510bda4d7c593958b28ca2cd29afc451163210cc5a084df0c9e4a2e9af879f0da659b2515cb1908662d048e387f1219628aa228d2d7163210cc5a084df08e22bcc945850d0ef2200ca9c83a509d642cc85c956b210628ac5ab9493062e2c9c55884252cea19c42284a2ba6864cfc5588315145555ae0c5818f1ef2511479d5539966a2c1ca32cb19084e10cc5a084df0c9e599c9fd52d7963210cc5a091c70fe245dc96b8b352b062c1a96bcb1908662d0496b928b0f3e43a4593880309be11c457983a509d610aca4990ab25ce2c1c5ab94b522ea) (ReplayFast.packedGroup 6 0x61c65f818d031e31dc2478d00981b5bd461891da87b3043c0068c3107b1123e07096e887b35afc8ed8d45059a0b4469f818f1971043e6b48d4718523224b5f81a12216043a1add4810db9043e6a3853b0a7e5c046a38c2919125afc29d853f021e3484a0e410f9852351c6449385001a123ca17835b0f125afc09e82eb07b2043c6068c6b0dba01a4313876f28ba3174649816d198131766448c5d02da332262ecc971916101c1f485fb18da4994647410f821e351a1eccc291a8e32249c2800d285e1e24b5f813d006a1b7c38581a72d7d0d6e3c496bf027a0bac6a38c89008214ec29f911f06b601cc1ec941d181a1b7403486270ede10046a48c6328ba330c057947b220a31fc2269431195d303601b80332e151e2668296f51959123e6a3853d223a5afc6a38c291912356c06c813d270a14ec29f8d510096123c63480330dba189c88f835b01020ebc057947b01160304642448f9a8e30a4087c53b0a7e3482006cd47185214ec29f810f001a123c6908c688dc303cc370448f9a8e30a4087800d0c6218a434d96bf191214ec29f835b07b231946318c5d0d1214342768b44821f14ec2a08203021e085c10881d719d1043e101853b0a8234dc10780a983ae33e2006c10f2d7e5c0c6a38c2919124e1400696bf01a200cc6a3853b0ac651cc6a8400d9a8e30a4644800d021e5afc06880332e064e14a1694731a5d003608796bf01a200cc31886290d365c0c6a38c290a7614fc00680a919320d6c2b183af1a964ec43758cc481531a245a28d470a7614fc276835a801b043cb5f80a90c6218a434d97031a8e30a46449385285a00343449291168900360068d4a821f5afcb818d47185232249c2853b1a1e33cca0d848f1a6a00342b18d4a801b085cb5f80d10066351c02593b10dd600cc36e86f50a76150429f911f06b6021c1d780af001a043c0eb96c8891f5afc6a38c291912343c679941b1ac6141406880330c6218a434d9703270a010431d853d0a1a34cc3448217257e12f4a178d4900964ec403486eb0f12123c23f96f9223e31fc0398087286234ac23b8d091819123e247844909f550be6a3942d8a76158a95fd6bf1a8e30a464480d10a7a50bcb7d808f006614ec29f93b10dd65c040574cf3ad7e034401997031a8e30a4644853b0a7e0d6c2b183af02da50bc04780af0dd633cc9d88d4b0a1a3522679ccf3042e50b2662c0af28f6023c64096db198916be2d285af0a7a150410e81fb03fa444416680eb257d5c2e62b8c3118b933ce10b82111a6630c467957098a7614f42bc857313195bde025837b171d30a66a396f71851316e06b80d118b55c1e0c38c54ade711342a64d058096012468253c3ade63532614d6bf278606842d2859d0a6a480c5a28607185235d2b82c53b0a82075ab81c13d286704ec69a4beb97d615c45f44d2b8c6218f429e854103f607f413382e299ff3594a198d50995733fc6558d2aae030ebc1ad56ff8c7618f40b78108adfb356c1f48d50adf744746a456bf9a8e5afcb7b8d5cadf314ec29f843b06b6355c1d783d928f6318ab1cc12d2c715bde1c8911eadeb0b446a256bf99c25afc6a356f39ac2113465956bf87ea05e40be85ad0a76167429f96bead8735d4b618d5c9a070e3c68156f18c6218ec9c7c04f00a611da619d38f18662fec2688c20addf30a45a25323809a4c8ab76c39509515bae2198b2b06c22c2a614c53b0a7a30a2b6dc04d2db55a8629e853f2d41458e10d825f22c55ba61309292adcf02fc012812098f3032c06b8c78adcb0bfc6a256dd8ae215bc5ac4c71adba061c0c48c70adc708dc393514b8bfe452cb484cab858632aab70c6310c521a5ab6fc53d0a82086c0fe499393263342b6ecca3032631d2b6dc03d0a8214fc04e80f90061264e4c98ccc9a1334246a456d9adb233529c2d38507120e1c6aa5385a70a3592644c53b0a7e3222684cd5b0ab23422b6ccccd0ab2337ab6bd6d71ae9351629e8541283133be6a2854519dd5b5e68885591aa55b566ba8d470a8a33eab69cccb19bd5b0638d823e934316942ce89a0a52314ec29f911f06b613b4b604ca1a5221a32639cca118e6063465e51af862a46bab68c1eb0449340e29e853f08be0dba672cce50a8a340ab67c4df09c22e02b66c5c709c21ac2669c4bd09fd0b96318863d0a7a1504171825d05c9332e6698ccaad970aac9e456998b5a1674b4c51958a8214fc8ca56c9855633d2179c0d705e55b1e2eb85db17955b1667d8d25046e31aa8cac89123295b0e2fd8d248dcb10a437256c18b5a14ec2ce853f07225afe1f1835aa86303fca18475184360cca1a4c75106915af618a8332ad770a6c16256b9a5da5ade1ca841ead6b168c2d58608ad6713d4365565f872a46f425551b5872a46d2801d003208a08dc6eb56558b764572b09d19722aa113a7bfcf7f1f2a08dc6d255e39f0636a411b8f98a80f07145a254039fae42cc28690aa9ff740f47fd82371b9907d601781f506d94c76800931d20854e762858509214d4a8632f84d10c92593c9669402a1cb550487250c78ce64f6a730c4290ffd36ee2e386450ae64fb49254b35a152399c1f4909c8ad3191459a4423884615a4026805311922d5685690a107d239b2211c04d0ad2108c46f804f07ea598cb2f4423884623ea46bc42b280d108e282856900de014c02780730846)))) (q (q (q (ReplayFast.packedGroup 6 0x5a5c1a28c0903923aa482b93c90d3a03d4ab948139162204c604886e98b3193c9af487798b221dc32f88f098b3200c36995b5117e200c36992f3238e501c26791e690ef0dbc9a0883c905f197c9a046bb91d61aec40cc36f10791aee62c86bb10061b4cada8819105e01ac2e78876905f316440c86bb10061b4cada88090daa00ec0208877111e0e942e7968d07c24ddca03964f07ea474a40cc6bb10061b4c33582b500ee01e486d88190612316c41748198d76200c36995b521b601ac2e7881898b720143d4864f007a0104176868f08fa593c2748e9098b34c4446a48b5853622d262bc4d90c9e171c92187be98ab460439295d2989f176418892e098130d1427189b2970b19642aa45578cb2155a1b7c81506de23dc465864f0b921ab43f890cb2686465c44d8adfa75a10ca56ece871d5e14347594557807e01042e8855695a317642ff49b3a652471486c4993808e58e24c5c64d249925b62ec917892ab10f484842af85da0a6c1574949ac421c949824933839a58ea48cd0d721ba5882489c5731315239e32282ab194122d629b913c8c4710a43119300905b16ec358482983263ba23c0cf4726d23b721b7c36f220623fa3aac64f0e0716ec9af469f8b764a2a2b0c69f1fa90dbe1b788fe87b704ec74a43d78cfa4e321b7c8cb06de23c21e8c4f324a10dbe1b787d300ee01ec0e294fb094e01dc00b8125007a010444d88d10cca120408c8e771e3e10fc79a84ed09d222fc47b95d511a90dbe03b807b0a0a12ac1b783d100f6006c224836b090a231418c91a711ce0d8484d43d1a49223421b7c7d3116a01dc03a8017003601e403d831921f2469c33e9109134e0dbc092896d08fe24cc1b090171e4a0b0c83a438b86c244d21abc55512910bce29b87c30e2a47ea132c2ff0665079602480451dea37e413283db07ae36441ab85cf0ba207547778f3d03ca3c0411b882d10520bcc2a28f3107a23c821abc2651e520e2c2e6856106ae3cc40248ef504ca0e2c2e681d51dde0f5c6c883bb1226151479e435780923bd4132838b0b9a075477783d71b223ca41c6860506ae3c0479e8f21046e1514414438b808a37e4794838b1e62038c88a438b87ae36447948f3d05e624641c583d71b223ca448c83bb1e420cdc1aa43db87b60f5c6c843db8e0601146fc80491dea097c780823717123bba1ebc0451bf2099402a805b00b24ea41eb818302f205fc1ed8f311e723ba473c8f210a1610fc9c8438b871a0e2c79883bb1e411c0e0228df900923bd412f8f010486001402c8727273236422b0cf21091b0e2c1ab4265808a37e40248ef51e5232dc65a848d010203840718f310ac2099413382691e2e16d419d8f3d0c164eb49df82f315660c444d94561808a37e424680e31e6203746c880e11e0201fc0248ef51e521c0c0ff82190ac23bbc79e860b046e0bcc4164703808a37e4246807f0102012477a8f29196e1c0c02292dd1bf11c0e0fa81fb1f8a028605080c4891b01146fc80491dea3ca465b848d0e050bce17985fb1e011c0e05f8029004e027c0508fc52aae0db2246c0451bf2012477a8cb7196a52e406042f38bee012477a80451bf20b9612f81e58436038414b406784260bca032c4df2cb9018e18b96b2802300440bf801100c605bc0bc8c0d18e232f2031c0112dfe00ec2a0853f264500466068c6b01a612343c089552d42004468a8ccf1952346c226817d001a0d042d6859d07ca315c68e40118f0212344aa96a1181a00341a0853b0a7a0b9400882b52dbe0cc46518cd919be5b6466a844d18125094665401185ca31ac0648c0d0022458c1988c7480230b943c0848d12aa5a84606806300ce019400689930662336466696d919aa0cd422683670e061d5400881e493270b94606833119450b963c0848d181a264c17296df0c6218a434d89552d425094a09853b0a7a2b7456f8ad118b633fa4c9c2e52dbe264c5c28cbb057a34425c2c2e52dbe0ca465549558c6218ec62a84768f031e04635448d98d603546ae848d018e0e544aa841f0b4a16743044955865e3034670448d98d6303424687810a52147466d478181aa3572246cc6b01aa18c431d848d08ee30a46ae448d98d6034c0648c0d001a313c62c8781170a123465185210a4e255462b8cb2970b003429e8cd91902346c290852722c625546b08d0b077e2e123c0c00d068216b42ce83e50a4e3382246c50501a60324606806300ce003429d853d18ba31d46678cd522c60cd422696d906ce2e14604874f068a1e042464c5d801a1484293895518ae35ba62ccc4f18d60354606800d068216b42ce83e119ae32bc6a48d55089a316428d8d5898b335540068d5718af0efc21c8b7098ab0e34a0b4c4f8a7a14fc1b94c0d81a2032c62e941d189e303462994b52e0d30360688c5d181a507463480cb189e458c62c8c2918c2156462b804d2862315262bc00d0a7614f401f898b0a8a315a62ac0d118ba315462e80d1181a032c627941d18c6062c62f4c6384c2490262ec0cb2732321a62dc00d068233bc2ac8ce4985314f429f949e981b316c9cc8c78891f085410b82111852344a006cd4729ba00321eccc7f031a32ba087c53b0a8233f49cb91da801b043c1ec820b001a5afc247810f07b2084400682032dea3032614cc3119cd30366a282cd2d7e5c14675818f1949123e6068cfd194e) (ReplayFast.packedGroup 6 0x13841fb882f9cb620ae02990ab07d2427a40cc053009e10ac33b8476901f04f409d868e8fa3014c027842b295d1ed62838fca8f5b13fc029804d0f5a2d5485c892909aa24ea3d6c4ff00a601345aa892a8e37014c0268b348a8f1efc3d685468dd3117497e42d3828a50ec1698121024e11b49e646bb802a43da2ccd2050186030420f8419013e17bca54455780660d6a2aacdbf1bb21a246e8434b866a0ddc1a545538066032436d43ed8cc6176c1b085730ab61ed41f543e785be4cec17143c18c8a193c5f1436f8c8a19448a942ad81a25172123c37f070e4222122c5db0eca0fe454940f58e6a19941769533058901ee1cc85db07d501e6126824b202101de71a8e2b0492391a03ac5bf045209f411d4041ac9e501c23f8b2a807f1ba4a13403d87fa49fa01dce111f0a092c7c6401b8b9a52ea00cc03907760dfc94f401780d639ba00ac245105e03d41b7803d007e091c00b91a70032006c00a886b1082216c2dd803b10c6198475e88e72009006601f80410aaa539c2a94015803201e41b7882f002e469c0fd801500d7421c1279022803720bc00b91a7048e0914035871b003600ec4d3856f132100ee00b882f00d60ab200dc9150ade244200ac017002a01d41b780bf1c96006403c836f105e005c8d381fb002a01d405f80f5007a00fc7168e251bc609241558e39065638fa00bc81900f201dc4178317002e0c241e0801500ea0dbc05f80f5118a4acc478401786de20f412288bf002e01d403d806b0aae107c4178247007601041f3958b11ee03d432888c511b64fcc46a401780f620bc1e0831700ee005c090824700360daca6d83ec8aaf0f04417831700ee005c09082470b321aec1f6807b00360db4122836f108a210442d88510aae0d8408c956510b10fb603d801b06da10cc00a807506de02fc1f6893912e602ec1b081191be90fb60f0866f0bba03d414d86a10ca2231446588d1084a51221e0c82f062e226a156c0750076010403d932529da166c2d483e707ca146420f424780d623aa122c8c500ea01ec03583af08360dbc01d803f00f2091442f83f9052e3fec4074245848a172c1148247073220bc07a806b055a0fe44d786a121b61fe4aa590d513450ab603a806b06de01e414b807b075e106c00a80bf01ea00ec15683ed046e0f046bd42ad8b9608a403a806b06de01e414b85e9073201ec1d7841b01ea00f401f8d191d1a3fa468b82ad21a24a6c3e887f90c021ab44d74247906a02ec123424580d620ac1228830906b20bc07a806b07f20fdc4d789850ca213d42798969248a25f21e0c36f007a00ec00c803f1b0e36b46da82ab049a092c6d7424780ea01ac1b78079052e17a41cc807b075e106c00a80bf01ea00f401d803f0082393c6bd8e231bc2091c71983ef078208dc156876124ba20c21f6c06b00ea01ec1d7841b002a0dbc05f803f0176388a122c5bd01ea1a8432882450d59091e01d80411c9e0efc6bd424587f216f42f4839900ea01ec03583af083620bc00a836f017e03d400c80790ff21fc43b287c10c02091c1f68c7d06be5734a6d824503f638a2123c3f90b7a0dbc01e8019007e01e41268247049657346838d3b192a33c40fc82cd055634c2413d0930a8a400240ac6512ba51b460c881991db103d607a888700d622341b7883900ea005403d80bf083e523c43c40f5902a0dbc41c80f5112e01d400a801900f21b4405f88790b32018c0fd888b017621bc0f08e2e902b01ac446836f107203d444b801900f219ec339867f03f6222c447920910dd1b46441836f107203d444b8075002a006c03d80bf10f216641b586d111151aee339807b003616641b68077002e018c27a84952815166600d807b0b32536a035c0f500ee01d4020807900f621cc35d921500d6173c40a95b7137620d44cf89231812257a40ac6bb10e62054465807906de00640fc91ed00d6173c0209215007e209c43588b9133226ac48f81cd03c20d147f0482780d6173c020921511c6302445f46bb904e00fc02086bb11c5209e413882f2b6e226a417c0f511fd209e03c8077056a0c2443988f105da00fc7f8881487671a8411485e30765204e33f83170d911c6e38d89128f87195499c47afac3644ccac147a783c2552238dc5790ae2268a2ccd0d509ea0daa179c5c505e50d5e1ce913b2b0503d647b881506de20f41ab80f5007e010443994e511c617442a9435786de20f407a8357119647cc44d864f2cf50d5e45f835711b60c4c07a88cb2b6a1fc48658889228623c433488e911a10d5e07a8599007e010440186d317fe2424926898b0c860d5a2ccc36f267e210442584e32b6a1fe43fd87650daa0dbc9748844876b13841fe90aa81eb03d447543b38b8e14dc0e6871b21b20ecc99487f90e320ed43e343b387660efcb6085988e37171c3d387af0e9a1f0c38d87f7047e0edc99440f5807e010407a86bb8b9a154a07ac0f510261aec40c881511c614dc2f385c70d4608a435687f910e61eac38c87c7039a43641dac3b5047d207e32f868e9027194443e46bb81ea1aec40f48118bd6558a35dc6bb01ea0dbc43990db0fe2432c4a9882f10951aee475806b0b9e22fa07ac6bb11d621dc03585cf117e21dc0209215007a204c17f80f51022209cb4b83451d520aac82b40f590ee010490a881305fe238cada87f70ee6138c327803d0082)) (q (ReplayFast.packedGroup 6 0x1fcc35848b78ade4d122adc66322821ea4864855b08961a2a454c2ed0cca1a3a452c08525e9227e3289244912b58ec0e689e8912755644d4488186222b8a43eca8b153a195c5fa40fd899603f408a486981e65b2a1d8c5bd0f820ec43e3480f81aa51722c8c0d90d1e1a2c40792e28b1b16442c695d0909314ec32c86409043085ca7c480b8296518a2cac66b0b0a1e4c35184d1084e12bc2c88595225a594c40145859012161435f47a38cea1e1632c86968b0b1794404942b0f0a1614584478590121fec26a934e8b0b202435f87850b0a20242f287a310151e163c2880922d61e8c5704785901245d42c2880922d62f248f187848b0b20249ae8585101b1afc2f28bce8b0b20249ae87fb09aa45d435e86bf0c2616143598bce901757c48f18ac48f0b57c435f4099813202da0f7c1ef23ad1df613e951e8ee31a94b1b476d8b764dc48a7472fa00a3fe42ac8fe28b074694296454b882a4aba222c67316a50176219854b11de01744cb8659088a26e48818673126e21a434a847d092a25644b8866d06c244d43be91cd0f6e44fc45b444591de10cc2a5805d132e199c2ef844512e2160c4ac842508fa19648e688b70d33046487f90f48b0710cc02e88ef0a96265c22289710bbe199c32c91cd0d3a22dc175889305360c4408c91b921e9111632c84950cee1a6444982eb05fe22dc2228805263e24da222c29b006e00d439882b10cae256202ec8ef0a9601742198785133a196422291d112ed111632c91cd117a160c337853912ba109432786a1007200d43d8872f0ee21db492b84448f0b10cc01c800d0d4e19cc47086590d2a127424a83710582233c461803506c23ab23b6c037006a0bac44a86510561160e14d88948583445ca89405d80ba230a030c4ed0a6101762a5805d11c1017e3508427252a479202ec43311de19644108361242e473402e88a50cb2199c8e6880b10061b4c402877b0ee6193c2129555226a56d492c84cf08fa227c94b88f080bb10cc477882106c2177c3339217100e1edc2ad88050ef61d94b0989990cb2152c019803510c6017403d805f120e20342e8929726f2439c6e58ead07a621f484c85fb207623dc424405f8ef61094160956e80bb1414030805f0b061db43c2811900b91246175869c85830b0422a405d80ba018422a8453084a1242431c30f10c520864cc85df0cce22a44b38821110122a64cc893f0c9e465c427c8030da65a42410c65129a217344548821239e1724b3a884e933312544c8c67723f9152e2a588f491e30c1c18288f1124214d23aec75d21b1152e2e091ef238a152a4c5d305233240522d7c033007254aa2a5c037007219342a543eb8cda0d842f0839d085246441f54015802a16ba4c2c015236925f600a919492e70054b2f4969802a48fa4afc01528ed254e00a90e488e300542384611802a184215fc015057d250e00a954092730054a794467802a119a491c01529ed248600a9100923f0054a7a4915802a53ba489c0152379244600a94b6921700548d84891802a2242484c01527fd23fe00a940091ef005492d48f1802a4a22053c015014d0c0600a83008feb00543fa47ed802a1fb2475c0152359239e00a91508fc300543f048e3802a4442018c0150061022600a808891b704ccb79486383c2236a052c0a507591f8ea7188630fc5236eaa491552c6918e697c869c867b18ec31986390c560cf246ac58b0b2655ac35948d1886210ac1b948cbaad65a42462c7d32d25230600a8395234122fe915819903223bb245cc5052541116633b84588dcb178437248b18d4a4b4a01fc0d1007d226e31f9112912f194cb4747958c8e1e52447c4f52c21223632895de90f7193443d407b87f201ea031c67d00c5222e2a096ae888f194c22348878bc23c2a3d2c6450f490f5e27b83d6910719f4b59442f854210ba0f2c04703c91f3627b87cc90fb05240a5869c83d70c5414481eb04d9159633d8564854b1864152487b8d424c2243cc5a92b7521de22493ae90e71a84aaf486f862643f2435c6a52ab5218e32593d890bf1a0c8c6485b8072511a42ccba50019214626f92d8909716f4aa740198776002c37580af000a003c00c484585a24a32420cfdb210a0644736483d8852115499987650ef920e68cb9343116520c679d8e69031a3f5a417c1891bed20ae34095588f5b1eb426a84d112b51eb64a184df12fd1c6e48188df11921eb4029882f07f620ac1d2949b10821c6c418850710720fa47e34839809a108c70c4831809a20e238dc8df119220bc3d6871b07f620ac1d2949b108220c401180730a16063c8ba88030da620f42e7835907b920f64d892df131d20c6418850b107921060b195750b9e23b241ec053009a013c6f483e91dc120c6029804d009e3704793482b9062237c464883d009a20ac73448399056386a417c839119220c446f882f107b242c26f8920907320e4464882f0e361eb4011804f00e60e94a4d883d119a10fc1ac83df1e3a058c0c68fb2907b1eb41d2949b009e3ccc758818d02c23f3241cc04d1cbd1bf621f80f1025a1bf2418c8df1062232241ac6250c5611da417c04d105d1fae0c685128e3723ec38d887b0fd6200c36990db10391fae0299343267e465c49788a3218a211a38dc8fb11be1fac41a87ad0e361404460842b0ba255d40b790e2906b237c418c8fb009a) (ReplayFast.packedGroup 6 0x5026f8d3990f01339e0238ce69bcf021c6f34de9810201f425346df992e343c36f4de78106129a6f1ca931d9d3786a788d8c995f051c6574ddfa562536ca9a836b005e07e26eecf01030e3d7a6edd6b707c137460a883089b8f3b9c7d481951e9d345e0c5818f1da501e603c80768e7f04ec39f4b9b8af215cc5cd4c959a2e32526e0c38f06e136fe0dc81d89b6b1764b634d3ba89e34ea4b0c027013e25826d7c9a7289a21226c8c8af07f6228a2a9c1350276154a623c13502763a4a61ec67f05c128ae5158c4718791b8609a86e087d710cc5968b0d07d62cea6c2c035007200cc6c24d2b9a563642673c04b19cd325664a8e7302623a026d0cda11d96062c7884dad9b5a062c0c38efa9b5b3d6c0c78ec29b43063c0c38f649b3313dc0af48e791ce04bc09d8ef90bf63c32056c3bf015934ae06b8d2a9b2334ac06d80d31b41360e01a80370066360a6c6c0292a61091e1bc82469ab3356410782171ffd361e04a878099130aec161900c8f0332243c04d459a8a08ca473c12f02763c121f3c67f07cd042608488e69af714fc8ee4d779c0a06347644d6181b20e1c5c74d0f808e35825c6c0d71a1d1e063c08b8d1bfa066475f40bd817a343a68dc187031e3daa68bc1351a2d033668d8f00817b036c06640ad801635dc007408d808a0232007c0390dbe1bac1df944b001e4a7a046c08d00661b7c05e86eb04fa02b26bbc6eb2789358e6b1903306ee40e26b1c38306fa40c25e4d4ad0061269e4d381d90a821902378c203282a325a2a9ce8b0bf63a62089c20f0556044a078c0f1077e2f2205ec5530de202f26b0c04b00923bc26accfed0422419a317c5d70c5d35560238d548e8b1d147b04c8b8bee322c5a24d57830e363269bce3b1ec2064c78147459f32061c781457da43e0d3645f8e4d1f5e063478d40198776517c00c86eb0afa1d141a64cf39a6e33ca6aac0451bd10f6e62e83da9a933b340c78f669a8f009c6a2c02b02bd34fe87c9166992b04dc09a812d1db5324e64a8c929a774f1c0af49bb809a26ea69bcd370312061c6ed4d379ce6064c6ef4c89971a32240c8818f1bcd32867d18fbd19423d547e68137194d34d60d5841e9a6734cc857837d213134ce1c38379214534c66e28d93032a3662697c1ab035e5ada695cd2b01a203646da4d2b9b3a03547c94d099a12383c0648d9c9a43348469580d5019e35da695cda10192385a690c0d101b2032c6bd4d1d9eaa38840c98eec9a37063471b4d199cbe06347994d17827604bc73a4d15a0a62102689d2ef01293446841850b20f532de65b8e889a1f4e249c38e32996b0e4465a4d0981a2032c6bc4d078a1640f2680c5bb0c8a452a67cce3b1f3206347814cb581ce32d2677c4d50fe516c62cf85b107c533067b98cef1f990be609a8cc0822704dc08982f899e7377473e818d1ce133c6118920d04e103360668e1699df061c7994ceba15e142c85d4ce99c0e06347654ce7808a37d2672c0cd01a635da66ac025016d046e078811a91b7011c46d4cbd81ae32f2667cf41031a39ba666c18d1e7933160c68e78998706346c84cc1827204b47724cbf825e04f473b4cbd819a388265bce7b031a379265ad3c728f932be07f81248433099c10c4cada39e0a3c2374cabad0e13ba654c14f28c5329e1bf946e994b1a9c35484fc99470b640904ca1809601247c34c97992e082410b82132011325e80782072051325610582171f09324e7c482091f411196232833c991f109434cc6690d3122e621388b899172d641fe83fb16d51f8e29c85730fc532267638f47031a380a5c6cb8d032e062c0ca8de8971b1e040c481871be120a65c68829030e37e25c6cf51105238725b4cb6916f62e54ac18b8c990f321c6448dd30772371a644c3bb077a424a643d08d1b9a0efc8554c81841e084c7f54c7f9bca39fc0c98e7a8f17120c3c5963c98fb2044219473783c20d8439b47c78b9208a4350839d0bd231f43e387910ff2489430b926898fb187c30a93fa98f307843d24c778bc24f5263ac42924fa58f2636c57327e131a64778413082a1fb435d82930665319632886aa98c71364ab3912f26c131862d985ab09e658ba39bc0bb0bd2464ca7f87370b2e591a4c2c04d130900061dc837f01aa10043b587690e8a189c000944a98bf06e40e94c5d827204f409f8e8098b7009405f4bc9825a0f325d2c14f09452cd62f9951c905306244144b2781064cb2571c72126a52b866ff8f43031a3b0a38bc1cd23f61c5c99a4a9d86c21f643bc91348547009c15149f5939604644fa4a93822e47dc0c3818d1c112a2e2868f729377038404440df81be038419942a3804a0a8a4dcc79d0a2126be18595c893570a6c55749a7837607623aed61b068a1d72360c0bb0d81268e9de90ac933f00f49a58b42807b00f457783fb15cd26767b08f730bf63df21f9c36107e526661fe8b5c932f26f418789c892ef00e401b80331b5525c618683131571259e5198311143525765c481db051209ba162c66b058925660438083094524fe49f8545209124fe75282ab209d24de552829b14d12426538829b1559241e536829b1551134e55c829b14f512ce1898a2083670e6c26984b2836306c40d9849d0a5218420d9c1b31212104ca0648ef882a104c48448e1818a030c013807f03f1233e1fc8b26917b084c5c747f38a26))) (q (q (ReplayFast.packedGroup 6 0x372e69083771b95377609a812f1cf521961c1837d21151dbe072886501b6497c2d493250ce60c9c34b862b035e059c2628dac81b70394992832101b5091e09a813b1d35036e06d824701ca497c2d4862b099a4c94377831725fa061429180fc8ddf17dc20b8dac81b7039492f85a9048e18ac32c9581099a4c9419480da879b321c82f8eb12156426484681370799036e072926126da219486a8dc11b5a37644ce85050a4a023c6f980db2159091e0728e172649036e6ec80db077a02bc377876f048e2d54200482990523dea68cc5f7082e346228fcddd1f2d086e1ca83de81cb03940b580e50a3e086c6f492629ceb13b423c451f84360394a2284790a3e14741a683211c95333e6678fdc9ce30c841a64e6b9e06063c817421b81ca05bc10d4e4b9c36333c67c85fb1395174e42495208437086c072851f0ba6511418f94ed0bea392a2e9c21b0a3e0394a2285d30bea1b14725d2770699174e72586590c52086c28b851d09e6039435385f71b1a54841ef80a52206174ca568d450b69394e13392769c9719cc34b421b843617dc6f8c3632d6d377e06580d11b01209e4f6882713b135e615e8f2c904f209c85d4d6182ca0cca690ce53031a3c8a68cc03d13952e0e26090c081b7035406d80cf1af1271e7348739831a3cea10dc21b02de039210dd103043619cc07294450bee25641b192931a4213ec25e8ddf1b8238b467381ff1be2271c1858e1717061a4c70d8dd91be6325c64a80331a32142c5c78d6106f21ce481c4df1a2060394a2283632526086c6f88321007a346668c8e1a9c2f19cc701c31f0d2d37c688180e5288a0d8c949821b06991cde1868736939734647e649c7ab8a1b2425e874284370594072c0e5138e147c28e85170436272c3618e0328aa052c25383931be20f7a701c6a7093a392c9cc8e0313ea385a725d4551c4538ae7d18eed057a3e2a70bc3df187b0d64016951293eb196488b93df0d2d272e4e3821b0296145c28e851f01ca272c4fa939916cb537c1ef49f5a8aa1e024e5c5170a3a53b40bf8742843727d44e3851f2732086c18b8b64843727d407280b5138e145c28f93990a3a385c19589cb0f02086ca2092fd020230f270bc9c713ea4e6428e851f1c2d272e3c09441028e4bf4a27867f0726272a6d7cdaf298d27f62fd908c93eb271c28b851f0309271e2fb83632d6e11e4339836311ca03944e386bb07264b5ca92831f0d91272ea9286c8938f11e48818959138e03943398095139638ac71149cb88f205ec34b862b21c613ea4e3c0e5086213ea4dfc12d026e3c3a218c4eb21c60f7caba843107264baa4d5ce4b208d1ce639c89ab138e09f450947398e7209f4513473993ea272c4df873913f931ce1918184814f18a431e863b014d31c66388c7299cb035c6724e4f9e823c0c2fd8f329c97402c2ac903a9c7f17ec8434b8d8b36548a05ecb8d017938e616182bd20a138de78d8ef705723c3a6efcddf234d38b617f831707cd38ae339944125fa00ac08082ff062e38aa70fc99d055a34de69b85fb1e82064c7374e159c3e3d4c0c98eea9b5b13bc70a4b8386320a5a156ce5f1ee6064c799426184c2459a07ece1b133a061c66087450bf63d02072c0fd01ca0ab45c1847891cf38d47aa8eed032a3eba156c0e50bee03f46d68e2d0a0a147c28b94550296129c1c9817f1c36267469582ad0c4e1c240d38265063e239a156cdd9190e0ab26eccdb91bb217ec6e643e78fa60f9a71ace351ede063c76a4e3583164ab2072c0e50a2e38b607e84789c5723141704e2580e601bc2544d179a2e3a3a072ce25065e0392712c5f701fa36b471284789c2f386c7168e2b1c2d38a69cc818484cb099470d4dad872a1474452c8a50951345e75e85fb1d612e4e0c48e4c96cb4bf47114265933a36b468b818b0bf641ea07ec265030203f45b28b83a8aa147c190814b022a00948c7878096cb19cc132818101fa17dc4ac83631c5103f62fb80fd0a3a105a07ec26501fa147ca2a814b0ce604540128e3481fb0994a2a814b101625641b184a312be4ac44ce8df302ea05fc1318e1b16ca03f49008ce896cb37cc643850b16ca2e0c5c9818706c23bf42fd8f2a9c6b388c87c80c49c2b098c6f9d0ab208617ec85d4d779c2a35dc0c481871be538ce8218e8f087e40d2132c2650a2e147c71980e5830a4ea4072802527960c843c04e3384ca145c28e8e258a3e06149cc8e251c5b386c4ce81891cbd389628e851f1c363894715c5fb2415389670d8e17a42226726f8d3991c45378e6f8818488430e54210426586c6256433985f71c5238940be83630ce643e40618e2325fa0c5c1324ce99bc6385c6744e29a1f20a5a712c4fb1c4a17dc20b8363007a061405b802527963302712c67306460cb434b86c90c5616a42654e239a3a385c706818d1da9385e0c481871bf52b865708e170312061c6f64e179c1e064c76c4df59dfe546c7ae4de39dc6385c0c98f4a95270c8c364482f9bc62a4c41791f680f3193495b407780f201dc6fa902a9c3744347cc4e199eee061c79c4e099dce066470d4d179a2e3db40c38f189c0f3e9477181951e95381601a8b8e999b33347354097812e02da701d4dd1bf90e9e1ef8029074e52426ffc4bd09dd377e18b8dde9bfb16742d683dc9bf316742d683e49beb093c80341098c7a18ec084414181ee) (ReplayFast.packedGroup 6 0x1a4c1828e1b074e1aa4215958f27c635ec38d92c1298e09940b7815b037e116c6f98e4f114a321c0c786fd20ed0e9e349832d04a619dc24c8dad178e05bc1d3456384a6126c33b849906661a5c0bc8165035618ac32c85632b1e131c871949b08b656041e6d2010799158e4ce8d171be636b45b289ed075e0f7c04485632a42080c01781d91bb200d472789bf1ff634cc02380d51836203a2a9c323063e094c33b84990d2e190c32c8bc702d605bc5cf8ba32b62345c01a8d2b1c36154c5e38e1b1be60c2c7258e4f1ca649dc0238c9729fa16046da845b1a662e3c4fe8cea973f2e7c6d64bc781fa2e8e22e8580973f05bc6c6953c97334e640608185004a544a5b5cf71031641e2522c97d04c5232e2ec88ca8dcb1a9437243db826a0f6a48fc6a526791df62df877c913716ec391488b8cda542a08dc12d0235121e09a8cbe87470e8c24348278442074a2b2c5e90ac9119e0158466801300dc004455781a2155a39dc5d71b750db65e383f9173106fe21586a9098a247ca7885a9111606fc1b6889a874f16c41d382c12a5e0612129c4990bee094c20b93b916d51bfe2b78c148bf339a47eb81891ef110b669e818b198d094e33b84990d0e17dc224841713ea4ee49da8a59085a10ac1298b9f21c6116c22e816b104e190c32c869303b60ccc6c18c9519ce1dbc67c81cf1062084c66785f9148a0ad417b91210e760df437f8f2d02363ab2522c30b063a4b0c4fec9ab11962c8426f8b48935710cc2b78b4c904f117437a831f06991b4671886d11bda063c70745d38626259a216c5f7082e296424c93b913ea19dc24d842d0d4e440c413916f0d962e3418b89ab13fa0b042e988309357591489b8659005a54822e9c1850ba643cc066482788ba20c422e91030ba633e237ac6770d2d174e4f6827d0ba510b627f85f713ea296421685a3863e2102216c4ff0bee27d452c842d02d64494414442d8bee12649dc8a59066606146c693b50cee1a5c32c842d08be076c879952105b20c54a5f8827263a30cc2e9827d135510b633b86970cb217dc52c84ff09324ee44fa876f276a10b46c281db1062325427f8e3d16ce3f6c16b8c811a420e0c36e86f50b4610fc75d44599c7e41ea165c693093611641659644879b345c4ce80f31a6e0f32520c4ab072a0e4c1ef8dac947f3aec09a90452142425406b885a8ba7174c5208a4509aa28fa5cfc8d7082d2e6e6bd8dae96d753746fc442daa42158c216847a96cb1eb44a3898909b225e252cc3951a692956312959494a31914b484a01887e22924fec6770c56433423d49f581c65ada1b6c56706d906de13692c32502449c0db8b8d005e531a452d09713fa40d2377c2bb05723bca2e9c5d309a2137c52a45d394a2136452c45a39d764e9479f4581a15a4edc822457f870e16022a9c553188d036e5cd80da87c7450c8a48ad084df166c2d1826e87c316eca444297826a3a5a13aca010c01058e70c8fd2825748b47ed40f181c64a4a072cf91077e367206dcba3173d00060728001025611e40a580f12be605b4a2a80db025600040a58479298a039407895f302da515407e412b825603941909324825700040bf8001030200040b5800101ca497c2d285a90b3619cc353812b07c62e341ca89f5187904ae07880e524be00042d484c928aa49843778531248220a2078c1750003000497e80e52cc9036e4528828800303c407280db114a00040b7882881b703c400080db273205c471140db84ea0e540728001025603c406d90d50bee37049cc841b2d6e339c06683d30a0a2d9c7ed8d2110ca085401c81631fb509d6072800101e2392c928809482c7035c6ee8b8e8257039400086731a2603c40b78e2281e303940788329264a174a078c0e524a203c4a288001012a058c70f40f181ca0c8c99240db84ea039c298400181ca17dc06d800101e2051c97e867f0d8e129c1c983e081e3036c0008e7501ca000492880db08f22d9465490d51b82339caf9812b2bf214146f385f7052e2c9c3b78b6b062e07fc64b8b67039e3f6c5c7857f06fa03c25b2c14f28a22d92654d2410a610a5e01a80331b11000607280012cca4bf2000c0e524a2036c2fb80011bce37a414b45d3835e11e2000c0e524a2036c2fb84791bd2030c0008ca90ba6392a654d5f32ad214c2000c0e524a2036c6f480c308f2141486a8de71f8237040a794510a4a02241c9800081e303c455a4b6ba8a637441994b67999a3f625aaccc51bc92296130924f22cd00066f98d171bb242b46438b5500022dac5b38573212d17ee83685fb20bd174e1ca8523114903c66bc901881b703942fb925f01b603c493085d324ee030c67281848ba7039406d85f724be03c41f09325063e19cc2e983cf030a378468445d38bee039492f80db01e20f842e98ca90e8534263c2952099cb13b41b143e18b52166c5c683e10a4637c2066c0cd1f2d32a60b98e228edf339468445d38ce61a9c0a38123005a040c08085d281e316a42cd80f106c632a46ed40f18a4a14a43a140db81ca4c9419080f102e6036a078c0e501b62dd493092770ede03c44e3c9c71fa503c606d80e524c24c9493b876f21aa37045ba831f1bc2415471e8c951b0a17dc68c8505093a14c420d80c701e2069c384862719ce33e46908213171e372c1bb83bf28f63962078cda71d0e3ee47e180f11dd1)) (q (ReplayFast.packedGroup 6 0xa46197832111d6013c026834c85170a2c14880888d5f01e424d849901f60cbc190875d0d5e2c6a3aec28911ee26ec027834c8d5f03ec5ad8b5d238e1fc4865933f145917562e384e107ee1fca227c66708650db626893f8848f109c911958280f319dc23e807922060db422b85ed22fa5164ac5845b1022113c12383b395d229b44e88b1708660ecc5104247848e169e57689d516663024538424798ae27341238ae6889f113c58f445781f6115cad881732b5d115e1318b5b166e2c6c4f3864f0d661fc48bb87bf16d10db603c828301f62c6c03c959106da03ec1f289ff1786091c60c43e589be277453a93290fe22c24adc8b3686db01e407d8b5b050717b4b1941db8b82276206fc313145901e603c860f01f6037c5a181b781f62c6c07d8b5b08fa471c3fd86d509be2bd486b8b0881bf01e406f80ed81f62d0a06fc0fb163606dc07d81db238e193c26f87f10ff61b54865849908fa037c4768b090d7645d44d7851081bf432c0d580b501da277458485c90bca45d495d830b0cd6037c17f8ab283b703ec5ad41b781f62d7203cc1b7082e076c2d383f50cee126420c807f06da01e458a8aef14e6275c6048b3e80f311f41418afd15d201e458b428388fa471c26f92b483b706dcb1483e5036e105c2d38677093201fc073836d03b627845a38b1f2b021a8c5868af914f22d342f281cd068a0a0c7f382351b55113e3ba8b3a87cb06dc20b85a70cee126420c807f06da0f945908afb14f6278c6048b4e87cb2a8c61c8a0b180e2eb403f836d17a21d74621436d8036196490a92c125a906de1fa849b0cee126434380fb036e173c2d3841123c20db421595e909d60e94973859908ba116c0b7816b02ca056c67383e50ede0d042ea8359004600bc35d808903b2358464a8203044a360c0ee845706161abc219916b100e200c3db86d30ece113c1be91ef0f351abe4f08a7908662d348b591f521b1115e5b184571691175600d884929a2513222bc90314f62c844f186bb09be1e144d98b4e86db173c8f0847d184e0db422b96330baa1abc5988b151606091c4eb46af8d5e2c4c4ea843309be27f2357c4d50d5d20964c0892b128e25e441285c518b11abe41386af0f3a185c30992cc88af473c5a389e108462cec5868b1f14621aec1ce95830f0a1e44b258b4c86db2d8c59e8b0f1642278c123c5c918b106de52c8677093203ec1b695e909d64ed44fa93b908b62d745ad845706160ccc34982ff036e091c559445796862c6c218cb0927d6471a1b6c3f501f611f4218845705fe0db453a88810ca22cdc5a186af89aa1abc413c4d50a1d0db623e80fb07ea115c18f8b5b16861a4c1fa867708fa350c160836d0ba2472ca5d83cf07a6209c6a3818486db280c1b688658ca2193454d44578cee1a5c321865916b6280c5a1836d8d5a1fec36a836d0a1d10c66128c371542312c6018a0709aa5a14994436d89be13545f04303adae263210fc21f2581096e900825a85970c0c1b683fb16dd03ee21880fb06420cbc19582cb0bee219406f93a905ca463c93292010052009482a951317323614434845d08b6115a5ccc4ef173121a621595a888af38d422b8c3d1a6110c607d832110ca30cc19580df065e0b2c2fb82e518360e4c5d1918f27322e640138025086206048d484ff025644dc15a8f7b188e3e8c7448c9310d23e0a623c18b210930f66498ca0986719f469f4c1b90ca03ec026832f059649948b3939911ee051c21884ff02552f1e85c90ad0a163f6a5d1c16f02e60f7a5b2c7810b52166cacd486590ca11745b246d98b761b625cfc67d0d952d9607d8b19865e39c2432c0fb06420cbc420448f8b76528c41642cb8bee2c6407d4247861e259a07dc0fb048e05f41658173199233840c38cba8597091cb6180fb02fa17dc006803929ba11246818181082e0ebc6928d7519c232746a980d7091e219409a82ca8c7b18c431d863d0c5255c427786310b5a18ec2ce847b18525a1a181c3fd06d909261818249049a38ba520ca4116ca06540cb8dfa96cb38340cc8ed49483393478d81931edd1d1e3a783668dbb17dc9da43d599ba331c0c48c82848f091c1d380fb02e605f45e3424781f605f4520845d048e3f6a165c04b0dba01a43a38757173d07561088217192e07547f242478bee2d9420b85f7093203ec5b283d51482117c22e818108920ebc1e790a1048e42f482288651745091e09a8247193e0b2a5d1c21501ae012c6c286db0dba1d3c3a39095173f0cd49d9836696cb03ec0b98bc6948303ec0b985f71482386c4fa8d1c948317dc5e38a41030e06344fa8e0c948317dc76a818913ea37ea4fec6670941094e13e89e281f703ec12996c28ac729146b7425381f600341a085f7072a094c2b181791bf252aa37ec00d06824ee46fc84168ac7003429d853d0bee34946b78ce11aea085460696ef1456068c26f84e11ae2216c22d8d528aa7498c1e6442d885a338a22bcea71cfe065473d43cdacc63f6a07dc55301f605e40b78bc681f7154c5d185530b02154c07d92ed08ae116c2b1814f065a05d40b284ab1482132c1c983cc8ac7154c07d92ed01fa498c725455381f60e9e2fb96b884cb10ac87141bfa1063cec0cc8e6881f7094c07d8ba3037d03ee2a9849b0cee05d408a833301f61a4c9f183a6837f094c2a986770932345c2b182ff065a) (q (ReplayFast.packedGroup 6 0x183a5dcc46d02812ece5d98bb889871aa42614c93992606440c58e0c9ac313fc1328500814302842da48819102358470881931db535860c481871bdd0ba617482e29ab31a2485d4a8b95163dd26a9d0131c723c6a6a5c82f1aee0ee46744c1b810a021c1844c0386ee0e046a54c0185560022259c4b3180504c660d8c0102623e6a6a7c0fb000135260918127005604049f2420f841e085c80242c38586403a608cddf182236a2129c253146535162f3825484930924817900b049e38ea64dc2371b7932261bd838121151bbe64486ef1e110a5e64d813b052d326e7ce81371d093176284960e8ac33dfc2b089d892ab18fc23b4487842649c2106c20d0426081c7ef4133890e04ca24dc38907063ed217cceb712aa42c2099c2f9193604cc73943db87b6317424d4c1b827a306a24dcf9b026e04ec7414499893612640444d4382a2128a1c5c66d071526e696689b89a7f0fecb014bb388fe2eca69bd4db086534ce28783f522ad34c62198d09230d31f61af836118f9123e13e848e9153192c4544c558cbe191462a4d2b86f246da601cc0316df2dbc4f94d2585fe11f4b2c47718a72178c3b84d21838651e2187c669061d347e33888b49a3b08a41ce86a51a3a187430f90d32bf934761ce86a5244a567c3c8861b228d0c3e2f3830f05364c3c9634d1b8b92451a2adc3610ff2156c3fb4d198be6558a61fc5e7187d1e9e33683612c7a31d43c884810f6e28bc3d38ab49a270e741cd8ae6847b16fc13e8229047934269d68aa6987f19a49364a2b945630fa681c1ed2a3934060a293ce99ef197c3348b2a99c74314671906099d75884392936499cf197c9b5455b8f6e1dec67340f5853603d215bd551056e156a673d1ab2a91312662484328e771cec2194ce5873a44ecb1e4ce3822e4dca458c80510064cac45842e9aa220ba22bcc57926891cce248873299bb0a3caa481dd04de473a66dc5ef051e5162666d1ef0d5a17244ec47db8ae63402225c44b0fb51f2e21287ca998f16842d48606990718d434b4c818c5618cc34b41d5990207547f7820d204d116622c902e84b309646418faa97732ebc2428bb89937121c17c8e829823377c0648e2083ab08540ea4b83993612146084107820e2e0a64dd60d18092ece5d98483175d2a365b884dd09c22f642418a8c96e3326c5b84c25810a3092051c0a31a89331658e848316212e1e6d08e0696e32dc42428b8699872ba42708b1e95232a447a68fa7032a3b92545ca8b1ea9268e4d18fda837306e49cb4c47988e3f6a65fc3910671200690286050c0620025e4c04b008a395a12ccc83179106f60de8259046532eea35802928cd0b9e00e802104660b9a453c8a702322502650cca103163922650cf6b0322382a641cc83194132a614794b29943346c7684c9f8b764c9a64dc48308fe2df2649cf551c42065c7d74c838316061c78b4a97a822105a548cf131a9129fe842818f1e7d218e53f8a9110c62a5a633cda7198635fa413c8271c125612625c651189d310e1898a3e987b576c5a44c378c9e232a619ce9f20dd309e21f8eb4984b01f420f4c1b826604fc76d4c01827604bc7834bc99ea206547744b318c9e2cc25d3cba716b92ea61d28416974f0c445594ba38ca2193c5474b9983ee0b7a5bdc0df16b92dbe13e8a4696d35b3cb0a8c06949b039c04b413182623b92521ca43090a11fc5264a439486120c51e4b658c9e19343288a889667218c2194b318cbe1214b0241db8b92076a54dc311156d2a365d484dd1809296617e82fb011128fe3229348845f0c4c51841e7845e079a4fccd6f1ad2142467047b58f6a27e248cc4dd090a2462501c6d32b6927564ea9402936726cc85c49ff8c5618cc34a49f993f23f4a4fec411081602224fcd0a90a1a42c24fac501098d279e84085091f5d27569ce8fd10a0e3f323dac9d50f6a3f3a4eac5090a1642924ddc0e7013126ce7ed8509216926be3c9858487ef2c341fb8af8934f16842d4860c8ea31d4426f84e116f51d465d384dd18010f9e18b91a707ce1d4416f459981c616624d0cf392aba3dda4c3cf2d1e82156477b494ba14242f42ac9020928f351c6c680ff179122067628e01031a3d123c2c7851b8d209e413818f031a391a413cf15032237da3c2c785031e061c7b447859d9e062c78a47758eea3e540698da48eeb035c0688db68de31bc46ac4271872a183a0f3c1e704e1086e1c9821a8dfb00341c183771aa116b632f864b26860bb498644578c96192454641b798560d145ca4079836e19dc03c862913421a5a0dbc45700f2003429d80fb036e2fb44c38c2b068a2e54275897c836f115c03c85ad093221a427b81b70dfa1c6c4be41b788ae13ac0db445780f2115c31ec32b2dc1115e03c85a50c5219dc22b8e0329d9115e03c863b0cee14ec31b8629134e13fc24c8079223e003431d86772d62347c67b820d08ae35ac13183af1bf25a640bf816f02f2042464d8cdb1a0610fc51f445780f2126488f80fb030205f40b981830c7a340c00680391a3e33dc64d8d4f19b6319c106813500960ddcb4440ed89ee535203cc499093601e4076842311d503b622b80ec8ecf057c414475d9cce06247bb46afa13e27e480f44578d5e19dc22b91d9064201e222bc6af00f219dc24c832f0642115c69f86c9173e252c22e8b648d5f1abc03c84990936) (ReplayFast.packedGroup 6 0x2fca31dc207243118de392942a8c632f845438c4b158d0d9e19a83668c5322c487a4623aba620543278a868c3b0e6442583f90eb21d7c1f74325864a1a72306c129024e009403e80c08ba700a401783a90fc1003e310800e8b4b49bcb1e459d91c2388a2c7c313145d16368b8834c8ac72bec2a6d15d15cd0ade32295d30fee1ea435085d70ae60adc3d245418bb255ac416453d8cc214f229fcb551d0d096e8b3800d01c2096a29ec5d7250d14ee35b85d2895f0dbcae944778b520eac488856688af2b1454082ed179d0f6658783f915f50c0e32f868c84bb09746508f51032e387212ecca11f55091e6269529180d075e109914c83930c2c64941b789a2091a0c0c1b118d1043e3228456821317cc68140db89b61e348c086130736187498c84ae80330dfc00c40a98ce2188a053c9612501017e01a8ca6808b36fc4ae40158b1e1632008c64f00bd003e3369502801b029c3c4862912fa0044007800d0682098c0bc8df8802306bc007c00d068214ec29e8541008a01c40288053001e5b6466f898d03ae332a007c045002a01bc0388073001e14ec29e854101522604008850903a612ac0298051001a14ec29e8cf51a1615144c64011808a003c00a81810022112471240a9808a013c0268cb9031a3212008c0530dfa013c0088051008618a40068039196634346a68d6d025e082c19a85590e8e1b6a022c00f0c5200540068341015201146fe8395284618a4022800d06825a640548dfd072a37e400780150956051c0b78108815318a400780150a7a14ec05489f917d502a6314800f001a00e429d859d0a7a35b466f8d65181a31ec1c08439027a2fa44a2897d17ba2fbc13184db13da02a42a6885b08921f5c6a840a98a76150410181c9015101163148563001f0054318863b001e011406d851d2d623f0206dc053009e1414006853b2de20604087840d01b6243467f81b709c60d144cd41b7803e007400a853b122a255c2b8894c821f060400a805300a2013c00686310b4a18dc08781b70c1a5c2421c8d0b112506de37e8011001a00e46b28cb9036e35420c0d6f100a6014402786290a7a35b46868d4d27863612022c5a50b3a181c02240db80a6013c00a96f1121a33fc028853d123a245c12e84811a1501160078629001a0d046fe804f009a1e2402280db07720f6466b4045809a014c314800d068237f46ad8c8507725bf4482400f808a003c28e8d7081b7005429e853b01b62e74b6e8ba0808b16942ce86070f1218a400683411bfa01140c08d7484bb005429d853d16ed083e1dc84068303005429d853d1456183442c84e309b22e2a022c62912f9003e314852f0a6a083c27a800f28aa01140b58c70808b18c487c9240801f18a4107897d0f1218a429a8303081a06045ec86310b4a1b2429784f518522f9400a853b0b3a14f42a08609008a14fca12825d23b6003c9c0941310fa2f5c5f18b7d248a3012007c00d007200446389189001e05bc37c8c51274a314a107c6290a6a25f42978c290c6218ec1078503224a11da107c6290a6a25f4181852f185218c431d8503089211dc3c4818117b217dc5f285a50b3a18240229425001a00e46708d691aea083c6068c5d2dea5082181c00d0f120c0c31e47898c5235ba053c05300a214ec7a480a68c6f5bc400a8053009e14ec29e896b131e2694b6e8cfe8c5305f4314817306423384664818b1a81083ea098637001a00e41a08ce11a7235d4b6a8c0d041e1e6a34bc0eb072a242a31ec60d1ae918a60c1853b0a8207644ec460d802a14ec29e8ab1002a14ec29e8af28a7f18c42d282610d910c0e21c8d68836f10e446d40158c6218a400a86968303300c0064015865a0052053c00d068214ec29e96d50605005631e8015014e480c03c8181072a052c25140a7a406029c0c08395002a01e447284a3028e06dc00683411bf205bcb4c8108836f480c03c8015014e239452280a71add06062ce85a50c16029c00683411bfa0054b618d6f0ea206dc5f640158c6218a400a869702fe30c44ec4015a406127424f8505014e14f429f807923aa00341a086310a7618a40c0869718621bf43c4801519fa35bc64e843f17e2003401c8c0d026a2e3a0c0c0a7240601e431885a50c521a5c618818129da4e043068d89030918360b789d88303029c90185a50b3a183400683411bfa5b0c0c0897d0a6201e42814181801a14ec4a8891b068a263a053c181014d01e624a8078836f003429d81b6814f18c4314869702e6029a4ecc00d068214ec4ec40a7a406029c291839500f2350a053d203186214f429f8c8d00f247543c481831876029c8ed800d007233846ae8c9d199231ac09a8ca6987716942ce8607001a14ec29e96c319f635d42a28c3b2dca5b5a646d2030a2e35c2022c04522c6341263dcd6d0a1235925f8d6d32db22fc2601c439087e32624b1c46b024d05260a49508921b003429d890d12820d144b14be59806003231bccd128663362022c04b008a31ea053c6310c6e01448b196f5014d2f66a148c8c976b2f945da8bfb110e2f62668c13f027a33426c4d39918e12fae5a281c517d536162ac89649b0700cc6cd4009846e00224c0cb45130215c44c149d9adaa5b144ec4d7f88de473a6bccdc51fea08dc8174d2b87d234aa161d07b0a1a420215dce3705760b0a6b5d2fb156526de2e685cf136e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42417b83c10a2e18c45ba8de90aa518c608482f505ee0f0428b84e909da133c31883151bd2097412c946d279518f66238f7a85ef13a427682f502120bdc20a841314b2133c8d786318c620fe429e89a50c790fe62b183f88c7b0dbc29e899a8c6319841fc870712a10bde17b84e90a0614ca17bc1090a46223c6f4851705ee2dd40eb42f78a46223c6f485170256051c9e584a718b609c4190825c85eb004428b81091bd24bf426141d7922204aa084c9bb0782127424f810905fe188c28b9665056a12542918505099e13b427481d705ea251c5f342f5899e14144dd83c10a2e148c24a849d093e042415a966505fe188c27684e903ae2cbc57d86311679075e343863d0bb23f6c856906b01b204ec0d3870b0e7a0bd417b8651042e075a31ecb7b16362ca459b8a2d187e2bd2311c8f72d79042627489bb0782125428b84cf021243540009261166e2c6c2198a2d165218f4584410989d213b44dd83c1092a145c23e81090c462cf436c8afb165e48dc93d93008db32b2c55d8ad50c63193c9224623a5fa133c09581550db2188c31887f10c9e432c627914f159904264dd83c1092a4bf428b810902e60962084c9bb0782125427684e90a46127424f894525fa145c18e88f702121fd459a8267255220a24a2cba715662d7498b8b1b08662bd44a28b3692cf25c44b349e58c5a0b824ecc36118e926ee4dd849f093a1846291861093771b3c008496189da258459049a59cc233ac5d7499b96fa49145eb47a78bca347229ec4270e0e1ffc62b8af687f32ce45128c43167900461e083f909da133c008853d0f4e435428c93d30bda4f745968b5f163e4e2c33d8b4d09024b2457c47a7a7ba13a43d383f5165a2d7c58f848107d51e9e9ee84e9163e223c59d84cf084e1a945968b5f161a28c4b1e938b09022fcc3c78d6706c24b9454f401187820fe429e836f27ba13b400887a715d225f69228b108f4f13a45894011a7ba13b4267897d0022146486a92510f4d00469ee899b0022315c552401198ae2bc45738aeb126e14dc3388010933717349e991570f4f315c3d3497da7ba13a4276897d0a32105420990d524a2030c1b88b231602289473180bb0902395c1b08c1e92fb169c39dc5ed0b9a181a29ec3c107f2535428c91eb0a7a53521fcc73b16c61cec58f873b156e1cec27683f915f229e4213865705364c4c3df43f987f21cee39d8b2112fa1cec2768706931f3164587497d89d21cec59e490d8b9a243239dc4e909da1cec589896195d2457c57e473b8e7613a427684cf12c225f4acb8b0692fb109cacb8b0b28ca2ad24b0c64f0ac61acc3f890cb26862ab2484c5a7162523be18f81808e770f0439d88ef0a651cee1e0873b0a32223e147860e8e770f0418e873b030214ca39dc5190d3a0cac307470798ae2bea30ec6772b26507c4c745638b92171c4f2453dac5a23fa1e0c53d07820fe62748b3a878314f42b183c10c3a13a427684cf2cfe1b3c1fc43c18a7a0f0430ec4e9166d0f0629e856309da266c27484ed099e18741e090f90cf60fe65808aed07f21cec59c43c1899e13b427483c1130228945808aed01760e641fc83ef14061d821e0c3c116e62f8c5638bd3056e574c5ef87f90cf617c41228bb08c3b440c5898b0115da289448480bb0bb62ab4591873708661874878957c8a7b158c3838b5b09da2be44b087d3163e1b3c031967f0f7e1e443db888f0a7925865ad84ed13362c7c276896115f22cb43df878f0ef62d7c9818ab692c32be48818a31111f233c586470789da1c1c58d8c5715e91c1e383856309da25f40318961111d25f62b184ed12fa266e27a867d21aa14cc8d2898fa41e0e34a4f92212b2525f6276897d12c3315c4b047a795d62b9c3d384329303176c2ee8a1e92fb1c1c276888f95d22c749238b108e0f158c27684cf22061b3c447870715ea35ac5ea8ab31636193c3528b0914ea28b43df8bf30e661e3c1af843322ca29d45948d1f1695223e33984f521aa14cc44791a50242483c016949e8e0f13b4383896b95d225862dd895d98b22b9a383c5632206133c62b895d0ec2456c383495d87362bf41fc85db07de02ec510456389d2158c59d856309d22cdc4ae856309d2133c4b083c12ba61fc4865917f16712586589864f0d9e313c556495d89d2158c59e473385361cca4a9c66526a9158e27684cf12a6158c57c856312ba2c7c5ad87bf0f2620248bf86cf16bd25765ad8b1f0bb22a6c936866b156d158e4ae8af50b76158a4aecc5701b62c6a247c5dd091d254e2768afb16c6315c5904951980e251e5c08a8f113e2f6a4a2c5df24d924765748af7123712045754915ab4a1f3a488d2930799243611385b49217193c3268bf48d830c4c36048db81fe487c9469266916303c41e644c38aa604aa006c00d0985028600680a09127003468042e7801a0b9a42cc00d152d0b5600682d490030034400484b801a3102416c00d13752056006894685b7003416d47e1801a4f3a3d2c00d19e1026600680988583003416042d3801a0b4a2ccc00d0b311e6e00689528f1b00349f14467801a119a3c4c00d295911a600684688eb30034a5c4747801a4e9a37ec00d28e91b6e00693cc88c7003423145b5801a16d2320c00d0c811a362ec917f21ea2b92330c5c90b8e27a220ec41d244d14f65308a5f14ba28ec29e463d86c2) (ReplayFast.packedGroup 6 0x4bf2065c47d2cf1031e07f92f0816302c40638e4081930c9c52040c7865a38840588e41009e37ec18f818f1c9902c6028804f1bf628ec06380c92b3202c46f240c9804201c4064804f055637940ba816b1c4503260e98e26818f014c72c804f1bf611342118e6481631c0408d4091870a04fc3714081a5da01e41b14047809249e2019c0331f32011c78180811ec2065406c408180663e6404094971c7502060198f99008e3c0c0cc80d8808f0594063903d02ea3a3c0238139026e410481483950121011e0ba8e8f1ec203cc063903d0286011c814904701220e5404040919ec20c9c063903d01d2013c52c8090810341041c48e8f010e0e441c690352c8640ec08886f30df21d3c3a5834b0a865a0c04084490f0615c41b34081a80a048a023c1751d1e3d8407980c7207a0bac05886fb0e82011c1ba839507224104b2180c8808f031c81e80e90286013c0238089010223bc4ac4081810240d47b080b10df61d0417581751d1e03cc82096430702032607b82b526de1124065408182863d8405886fb0e8203248208081024e0ad407bd4c1208d02067b080c901010366191902e810311248208143009e031c81e80e90112080c05886f905d605d474780f3006a411419b846b2076012c8c48081208610ec065d2070f0502066948a9f02f6020471d40c9818e40f4a219044816305d474780f3018e40f40a18047022205f48218e3327060e440589040818f05d47478143008e05947b080f3065a40a409b817902fa36e482183bd101e1bac37b8111270638cc820839301632e9403c84aa8123050c0908025205e06ac048409384424e5432c83088123065c0608e3a810303246dc4047835e3e64019c1a101021d1467c80331e064114a5a903d0196027406380471cd604bc6938d2301b2042c8218d07171e03dc0d381031b721c2438683bd0c4e1d4c05880af0802101c2df8093012254142ed9500821702040d081730e89040e108820b1fd6402c166821881ef02040d0939919f103660d080810e8a00cc06c81a101021d1467c94b51a0e10ba019c03500663a3c0b48db881b302047819045034233e43a2809d018e04bca5a903d0196011c7358b8f1ca6325a065c38506f20dfc820903b206a116c95c4081a08a04d482080d91ec2297409a904101ee11ac81d91251d1e00d4065837b009604bc0408b8e819703440658db9273238ea040c21701022114805820b208d036609a80f708d640ec2248081031640bca41821701b2449474740d9831238ec820837b009634a40858103208603640d2850d15621b8206cd04106f6040c82180f3021604bc69491c101b22ac6b218a9f2079085e8148217208d036606c80352ded2a7e28c8a9787221662081c509287903de04081a11a525154091808501ee40f408194b5273247a42cc4103826a410407b903d066e51540408123028a3a3c09482d71c76032c0c481911ec240bc16c8c9702062976284842f82e6410a19bc38106f640d481d8337273d040e01a812f171d03de040812300fa03dc817818b03223d849318e3a81ef04d482083850a1a0204091814528aa04a409782d92016325c02480d91c0a3a3a040c0ff1ec2062471d81a101ee3a3c081810101de009401681352082013c69480c1018a020403e80e3207a14341c28a5d089210bc236943d2382410cb21801106b221244b84a5d824e1f4c280850312c313a429a4135825e04d44b09045205e5114a20845d0dd23d84016802505b206248058c971c7601249cc80c1018a515c6dc80e30fa640ec81e850106f2145c2ab83bd2085031e06380c092c304d4817938111df1174822413583163d84a229044825f04ec097813520523c0c74780f727bd238e04c85cd2755187628390b48663143483143018a2e0042111c1932a2d053624a867723a218ac9c7869d029a23bc307414d829a125434e82230cee4744315938f0d9e0c1c008891314b9053624a869d0662125434e814d0c1e104c20a852111c625848f683010c392a1e2e38b650d652a062718b1294c319cc2f6888723b1297e0278e2291d719cc19091d8910f0c84b1343dd88662c44589888715f9006e00d81b1081a331c27685cf07ba01cc01188eb29760d62475c02100e2074a00dc40d198e13b42e783dd0a6a23ac0388023004254840e9801a91d757bc20684ed0a6a127c24e88ea8dcb08a43724a5d8d3a0cc429a4a458bea1b2251dce2f057a37ea515c5a90976497a501c33d099527e69208e2292a704644a949ed804a04a236dc6db226d27a624a8000937702ec4e749b9802214ba4d2c1e11eb1266e0e78ccf0d1244e24b8cb45038b071458a452d802214b23fec6a11a3508ee2e486d90ffa08ea4b0c04f21bd254636d8128928f0fbc3b2954c8c5319dc3c64015802a18a24a2c6590cee459422d86948fb7175c3ed49118c8a197cad048f7878214b2447c4271371028696e80a08f97197c9ae937b24351dfe29c866d0f961f7239ec573110d12c63c986d50efe12c4288818723091c2e08c8f3710ee45c43e487079fa23dd40c48e648db317243564611a1b647142bc453d8926125c47543f98c2213a427686d90212133c1fc853d12c11b668d7828f05f60bf4489860e8cc30964955825c8c230bd4008849709261842318c36f15ee0bde9228b2a85eb0bd417b95b72cca154e28b83c085ef)) (q (ReplayFast.packedGroup 6 0x1e0436280432b320612046c08d2b6e0b349ee8035081a06bc06784f309d204b6211852e819f3cbc0bb812d135a24ec4ba80cf111504b6797817b122e2bac40d8905025a210c2e486e482f7171c26d8199037205ec42389270ee21e4491b417b8a72136c2e386a50bc233940bd9439115506e6352804d009e24bc4b288b310ba04642f480bb18de33920ccc199108e08a440e4199809a13240bdc853248e219a0bbc97f12f6208c494890f0ac622b442a86a1045250e2046c073006a01b420d84ed035e01bc046852f02ee1f34a624177835e0dea046c07300da06bc037804d009e01c42798d3b011a0c7c3c0408d835e00d428e8f2f086623cc0298051009a013c4cd4047ad5a4282021c6a7006a440c1734021806a01b402680730162240c3538043099e107c20c85ed0b9e13ac1e583cf0b6a089c010808d1e5e01b4039841f242a1b8c352804712b6253c492894d25be17841ce85c122c1011e0368073083e48540bb83f5008e19cc02680b102f624b449d84610b821e7c91d8b7882f70fd4029804f06da11f441a869482ef20944c440478bda13ec92f402180da00d40398419008613ac4b8806d00e6106420f85cf0bda1a9c1e585b5079e133c79783f5004258cc8df81b9008e0c84a534047808e25ec4b289a90f1624ba023c06f00e612ac02980512272011c1a58940808f014c02891391f6e011c39784830a8a30b2096caeb02322282021c043009a02c401a806d00e6107c49d80bb059a21b2021c04d016200d403680730086107c49580bb059a215a021cf2f006a010c096894109be014c02886af12c904b602680b107ea01b403987cd083e023402787ad1e760134058812d0f3e1faa096d15b04461182046c92901760b3442a40438892010c2248f2f009a02c4029804f129e24941b080bb1e5a21343e988a680d713e485c404388fe137c47290b2806b00d44768043009a013c035871b011a0f346698e22819f04b4436408d808601ac0cc871b009a02c4028804f02ce05dc0bd8a41055a0c9c1948c9718fe00cc4df8205009a02c406780511256211c1ff824b011a36ca102c0bb07f6215a0ccc71b009a02c4029804f0332059c52082ad064e0c546c888c90db61bec15e84c68333013402783cd080e388a035c1af0c6a2322034cae3100d010e01a80511e5e01a402192512cca24bc42388a303c24082021c93100863cbc028801f003a013449780b10332064c03588a30232249c9248d99134a211a035c04d01623cbc4978051009e01c43e98e2d062e211c49a857300d506660278f1b03320c5c45141999e5e24bc028804f1e363bdc18c81e1108d01a601a804300d104b64d681e1117501a6029804d01621b6c31a86fb0de602ec1938319062e20ec263404780a6014402790a3227211344c340439e5e014c026804300d2011c430885d0ae602c485190af07d2211a023c069009a23b402380b1049e1b6a034c043107e23cc797804f00e20c34716889c808f3cbc0238573125d011e1858051009a005a021c30b1e5e014c522867d0ce6010c4d889ad127625d402389b480873cbc1858a450ce619f4029804d00a209b413c804311da10cc47988d3008f15cc9094043926224bc3ed8934806b18ec0cc80350086476433f842f11460c344234043927a0c4c2178846806b18ec0cc87010086529c8f59173040a01a42fb805300a2013402780b11e3641ec8099077019e0de41ac84031d4e1dac01a812d008d0816037807309e6249c49a892b0952120c8404069875e47aca5383ad124d010e0cc893d0c7641ec0299077009a02c406780512026013c78d8701033217dc021802100e201a49e995991d4e00d409683651a5608140e98ff486cb014c83b804f1e360de402680b1019e42142fb83650ed6064c2028f6f09c2468c84184bd12f631944424365809e3c6c096803500a2404c023c047210d0d6606784030ed2189c0c9947b1ede05a46e24069804601cc7a48ff500d20d64839406980a2404c102803700a641dc02680b1009e3c6c021833500d25664753406986f2033c0968993217e01a4695864f0eae1aac1b24701833224ea37dc04d0162014c02786fa833318ec029804d009e02c437981990df759a479646f3a0f60fa483b46e38a6e14e44c646e189c63cea36dc04d0162014c028901907d2406a31dc3210c1d18d60268053254e02c402789cb031a0fa479643ad803a008c1d68f2f009a02c4029804f0c6a24a44bd83611e5a02ec08c88550fa622b231ac5ed1e5e1a9c9239245246e24d44d486150c9a1e442f08873121a26522e9c04d099302ec05844c7a0be0fa482d4461925224ec3f38924885f014402695c2880f007c00e91de8803014c027863512a90e363e884aa86f70134027801f003a1d9a1b3c34b12ae120c4a0434bac9e11fc4b7433780a601442f594ce859b56dc2f68f2f009a01c414783192501088695a86b08433171cb0c87ba842f176cb05421188561aa433b8848841717448e542038cbe4fa444440e781ce02da020c0411989065e02985d306e5065627984c9098e16a431993da828717b423441358bce5a72097c5e50176251a091c0bb0bd24c2c31d825682373ee4728818d1e41042e09d80d71179040e342938f0f3503de1918a4081d33ebc5c98f6e814302843d280c0802b195c213866b0536005206cc6db08c2) (ReplayFast.packedGroup 6 0x1414288850f03425a7c4cf416d9462075c513816d09be28820b6c16d03ae289c0c08a33141a0e34511848306f61fdc3fd87a90daa22a450d95b7145a34fc50f4181830228c210cc4ed019e5a2caba8353016a01b20ebca31141a075c20384f31466287c0b6962110061b4c10c4407943e28941c68a230852101c91287930ff628c499489bc880f28c426c8a2083af28341c68a2302da1a1c5188407144a106c50e940f1442120485a8de916ea06bc0eb441b94620e34511816d083642e417a85252b56288220dc4e31441101e350816d0c960e345118429080e287426d92351cc21e3c519966521aa286c9b38432880f05b41c68a23080e106c5198e61099e06bcaf5441b8bda221c8b94407871a288c21486a102da28b42038a332cca435450d87e30865101e51685bb2b3a05b21c6ca3102da0e345168a21080e289c26f84850c8a597450f44079442101c0b6865f259628949198a1d2b6a1fc486589f7143d101e5108a3309ea287c33e816d071a28b432290d50866101cae984cf09b256c4512440782da0e3451685730bb616ec32287f90fee1edc3d493f118b210ac512438d82da0e3451393dd1466197c2038a25259628821c6c407071a2892203c1812b5a28ca1c6c38d0fe245dc5109583143d0e3626a837b82da191493489bc8303060440186d3080d06060b69621143d05b6517816d1442106c516814d144610940768a33146206c417a8a1f230e107c50d82ff06f610cc1b092592c6a0c2c0c0838d0665107e15a8699063a11f40c0441b946228843278a1f109e03b45199169242e286c4748a22830305340d8818107f1101e5068219a1b626f20b6ca2f01da28cc513816d0a760bfc10c81a1144228c40768a3310a2288c192c0790d39086617f830b0666459c42088bf0a021174367416d943e28c40768a3322ea200c369816d063a53448f78a2882db28c40768a33144e287c8ba88030da64214280867700f247f45149553144103b650f80ed144a05b451382190372298450e8a210f7e135c3c98a310ff62a1a10cca2104321fc48bb8a3101da47945124219945a03b45128a310b76136435a416d81da289451095830f261fec0b6841b145905b60768a251442560c3c7850523d653540dc8a290f5e28742e784fb02da4784408845b064905b651081b91452194c0768a25084e10ccadb80ed144a1a9450d9367141903b610c8a2d037228a40b684070d8a13cc5138a1f01da0c845108a230a9e58cc50e421981da05b42798a270432287a203c16d143e13cc51391eb145a03b410cca2314621a7c510416da9aa28b40768a23143e28840b68407144d05b60768a23143e19cc9ed90d50b5210cc1b0922f11a24282076ca1f01da587451340ed81da28b42828a21085613dcae08a1d082e56bc26e83fb215205b45188eaf0c9e4adc21e821888372ffc51844198ce61c42203c69f1461101621285390cda2a72201c62529191006ac18bf9042d0ffe87d858480a301447cf40418a0a01021c5c77b07150fe617a853487d3397c9b687c924ee33021e7c31129ad0f2e15f91ae875b06c43078535071b0a54149807286f706c40f782ff0d9e0224037853086f31ea4454436789ea43521b2c0b10c1d0c06325865f2d51007600e830086b30074296434b803a26e219bc01d07f10cc600e86228653007429e4011803a004217ac01d05e9042600e8108864f007434b42e7803a1262166c01d13f90afe00e8a58855b007440a428b803a0a2a0c0c01d030106c600e81b084eb0074478424b803a2302111c01d12e5081600e8968837300742384199803a0afa0bdc01d128504b600e89388207007449140cf803a2482058c01d1225023600e88908113007447f4073803a1fd2037c01d0fd900c600e803080db00740444053803a1aea028c33120b9013e83f850d20f1013679b8eed0a1a3cca023c3fb0fe500d66888fae80474fb490e401f8bda16d200ec04d0162007c02880350046014ca64801d035e013c1e6851d253206344c384328043176413a401f9192174c41f401d803e007401086b709fa008c211804680470074469401f91be007401086b711ca007c2808046803f007c01a808d003a00841fa806d009a013c039896512ea199c20c84eb128202c426f864f25a21ce4289401f803e008435b801d0a01007e00e897106ce01bc01a96ed2169007647d804f003a013400f81af0799007e029804f003a11cc0378073071a007c01080350046465c9a18983025a22ba011c01f12f2200c3f38b14803f00d40368073083e008400f879f0f3a456c8659197004617ac415402392f624bc26a90e0803f00d4029804f003a11cc23e83f5009a598c28a401d8846008435b801f035e014c02788350802033c47d81a1006a0fd400e802303321aa42158819020620e440488cd12e21b540bd419980421adc00f81af09fd05ee26f8512819f4c6c27f401f91f6007c06780210d6e13fc25e8817009a013c418401f819e007c00e84f102bd011e029804f008e42d20bbd0ed0d7104b60368073066e107a046c06d00a601cc408841e80871b4c9b240218042010c481407189d20652021c1af011a010c222807100de01cc0368d3b019f013452f4043835e00d40368073083613b4021806f00da01c40398d3b09e604b2021c073006a0234036841b09da013c0d7804d1052))) (q (q (ReplayFast.packedGroup 6 0x11a60d88469082a104c029401b899e06c42548089003614ba254c305095112c621d961689530c1c05883ac8037006c2984499a0aa0d541c8852a8037053428e83c900362dd408ad4b50799006e0a68471079204540c2851d029a006c1e493a91052011497e4115a24a147424f8415029a0f2441480c1004a0452238c5230136183a234c53508cf0114008444f88461bf4a89423f85ea14c2057d66d015e08fa1d9c7fb0cc6120c258437b8c8a201440187a90da64c142c8428389ce31820edd5b702323cdc9f7969f0e15020633991fc80df363c0c681871afa52d46cb40458152026c02286cf05060c2c0ed8081003601bc1bd8a17143228545088a0f22da56d21bdc01b029a0c2c5348a6f14f229b453d95b50e4a04d2040c1db008a0204539428381361b3c13882ff066601e40d88ba483b71b3c03c804503b61b3c04d860f07920a0c0b641db8136183c1fa82ff190257dc02286cf08fa5344054814d003601bc04495a907d60dec0ed844f02da0ecc2d3854912b901be0f7806f0c1d01162f7831529a2026c17f95c7008a183c3678cad2da22612040c50505fe020434e44639912423c1bb909a8103026c054827100f202045d284a3028e118a1bdcb21169e278c6048afa8507026c054824304e201e4141837b00fa118e06184558a020f321bdc079013609c42514283828e128a054c0a92b5a19cc8be84f3050647ac04d860f2cc206e618f869c81530a0c0dc85f7032e24242fb81970152315c22a837b0c9a1a7403c897c81530a0cadb8937050611542fb819703722bc432685372b6e2a9434e847d00f202a45754455863e47aa1bdcc5703722c5a141c09b05050b9e0ed8c58813723ac149832f052a0a3c231832b00e60b9c04d8501063a030c0b9825c861f18b464142198ba20862107c37f041d0af62f282bc855f192c15742e986f621f2150c2a1005603fc17440d58cda156a00cc0d5003102a635280a8857b177c69841418d460c3a092c02508cd026e234832b05ce118c14a81410136051c15e8cd50249026e04d8141065e0c840b7878481370a54147814106560cbc190816f052611a4039809b057a051c6c342bd8b9e0a4c148845507265494303409b816e026c64084cb04c5050623482e708c605041978185195e0c8414a828f25260d320a0c32108d20a541498463065601cc173828f0282052c405845512be3204663881102d605fca1b84cb220e098c15e8c87154911a6195869c80e701cc34e42e786560a4c14a82e70d39118e19082ff0cf20a4c1478295239a1a74201814700f2257c4088d4888c3085c587445b862605b222ac24b0d390aee15d8d5288a70c4453d42bd8dde0af2228d05121021a2484344478c4a2792220c58f16c110be8348d592165097e12f916686d7118c1b544238296537a15ed0110dde3c5415e904a883f0b4c31282d1043a21144b1802b28d1106e1e0852e880f03fc422403f846e00fa1f6c6270f790f461e88b1309c630821e8c4d709b62fea1e4c3950a522e921e2c21501ae264a1d0c39527450e7e27d84cb0b5253b4280439b8bb2587a007c73702320d84007438b988a2b7a0f4cd931b0206346d4413982720e2c0f484ad2bde13b420681af0a6a57ac194850287172c3c590839b0716489a1cdc4d909a230e21c5c7930ff64b7c5b14357a3f608a40b643438d4a0d5a0f4cb2116c62d742dc898e80270e7c1d08012827304e457d41cb8686004a09ccb2103d2072c59084d7068a170c1cd838b03d2195441988370272282a0e5c1cd08a104e635984b50ff21fdc3d5875b0ee64cd41e483c50272072c047838701aa446a1c5c1e907162ba460384db126627ca1c5c54703d22eb426c889483d307a453e4139884e135c1a28447027211020f4ca8f0f7e1e4c3fd967d154507060f481c086f7192432586471511065e8818b0d16b617b40b6819715f2006c5a383d11676562c2348b2d044e2c7c33991d9061611fc05d85ed2c66460c13c83f52616159438f838b0865065e0b68b5b032e0fb41bd419796b653540dc84f509ee065a1f6cb0d01762d6c0dc8b4d0bda2cb4338811907da431c59d8c7d10790fb65968b0d168e153c58f43d196b606e433991d90bda440c1908b0d02da12b42828b1f032e560cb2495cf0f210d4e1fd866713dd007628d801c8303440c0c04197961a2cec5a38b4d0f5e2c7a0c0c407032e06041f683af063249448d384f308662d1c58683f709060e641a9419796be06060c083ed080e2c2c3e98ab50ce211240cb8b4509c20c648d384332dd61f5408c87630ec21dec36984550c2e492a0cbc7d3156a11242fa93db09e619ec08c96eb1e7e42848b8819683030f4420383ed08921f4c0c0841f09d201c457e91710dc106061f6818116050f4620383ed08460f444b8440787da101c20d8b3b1602114c3e98aad023210bc2408b1288a72a0459d442f8c8a198c92587f70ef6114c1af83611a6d108e322963e880f0fb420d87d3080e0fb4923841a883f0464553441b87da2ce45af8449075e18c2203cab724d62c7a1f6d249165a0fb4a7d841b0fe245dc92884071621106eada8b10880f13cc3df8b2287db0fb49248b2a87db19149248b2500824adc57f438d9656491459c437bab6e2ada1a9c79507da2d3466d8b5a83034c143fd86d50fee1ea432284e1075e198c241868f05d6) (ReplayFast.packedGroup 6 0x2a9408c82b715da10a45738d13083210cc33d91a7182e0c2c0b681f9017620f425b835f02aa15b40d7859c88330d842f0800f0f7205b418c8cdc856f031cadb8aa503b62bbc1f48aeb09e64354928843302da2b9c007c1e10bc6003a063c1db15de0d2457b83e915d62bd40638aa52cfe5994573843309e61cf457640c786922bd41f4800103b62bbc57582b5056e2bb4063891d10ed0ade57a82b715f2136457442b786922bdc57c81db15de19141f48aeb2ba60adc3f8843322ee17c433d93db0831076e1a48af707d22bac2418af90a0a2b9c57484790d3e2bd4adb8aa510ee076a20ccae72c7a2bb21a4c34901522bd21f4c3e915cd105e2e489cc87d30fa4576841715ea4f745778af909aa19f460b816d0f8e273220bc3e915da25ac57c43e995f256b457a84bb2926133c8e48aef15d2193c1f48af72c9e597457343e9ab5a2bd41a4c3e915de0d24576910302da2be453486510b862b9a1f4caf906922bb420c842715d10d262fb83e915de27a4279834887d32b9c2fb850507f6105c881816d0176397c1f492772b5d1066574841915f6153424a85908a9b106457d85f70a9a06bc20d84f10b232b9c2c88aea8a9b2bec2dd8aed09b2153220cc64f0bee1a8488189e915ce05b42ed80bb08322bb491883f5035e12d220cca69220605b427984192cca43541858aa50e6610ca2c8c64f0bb616ecb524135822a0c5409a44bb8bee0eac1d28635133e2ea425d8b0312e22c542c88b4715de090c05d84e3018a28ac72d44bb8bee18d45d483a5133e0eac25d8ae915fa06043148562897717dc31a8ba9074a267c1d584bb15f22c340c0856309ba18c225dc5f717520e944cf84df215a12ec85546358b52431c2fb83a52c4518c605d80c51cba12ec72d4629818a522a082c10502290cde9a88b08841f06bc19b400b80161dac10746278436098c85c4065965e2d8c032862716922c8426c84e3167a48cc57d462796c6189626f8b2080cb1894590964f00c918965b186452ba61fdc3d487f90f821edc58785db165e189459e842b022a48cc278868515f631b48a28433275a094a312cb0f16c61914ae987f122ee489c5904065965e1a1c5b186450c4e2cf4032862515f605b4ada84e30fee15a43d48433275a2ae445481228c4f2c3c5b186450e0518965978b630c8a019457d95b50ff21f04587969b13c501965b192331692019458746238bda46ca30fc4b1162918767098e430a1a391230bc6a905a509462f1866f04a1114e3509320870f0e1c229907108763a72229c43d08723a821c3cc3320f90dee1479166843b08746e841438f9249dc12c412386f629b453b8a7914de050c53a8123038a1a7c535412394f2050c53a85bb14ee048c53d837b000229b4537848114ca21dc0638a6b18b229c20a1ca77070e29cc532837b14de046453695790ef21b4c0918a7b14f229b43f395b514e2050c534438794ca0dec537811914da29dc240866514f2048c53d850509be11e49ab81a103b50dee5358a790c2e29dc087837b12e229b4b278a7909be114c53a812314f631641c3445394f259745354387ab5a29c21bdca77024629ec536811527ba13d4538925121aa10cc53c8a6502da29d426c8c78824729b453b8a6502464194537412394ee29e443a887114ca197c35b810f08a64b2c538811512e2593c26f93432bae4cc496888d5100e2cc44ed87cb14ea16dc2e48721070e068c1bd8d33024605b230bc5c913890a0e33f8b5282870a0c0a14607a2621b422fed24126da14d22e9d4b5292e14d22e1c4d52ba61fe43e087650b760fec9fd8edf0c3e21aa145c399025d079e2f7828b03cd170685c861d215916d64d795828b4f266457d45918ac62bba16dc14705b5163e0a387e08b0b0d3493b88e6876308a438c83b10479160e0e6871900ea4eb40b642658c5209940ae817a8ae315c456f45658d46432c97b87b08aa7593c26896408a7b109c2148a84896312c4ad38c27211d0b6e97e867905b507be2ec89150bf907061d585b30c5a045424b80b103de448c52a811f038200c2118c801248208c4a354105a23213c408285648a5315cc56f81d68a3f4d64a2a818488cf11c4233451b8a36154a066c51f24ee03321bbd5b7003909de33689d8826b13c421591c90206551c13b4069862601a409a4349835e106a030c1af00c107e60938129010600ac0fc8566818f031c279853c853f18ccb12412d86320caca3041058c7e0a7c082812c866b0ddc19a8348822b13c427491190b0a13a488c81af09e20454a9c447385762aca0d6ca7f1fb5031e27884e929b2031c2fb84f12466160c0d68529222a11ca2c1d1c9240a13c41e680c78bee13a427892332232031c8798583243d161606390f306951596342878c8ac706040b640238b76008a2adc5f711ed153e9ad84328a930c44554454781f611e220ec0bb16110d0e268841d0c360d0a118c5ef04610936841824d1cd11516afb84cc8a7b00041a5453b96d63f2a037c06f1b490726069828481d30724074441f828a107a296cfb70865081e10a8207204514ae3fb8805259d11a6234869c8a0f17dc61242738a0e10ec58a423184621e943ac82728a2b0a7cade44f994c602ec5e844e7a73209b2264c4e309b62c4a1c1c43f070602b200fc6a7003d131e04d8332809f013c7d544b5878214d2258c4b12b4d)) (q (ReplayFast.packedGroup 6 0x3ff202ac05500ae016c11b8c00800b012412f939903ca001402c804b11c2090c08682dd207e373c09b96e31ff904de5c48048821b40dc6e48727046e02e65c48ff680930124810405183ca117c29988dd00a2449405c8add23f20aac2868ffc81d7012402584332c26240205cc45b1131002602a805700b6369c7cb91f900123e0200cc0b901d60c84197801916c62d245b0810d01d205cc3128418821b278c5b186450db21fe43e085c9169209e41bd846116b9006605c80eb026e0cac190832f04f2131c5b18b5d120223f44f18a7b0b764f4432887f90fee1eac38c87c10e62086c269821f24522d3c8fd81cd268a1f0c41090d90b2608ac11682391f060acc2bd813b0c0200649e0810d0395087e5b18b5d0b762d2413c87a30cb210cc37a85d7194a0d24300825b0ba2169a10dc137065e0c8419584c7061e4e4c17282090d3902e619580b901d604dc1928500832f4eb43f893e716a102e613c80b908b60a3c0cb8b5916b6277432f86450b920cda0cbc45b0bb2065c5af8a77160e16ec32892bb0cce2b7a0cbc5d922fe201c3e083e113c22a6c2df838a817304dc19583210172086c40186d3032e2d7c5ad854708a1086ea15935d16b1065e1b788cb0db2277205cc32f051e05b42f3933f100e200c39086d3032e09e45af89e10452095405c820908a1065e4b8836f02eb471c36c89d0829f278c53d8357169d03be1fe83fb16d903ae19080ef043e03bc0a7916710260cbc09b81970d0e0c8410480eb12e1053e0778321065e2c9c11e40ef826e065c19091a706560cbc13c828f249229143e9817506920b9415d86e9177245c4094802b01de46a493984510316053a0bacab313922adc3ed817515b1065e1958321065e09e40cb821b051e0a3492487d322062d145ac85bb06920b9453b93d10ff21f0410b8ac306920aeca36812884370c8410d821fa94e56dc14a832f069232a405f89ed11cd086e10d8b59043e277a075c6a706420cbc2d585a922ce03a40b7817313aa03ac43c885884370c848d3832b065e1a7403c8d4f04360f9c8838472843719cc8d3814712b23522104c34d288a03a20cbc19722062d7a0cbc19701362d7a0cbc32b04121a746a7819684132d6410f8a0882eb16fc32286d90fb61fe4a938abe829f3d647b18e7f1ede3d5c10482b92d9504de0a7813706420cbc0d693590c79053e03e8321065e18f49318840826f0cbc190863d026e0c84197814f2ce221020a7c321065e06b209bc321065e06b409b897102ea053c342811d023e0c84434832f07560ea425f803113662f1c877824a82eb10ac190832f02e9053e2158321065e053c0bac4cd0756463c12e414f826e25c4197817321e626ca09bc32b0649017e0b2817902fa05d41cf8079035e03ec197832d029e25c4255839507260e3c138821b0ea23de46e990691d7242ac84f90930de204dc025805e873f06bc0a784a302ca06bc23c849306460cb40be817919020e7c4fa86268acf46145944493864606bc1968479264a32040be8165073d11ee27e858088ef16ccad9447589ee599446d95ae853f0a7c9ed433b805600bc23b41f58b521a1423d847509260cec0fa856687a70f4c5bf8cb48afb3b0476b81891bd5153604692e6869f0d3c8e545258c6e2ffa26ac4df09aa2c4a290c7bb13ad00de01b8d82897759cc06041d3804e074a1f6c75d1fa505de2ec83fd1a4a05da1d8c6150b0d032e06595fe838f071c4ef423d847a15f4074423d964e52cc07096e711cd08ee1908032838f087c0b68b6116be0c4c53b86a30452177413e85bf21b61944a7287f9258a08ec38c87210f82186c33381c7047a35143be860107620fb210fc21f02d90fb6a3d83ed0afd087e13e84bb043e2d142df8a7716be4f443fc87c1042e2c2a25dc321006610a613e816c85434e646bc40478b76011a118c2a1043e493c3e991a70d4e0a3c6bf860f0a4208c4a35969f04de009ca0c43c1a146467485b42a1843e493c27985f529da469c44182a107822cb42148bb517f615cc602442988662d7c94e8b0c87830f045898b23160210cc94e8b38878316ec1e083dd963a316458543c1886616ec2b983dd2bba316457f42a196b22d6c59b843316122ca43bb8b1a843f220c10f85ed2b1216343e4927726da239a10fc2a1043e0f0425d8b368783220c28d83c10a4a050c42042a1843e2c2415081d687e70cbc01942a19106469c10f8b5b0bd20a8426c8b1a854305b4219841d16120fcc594421f910600048d384b7078212ec2a6867f2b1206bc29a80e9069a0a84b559359010a020c8d28d8d1a8e057c46280b30fd2111c5c68429043e531a2a6c883000212dc2a6458d910615360d78348897713cc36586cd0c6658aa1e0c4b71106146c1e0945302ce07e225bc5fd26da0f02214c1af07820ccc2fe834d2d5603a220ccfd7265e420a20bc11905da3c3a1f4c8b102550d262c680e883f303a49b78a4083b7031c57d81db154a0d2457a804515ee197c0fc843307d22b9a0fcc0c715f6177c0638afb15f2076c552834915ea011457b86450cbe07e21f4c683275a475ca4394cd02d90d260638afb15f229a432885d90b76076c55292bb1196199c56f845a856f197c4b641db95ce2be40ed8a6883f3105c95d41db8ca2031c57d866b082e4d42063c3e915d60d2457b866303b62bbc06385ed2b6e) (q (ReplayFast.packedGroup 6 0x2d6c02d84df16524c1c021877880e310949fa4063893a127c198405b80c62d7402d8b290cd21094038816d01022d6c327831501261fdc3f8877b21960212049cb5b26fa2772042c565232e0a64671843280e70bfc18a833305120a34039408180b6018c594842516ba2acc3358b5b0c9e1a849a388050ef64d8c5ac8a7526ce22d421992bd169501c60318b5d16b629d4a7489dc80c7016c5a18b5b00c6020459b820500e213cc274802f21aa58c4630837308662c241b0909d09c6031c1d293bb24ee05b420e8e568103016c594406380b62ca45a18b5b09b208c402d8b0906320c5c0d7922702da2acc3c7841d0bd219c408c877b2462159c1fa847d07f1016e0318081084e2d6c26c8b4300b62d743ff8b59092a596c584865905cd02062248b4316b62cdcabf84e9026a13c4a8c84e303ae49dc20e8e6680c702045ad84d91566016c03192270f261fec404931f15424ca450340819686045459b406380b62d6c9888bcc80b72d0c27a94fb21aa016c08a8b5b145a2cdc2198b0909b2489c1ce85390f221ff44ee405b80c62d0a02cc12b059e41aa02bd36d028500d601a9083064e279a006c01900ae0034197840d09da0ca429a4057809200342e7828f052a0c841978019081a0184276853522b24ff405f8291028e140cabb816f0f010126190804880ab308c5028c6317f900360068321051e0a5419780c301d1003600c817302d60034194828f16ea52cc58c400d86420064118832b051e0a4c197852f0a6a02c42098153001a1aa42818d471b1a04748d4835512ce34b42288c91070e044c676400d80320cbc297832b052614d405881530826180c302832104620a3c13c8789055a13c40069171044e317c11981bd005e111c1aa947f00aa114402b845b1386296c5238a350e2e29ea02bc31314f6278c57d8b4f0e2e2c8202ac28f01360c8453b8441070e3fd449f8bf48097279c20c403f8712448200bc0390a59002611891a723d619cc5228009002e00fc00084931496302c02782ff159e015c5ab403f8ce629148d380490d9e18e400b8009264a08c4ae280070b0a4db412481f9149e292425e81bf09be28f200bc05900aa012c01f8673148a469c31c8b57002e00fc024803304fa272200bc0550096005c01f80090ce629148f591a700b218e402d847f210240740f0824f158239941b087492135016e8f58b1a80b30154367405792b207fa02ac0090ce608c4249804f0d260bfc353858f092629142c2404f80320cca025d1a7086501261188018802f469c219803f001247ac1188049186a2f140008361002e428c040856f185d005e00491eb046230d400086730d92166c52291a70e920dcc1b8802f069e1a74a888c2f0ade005a024c009234e08c402484cf009e08c4024804b00aa1a742678b1509b2484c00486730d9216a41188bbb13fe0f04b5584ca80ab012c00491eb046211f40008bc318ee01462128b148097012426786a1001219cc36485a923d6469c11886a700960d84027805108fa000402a830f20b632044248b1506c6219426c84e3080a5adc54c8c19172a0a9c3a184cb02d23ab202ac0010b52166c58a84cf09c60d8c6a18b952d6e5212028c4cf13fe1a74040909b162a136421d8ead0292132c37f8c18809f0dcc6e09129005a1a749ef861e809300fc0048673148a47ac8d382310092420c85d804b06c2427c3a483731b8239a4017869d049e544480f40498462013c0248b14809f08c48f5804f193e0024339804b06c20144000856f01021a545c8864324ea01ea028d1eb04622d0a027c00923d608c458a84250092012c027805108fa09dc2758c1880a319b433991eb0462020434a8c2b0c5a4b7c43d80d515320a6c56d404f846247ac0048b150092012c3278425000216ec2b7808127f613ac60a404b978600042b78081177d0126327803f001219cc99291eb04621a9c0248bc30002574c3fc87b723361b3c55e40498c9e1a843ee85a50f661b4c96f877f2ba60a6460c8c2b0972212201fc673148a05b2004c673148a002401f832d0b0900fe1188019001219cc522833326da05945204011966e2c2458d8897169500261188019264a1174004832d0d3900263398a4506660bfc946928f004a03140744007a7de5a8a002c00924824db4002847d000e14cc46e40078092079400488e105b2031401380c300fe07ec9df924126da49dc29d87c9000e001423e804b0a1a013c7e181d300a100260048049063607dc07540098092099c121800704be4e640f29315001241348168dc31d4601545c48ff28013079498a804904ce09a4002847d04be4e6401f92f102420214041807d24c6030405393bf0012015c0c28011085a166202bc47d06b214ec2868c3c80130124121800704be4e640e98008807f079498a804904ce090c003800508fa097c9cc802b004a03fc060945b00fe038c0fe83590a764efc61e850d17120022003c00508fa012412f939903ca015c20382d1028a21149f7931511c200ac012810104ce5064060945b277e1a04071920f06b214ec0038c3d0a1a3f6a003c02b1a7a40b46e18f6b1f56013c092803f01263fca002c04903ca001415a82d100b64494003845f1b824eb43e4400780963aac82c804b0092001c02c93c9055602e202dc1e5224a01240f2800505a2418c15a800700b23acc9e482ab1712) (ReplayFast.packedGroup 6 0x75c59080cd161e02ec0b640cd9cd20334732410386ba040a086c185224a568c5908b2f09022d82082c16f02fe132c19c810389622c8207cc3470f0e5302076cccf2b1a1a240e740cd848e138c48d8baa819320c49ac85f8805706bc01584e9020a53c48e481030a6214bc24a84970cb603240e081d10445032601584e90a5e125c8e48103022a1a1424a9233085607d419d8531072a48141fa961d0512210418582d908ee071c2198573004639bc0f784f8805713a40158103004e0304071853080570f34081802b27964b6a05eccef01da1fca052c3cd24ee04aa04ecb5f0b7602661ee8b38801706bc005401f8992135c59d400b846608c404f81b10d4e007c04e86c3014a03240c29399001a087c054831f046e0264374800b105d026612f80b7013200a401282a3029210d4205400b8362003411b821f013a141428e86e9059a02f46798ce915c232544409581042635dc6a5837f087e002a064c23104665154052800d063227e407f40a582d6007c04f8d8d04660274052853528ce536c6a38535024a097c11982310362003410f8319021a45c41008149063e07640a9822500d9003e219800f1461029600f851d0147003407f401f8466027c1f3834b25fa007c05180f92cde0f32051c3e70696007c0a5823325fa20a4006925107ca0cda00fc01f04660f9c1a592fd105208c40069251012a31cc29180fe803f08cc1f3834b25fa08ac118809f1b1a0034928817302de0c7c0518c9524ee0334052801f0a7e271c6338e3d0ede084c1688b670706046a04fc09f035e027c2799251001a0954141823303620a7c1a5827125fa129c07f814b0a46490429f819529e212644e3816f023610fc57483bf18cd027e0d8829302ce13dc04f84bd001a087c054917112e205944ea94b5047a02a44b88831151a563204fc09f001a06c411e400f965a2adc0078b0c813f00340b384f7052606c404f80c90292043204fc00d013e07fc027863302fa094426540c98152196c4b8821f0d4e1b0c18c895103262e0c5d98b7114860fe480a91992499027e0b384f7043e4fbc04f80c91c4504b60ed8b4d068a2c7a04fc0a9043e57d406080c3004e027c0964193ab463cdc7ba936d032639920e5c2590c1a09720b3c16703960034319835682cf0a9c149820512e21034208831902ce0fa44d1441183960034319825109891036206831722e110360d8958a8817196c32042938362562c054847884b7168412d8292880f38acaf189c887f3191448543e78cfe072a1f2c07f01850a4e9028292822313943cb87990dee1bb49cd811087c3113459540578cca0a6c45480570fc90f5e190858087972d94b4843c183b6137466140238bae15cc01143b181a6035c6d443ad9a2e03fa1d5c45901fd0ea67eb8f3b031e420a1c7c70f034d0e2e29089d086d30da404641ef83de16242dd85bf13d604bc4e04011ac0200421c3d4a700210036006801086f717dc25b420f841e004205cc0b900210dde3118010810f021c0084283850600421b9c5f70b4d0dc62fb841a8383070400840a7814e004200dc01b00210d962548010803f007c0084361898e00421acc5f709690d5e2a28010869f11a4008434988e20042022c045002102a60548010817f02fc00840a18142004219bc36500210cc61e580108653238c008432799b600420a6c14d00210b9e2fb91a485cb46bc00842dda2f60042168c9b700210b3639d8010857717dc25942b98bee34d2156ccc700210a9e8b98010852b212c0084293934e0042148c2cd00210a3e2fb8b9684e309c4008428d8bee34ba144c5f7250909de2fb842084d332b4008425f8a96004212ac44500210946afb8010849f475c008424bad6a0042111c223002108f6b1980108473305c0084237ac4e0042119d3dd002108b68ab8010845757b4008421fab6e004210dd587002102c60588010840b535400841ffa3b20042044c089002107ee8f1801083ef485400841e7a3c200420f2d1ed0021075e8e78010839745f400841bf8bee443a0dec5ef002106c62f68010832f17ac00841698b9e00420a4c5cd002105162088010827710340084137882a004209ac40b0021049620980108227182c008410d8c12004207fc60f002103b626f8b1281bf124412840d58c92154a063d651156d021e04381e6817f029c1d640b9801a4782053c1b108cd028600695ee813b0ddc28d409b800a2f22049c6a904c50216268888e8103096c050405b835e01ca008c0111635015e35086d307621f62021c42708a500460088b5d00862acc02b80df13ba2d7402d8b5b09be193c0cb926880af016c5ae843116b5010e0088b5b00b62d745a0934280232d6c02d84df00862d648818009062e2acc008805701da2ca45849307001e1de421986d321e24b7c5a5405788ea01e41eb401180862d6400483171566440c076841d16b6002459b8b0923ca1e44390910301da17a418b830b00223164878858b231610ca021c04316b6016c282964f0c9e015c58484f708564adcae081da80af2d6c1f2805a80871a1c02d850508f2593c0408ab30cfe0c5c02192ef02da2c2402b8e6280870204559867f0d0e016c282847916b6137c59480430cc61414b2787790f3e1f94252850f0a22545408b818d07ea06840c782eb1522187483e82e3013a12f443f404396b6016c26f80428103))))) (q (q (q (ReplayFast.packedGroup 6 0x18c015839f0002038401080dd01fa094c01940fd8642459c10440e18bb2018c23e8cf70d72201440187a90da6038417593d116be192c34740e180c603749e8806880c7038407e80930ca204f44b680630cd2274a09ec39f0126038407e86510d42000423e89e316422cbc5878157169e04f429b81cd00e6134c55c807123e1055e32c87a3086610148e684d2827b00ac049800109d2278c0b6822904a62c3c2ed8b2f1642109407080fd0ca21a8424f847d169e053c29b862f05e61c540388433072e1c7455c8675292a0c3cb40935281fb03840008a7b14de19a44b6864f14d90386000839b073e11f4070807301fa2adc58f8c8f1659041ea04969d15a503f60008b6281c32d8c034cb2d13c22c34034816c81bb00ac274800108fa037497e812301c203f40838c4d082e304a083c68d100a1ea44548b5e81fb0384274802b01ba2ada070c5bb02061fc486580e10bb20652070c5bb02061fdc3d484e900560374091800108fa2d844548ab881bb0e7c18a8333027a499410440b58026000459e4013873e000425680b5002611e417a85032be608fc7ed81472cc652d491640b58002024c05a806314da527453740638bb20e7c2dd865129d2232c95d94eb02da0c2c3348cf7009e018c55540138002024c05a85bb08fa04e45d18b2f14f62c8448088fd169e4dfc92284d90f46318c359843302b2055c3fc87f70fe21c643b9956f22ee110c14e90cf0552165c00940b5833e278a04ac47903b60254291851d2172007e264801f163d025623c83211bd202d406e80950846032482a40dd812e02dc9d480252796388a064c0291b1a02dc63940b58a2e160204ac3df03dd024e0108151012602541ca83a10946147400d90b8812b0084051409380420544a6280a28043054401083a1012611e473a94df0a2e076c04a817103d1025601081510742024c23c832d0a2e0254175805980b218f204ac32d0a2e4bf41eb81ac8127054401083a1065a024c28b82010b020c84070884081270bfc349869102a200841d0832d012613bc3548893065616046ff80fc8127054401083a1000213ac195847a8043025401080b51a860e4c1ca8092816b0c1417f86930d2205441968201093a033c29880b50b620f7c2278185020e1d1c5cd409582a2129c1c994c50042024e19582048043054401084a7072653140ed8c87065a11e460d809306424e0418a8df3114a02541dc89ca8127076c643832d0a624ea4064402182a20cb41828021072a2614251851d0b450086195830505fe1a4c348802103b637cc0498201093a0374452958120aa00bc0fa859f1f9107d619c8d7a81bb0cb470d83bf0772376406e8e5f1abe224c0c68e4e81272c546a1809307260b040fa402183b6000428283fd08f20d8c6a182770d221a4c17f8375076a081c13c90ab03b60ff42de8b6909ba00843358ac8840f0cb45e381db07fa141470d8df31a0e42bc26e82630126185c1608e4f078a0eb2102c3df065a386c18f816f0756062c4ce4201893a014a0faca01075907be64381da83d342546eb83bb215907462948b46839f1964b3c413d81d204f447341c1884e13441ff404395722c840218432833f274ca4e89d083372c4c58a85c315f906562dd914f29122caa0c9cb6302cf076c0c98167161a158c59d88cf163d064e0ed856303b62d1c58690150ebe1f3cb4d89e0831f4d4c4f0416789e600aa0a5c315035e003408295c701df0bec19b40afa8e203bc83d40138b12004c37380ae8267043427d40ef81de0a3a08acc8b07fa0fec1658c5516d904460b4822c821b0434ac88115022225c404f800100120c7ca504111822a044425c809f00020fd4086813313a904f6a2a8e28826712e40bc86330e862a4a08ac10d022a046e0b292e6822b0fd408684eb013e00044ea8971021a13ac04f800107ea4b9c0b7874302d6204c881957b24ee20c4ac68273196d044608695c1021a0fd427594d30c6605bc3a186c6821b00f404f4105801a0cca07cc36506c103261048358815b13c4015406d9c36393c0c78458807713d4000800a802f06bc01584f109d203240568961024a01b4282810501d23eec9c0945507b6061407482d7001a08ec0738241197a00a40868355056a0b6472a824f192e118c00b84b10e0e49c45c780f90075041601584f10192515408b80ad00da0334354850502aa13048b896ab02de0f6c608800d008a0ccc11d8cf706160b6416a86bd192e190c40188090da61c140cf819b034e1c343958285050e02ec36c8b0c819302b4274825f00da033401584f1095a22fc7118831003633dc35e88030da6025c0f48c111062006cac68e230a0a05ac65b8133087604441e18103163d02b6274806d005613c428e81051c4620c44e5816f03d20ef40ed406d835e13a401584f1001a02b403689610ba617f4092813711ce0cc430640ad80564e640d7800d00660ec4354825b09e201b44b085d30bfa049409b8cbb0996090c19882672992081c65f833d050a118c00b95a30e5252f4056406d835e00ac9cc84f10192379c6f4827124c657ec036410d9406388a082c147055a5252056ceed1e763c8c6c9813d087202b2064c1af003600ac27886a90a3a127c064825b292a0ea413080fe82070dbc35640cd89d200ac278800b035e003407f8251024a14741a78105021a174c0b581030292) (ReplayFast.packedGroup 6 0x1fe43b286510b9253ac028876d0a8217649d68aa71556011c1fd819107e20d7c9f04051a32e10cc02880b902d2076a026c001161e00040078625009a076c007802d0b92018402380670fe5018602681db001e00b42e4865100c20884b2e806787ea0442030c001001e01340ed802d21b61fe43fd86d50f5611f4286806121b22d3c590964f21d22d844c88b2e80c3000486d87f122ee1fdc3d487f90f5617241a08061164200041a090db0fee1cc4328964f087a2d8415981c3039a2e145a74061800211f43109225167a578427580610a0205ac17c8b2080c3000427586a909a60c5414c86850856235c42f843300c22d3c424806680c3000426982a5116e01145b0404d8002003c01690db0ff21f042e4804d0eb6194427083c7256e1754a5281a307020184033cb612c9e2c82030c0ab0732436c3fc875b0b9216bc3e087650fe21a84030807b228a0d7c11a8d1911b210ca030c0011202090c022832709a62d3c019848711190146270865129d6465c974843303f62a9a016c001001e278c01680510fe2432c02bd19715bd01468e389d0809b09e410b800c809351c400681bd04da09bc0718080808301044e38173105101060b2817d134100b600089e31392273c98f88030da6003c0169282807700044f1402d89be2742010c0010a01003e000802d001e2d1c5a48aaf0c9a0084000803b005a2abc5a4816901722c0c4eb84330fbe00f60eb816c807729cc0ed8b47001e2c5460489d6805b29cc0008b47169200ec0b685e7005a2d1422d830113ad00ee016800f168e19342a18b450ae23334b4a89d6805b2d1c007804513ae436c3fc87ab0b0622dc219400f968e003c4b880450b7600b453986510d5a1fc48658b3f13ae00ec9d684330cce543201dc0450b76194435687f90f821c642ec816d04fa01d430081c32ac200f2007c00f12e100b60008b48801f2d1c59f800116920004557800f14e61944010cc3d29ad003e0008149064e002c5578b49001a079c0078651164a00340f38021146e2f04028814080432ccc0b6400f90c6284a005c67700f247f2004c4e12cee4c12000c001043e008400480010016027c05491ff1676003c224838724920c2c5188ab716be2c7c58689e12c9e13443249583073a02ec2f4822917e606dc3c887210eca592c12b901503c20cd2007c0090002027c00584fb24a2435400740218002002c01040098002002c0048021815225c2004c00101520024000809f09aa002c1b78021043e048c5858afd154e593c213805680430024000809f16010026000809f0016002433e80210c8a00b4589964f256e076c0b480010016027c589964f09aa087c0ff837702460fd42878aad06f21e82016c00103fe00b411c809f09aa05b43e389d0805b0004005964f18b20db42db83f506ed0086004867d000206c404f8b39163a47943c88765001a08e40b6901525fe076c1fa816902250026000800b013e13ec000800b08f2010485a400180920304000800904620c5c18c9277018a0dec012803b226e04aa004c02112e2353c00440219a9e0084004c1b900110086024800101820084016804d0a0e52d407184bb11cd01366a78021009a0304016806109f627540248001018205cc2758b8703b606043e440618092000406087b5028605cc18d81ca809b04341fd8067161900b6024800101820c5c18c92770c1a490409581331981008602480012732353c0608021063e0c5c18c927711c2490406180c5151601fc03e802503a604842038187009900866a7958f00c216ec08187fb0daa1fc48bb87f70ee60dbc04e80b509aa00849f989cf14d62bf4308964f247a467c99b80d5219e2c141fa818b06820e5c2e88cab20f9000606086a7000208c48d3804f069a03a4420841f2d5613dc13680948003000418c803308520c7c18c8325038e00b46a792a5137605b2000c319062e0c7c06080010d3a00cc0e380dd0ae610cc0708a51146209f44f040e186320c5c18587f702da09f44e480f51389037666791711ca900b62828319038e0c5c0b6827d005a2722020c04112e1030619180c1035606bc0be816501ba4db4900924921f2532c27d40dd82ca05f48d380c1035203dca1d80dd0fa6204c2d484cb012903760b291a7018207e427b9249012903060b2832324a259945cf936d03f102d626a864516262c04242965c812b08c40048971013a0254030964f02da19140cd4095813a25c4219806109aa15a2033c09d09aa12bc57f83b316010186586809d163e43ac59d402d856a043c0e2812306ce3122010c1db02ce1914b5387fb0daa1fc48bb87f90e42136c1fe81b327e6144c0c581890ac64fdc4e74013873e019c04a92fd16ea004c21683d5062a1f22009c095279604045ba92fd00c2024c033839f05b6004c199825d2726050c5fb9434802702549e5802d28ae008403092fd0cf2019c23e830b06420b6400985810ad60fd41f54095873e019c1e6812b035a0c8403394b50b010186033839f1bd2130c23c806700420e7c0a38b75298a18f4030809480cf008400085028027008400980b5186e2c4a010c00100421404010806700320d8ca6982770b01019e010836302ba0304010839f16ea000422a406394ee013c1858a79122229ea010c02101c2018c015851d0a0a0e7c00080dd01fa0ccc18e82b50066386c03385fa81c3)) (q (ReplayFast.packedGroup 6 0x1fe43e0800103b600ec0b6969b0221000600286452d221fc48bb802f0002000c07a809d23ca0442001c0ad0026260427686452d221fe43e085bb035e17f41ac83f5081e10240118601057e10cc13c819f0d0603b4001945505b254fc258402f800a04340178adf02ce008a017c10d000a0dbcb4887f90f5600bc05a803b0af202a2017c5d100020c5427681af007202b40279125023a047c0188059005e01546c6819908d651ac12e404f8ba20c5402f82fd009d017e0008315035e017ca8488e680bf00042768315035e378c02f9265296a01b202fc315035e0d32018c685015a13b418a81af224a047408f805902be00c40c281f10a2a0cac273405989da06bc0599159030a033cb3881ea80730004002831506de174427693ad0fae015402c8039009d016600981af05f60bf410c80cf0206156a02ad5430c560e8a027c40305be2e242a8403989da17449d696910fee1dec3fc87b7035e515401c804f016645640c283f502aa05740118054809f0c5408b817b05c207742ae80812af2048201cc1412d221fdc3d487f90f8213b42dd81af0c66197401c802b2ada15cc07081130eaa020201cc141062a13b41218103074a5254265854d00fa498ca8782790a5217fa002c0c116be00144f0400781762c32002c0010a0a16fc0028a9b062607448bf8807100a1f0456896070f520a040008505000a0c4c54d81d1021e197c3458a7906060bbc47c88f5062208bc0488713163e45fc40387b7100629e4087850503a20c0c17790c3165a02b49d68b3b0866541c2ae81b503c500162df865f0002222440388050f821ea458f8649000a0f8cb03830304061df41c28007035e141447a88f902da042c18a8fac800f29e4a718ab6800b22244028735100e1d9432f80010ae6001453c8433156e254c17696bb165a077405694bf29fa2cec586835f2bce05b2002c5291112201c39093531619000e199834d057e001a000c00300be000407e8005065a0ae41c8909500720cbc01990bd042a06ac0df90a101360a3485a8375075e41ac09f81791bae034c027885b1ef60584951404f81a60d6a002c00101fa35cc02f8003075e003c7ed81a300b2013c835823b042601fc7bd81891cda4e642cc80051bae0dd42ab407f8a0e003ca5a817302de0f344d980fb0a3d016600080fd00be1b7428382eb06120164a5a8d1507990006000800300be1aa40c3807f011e008407d84c1296a13ac36e8507001e0c2418f841913ce0d3423582d3083e196c1d1808d003200cca87824908b603140cd40018006017c0c3815b00fe023c01080fb296a13ac283800f009e000405281c68003000c0c3807f02d6013c02f808f004203eca5a84eb0a0e0c54000921f005a56344188cb708762c7a052d27301da10bc284846b194644e491c408f89d6003c1d389b280ff023c001405f800601fc02f808f82ca061a02fc07f001e03f40be805f0b8101fe007800300fe13ac07e8547134501fe007807f178d000ea38800f03b60ff400183b52156137458f407f8042003c07d89d48007003c0ed83fd28e216f4001824302fa3f3403f8cc11ee606240c590ad1cbe41ec00c8183004209ac1338315063e08ec6e6846d08d6325c2b6812320be023c393802d08ae08d40c9843307323e3a03fc1b1097a42b2001c17d099e003c05281db022a51c47e6807f0346069400c912502e6151c0198eb11ee6268c85381c701e60084b278489090653840b6846b033e1be4145827f000642620d8c0fd2159029600784eb01fa3f6c2a389a3248239b40c481731ef501fe052807f1981031e5888119018d031626f80c480c7030426f809c8003000403141ad80022e8a021c001008504560008114835300041b9419f80022dba0cdc0010575053e000814e80ab000402a4195800227d20c8c001146501960008064831b0004107406b800201aa09cc0010271061e00095e0830300044b34171800211020b3c00107b105660008d6082af00041294143800246ea0a0c0011b6904f600084d28267000418e412b80022cba090c001181d044e0008bca82230004587410d80022d82081c0010a05040600084fc81fb000427f40f780022ae207ac001167903ae0008a9481c7000452b40e18002308a06ec00115ad03560008bbc818b000453140c180022d8a05cc001150502d60008a7a815700044fd40a980022d3a04fc001183902760008b20812b00045db408180022ff203fc00119a501860de800d008e00b40078a7700c2019e11e81da80c325245354047801e00b40238045009a076cb6687f121964d0c532404d801a06f411e4047805a271400785d90b7600b40238433232e199c4038805094225b43f787650f821cd427086430c3229ac0ed889b042e0a04438804d239a2992026c001086615dc2ba800f07f6199c07585d90d0e0c4402694990e7e0b1416385592cd5013623e80010d2a18cc33b85012b8229c2023c5d90be619d40238807100a200c40487650e6a1b4c36a86d914d6190c309861907f64eb4a8e92c303ba0d7c1f88a6506220b1416482eb031a593434d4047a6864eb4532402d801e194401685c9009a53ac86d87f12196465c219804709be4eb45544051a1b61fc4865919700a210ca023d0db0fe2432c8cb84330ca21724a75804700a34eb455396211569011e86d87f12196465c21987fb0daa) (ReplayFast.packedGroup 6 0x439a87310e9a0a6c060866b008a2a6c00686a3169a073445a90d90496001c1758325165a464c0ee801303ca10ca009c00103c205b414a812c800f2d3432a829b056210dc58f4005800a03045af8ab70b5a593c58f4005800200344f082b5002a001c18a8033000a201c40287ab0e421d943d48b5f02da08a413d80130866157c5a68001029203042f3865f11ea003c58690150176076c12b84eb074a061c0ef95d91cd2055458f819d05e21f2c285943f07e1004e000822901821a8c0cb821b169a14dc2e2824f047a07740ed86d71619001e0098015001e008c842907b000e00841fb927713e1008e92080079c9a001c0b640138002003400a86a9037a004c00c804917120a84237882d1af1006600080fe802b03045af800f08b62c3400981db12322c7a009c00100990016060935d1019000e02280018002000c06040018006027400c8001000a000c09c84d90c9e16ec00986b3015202d43fb87a30085004e00c8013001e06bc0008109000a136400a800306560c7c0ab818120550066001803b000a136432785bb00061acc3fc800105fe04e400a816d015208a43d18433123e0442009c0030076000c0d696910ff21c6400a800102ae018c0b6814f091e01d432c8d2103510016000800500f2004a002c0010d9e005400180010032008c0d78109015a0d640c08133006a0c1c182800527de033c19581db0c0e138c0cf4023802a000c011832f02ae00ca011c00f002a00c40c0802f004500c600a8132805f003c2758faf28e20b0a011c9d5026649040254019802a000c07180ab04fa008c00c80328047000c06e801501c60c34055827d045200040d781090a5e03ac14d80df01c2008c00180dd000203ac14d80ab002a038c18689451626035404f9353039a1c748f840158006005407a80030b76027462c8110802b00bc0568003002900be0178030807302d444f80f4805f00e401781af0002042400185bb0d42016c009813d06b204ac02386b30ff21fdc3f88765016a044407b81190ce2013cabd809d196201c2027c01303b60b9c03d81271e6a32c42254047800606b201cc02f035e0004084801306b2013c00181db09c60272018c039005f003c00185bb006200bc1fe81db008e1ac43fb8773035a014c0c384eb02de04ac1ef83412a760272029c00f00260404035817d1345011e007802f07f6000c00784df012900be0188013001e011c01784cf00421ed2017c00f000616ec0174031801e000c2dd83f5008e00c40ed84e1005d011e009800f0b7600040d08165065a05f4a508195017900c61fa8013001e000c2dd80310026003c2758021136500c608089b3099e00be35887fb0daa0274874812a802b00b405a4005830204cc9f792412b09000e01780150a0a000400180050a49000e017801500061414588914f10061b4c2dd838b21b629b2002c04708b5000e002830b005e005400185251626001418580152856200c369802f000200c4029865900aa076c270924d0c2605da02ac0010cb213acaa1826480a700bc002830b2856200c36983ca8063001400a802f0a0a00040238132800b014c002802f0b7600540018b130f761fc4865845b28550016017801500620012029c02f002a00c6282804700010016018801508b650ac40186d3005e10ac02983fb0009014e0d0801508b600bc2ec937509c2046c0ed4031802a00bc000807908b6279c2a0402f8062004c01780358d3a0002018c0312856201c390803502da063c58640358002000c59d80350422196400a80312856202436a802f161a032c1e089f12ac2082c1a881bb011900d600a80312856201c3e08b4d0b7200d44d58723161900d60018b3b000219dc018942b100e17cc586824503b653f4ab189f103e60da2018c02f002a00040188b2d00f2278401a8b0d0b7e10cc1a981cf135500d654d93ad045d00c600a914f100a1dec3348001153619e4117830b005e1a8c53c8b1f094a109432b811705c62e6414c9537086500be00082ff15360c7c01780152856201c3e0803104f21414057818708b2000417f928f296a0cb41a64031802a17641f980332c120c840ed84eb006900be0018b3a802b003c00081af0062004c1ac8015021200bc027c40904ea1a72017c0310026005400081db005e1a74175804f22d2453c555404f900a200c39a86d32b6a2aa458889070a924d3201cc1af000204240114031802a000c0568a710ca20f3c0178aac802b000400185d914f22cec0568013165a005454d8ab7020e0a6c402873509224d3200ac001035e01cc034400380060054586402f80020bfc36783250025005600189e10b7e2c7c00a800f07f60e74097816d00061764b2b834308020704333822704f20c2c2a78a9a802b12b40d780150026040c1b840158002125434e802f0002000c17f8b1f14f2005455b402f80062c7c00081af092a0d6426b802f03b5000e25680010b76036c0ed80032caa470c267800f035e008c24a8359005f103c20480530d39008e0d78013020614ba002d3d114d5000e57e85d9259649543358667062605b46848432800300040018023056e0012001c0230006000400296910fe2432c8b480571569008e1b78004800700141b7816d00020014189884f2856000605a8001021a00141b796910fee1ea407b88a9013a12040324001821a0014322802f2d22))) (q (q (ReplayFast.packedGroup 6 0x2c1e183b7035e003400b80ff07ea001c17282b502da0af400a8019139e004458640198d4602ec36083ef0c361f1200ac001000a05b400d822913c252244ef4011a9d205b2005c001003203fc0028001000e052c002800100320054291834f0a320044005800724822104167818d22562d7a00ac019002e002c8928005003206bc00985f9000a0004003800b035e041416c80190de2004c128801d027629343ba801f002a42e200fc001000a001c1278297056a10bc85d82d7216641a402e803e803b0004051401980020032005c001001a002c00bc0050002001c17e80ee80170004002800b001a06bc009c001000e0b9492080fe801700040068005035e002a008c0050002149c07f400b8002001407f80410a3220c2003c001000a001c0a6801b069e024c05f8089001643cca5a804080170004002814d035e0d2400d92fd02c5001e0008005035e028400680ff000e041400580110026001400e9315030a039c012928c802700140d7800711ce004600080050142005c0028001000e003407f813724c609a405081db003e00440a1801280230014000800d000e03fc09b800b24c609a40d78105003a02840ed801f002201dc97c821b05d24a3c0b58019005900460028001001a001c05081db003e06bc07f800b020a4a3c0b58019026e498c1348a31143e06443288ceb002100660008005003a04dc056802280170004002800d035e001c08280ff0142076c125802b0696148c0a8821d05ba1984078801f00ee05b2003c31f000a000405081af00164ea400680ff149a001c1a585230056076c00f83ec80230bdc529400b8002001400881af001a03fc003834b0a4600ac18580a103b6007c00986510b8e1acc3fb87f10e62432c0b6800b0132339c17682af0076326c8124011800a00040d7800d01fe001c1a58523005602840ed81d70b3e052432d801f01b20104a5a8162800f0004002800d01fe049405081db035e007428e831f0266090c0eb859f029200bc00894b504ce51ac0c28029004e022c151931505a20764098865b06d6001c3ba801f015a006406980d70aaa362c6d183e11b3d006607280d11aae3652003c0050002001c6878977001a325c0d780191bea358c36f8b8f0dd63e44a258d9c803300140008007001a325c0d7801924e21cb41c78fb0802300140038001063e04cc01781d70292090c00680ff0a3a092c05081af00221dbc5c481d5006204c4019816b15c20a14396870f034e355401b8e1524e20e241be849b091a3efa019c00500020c7c00680ff0a3a06bc099802f04960044018813103ae05245c481d5003a049412880a118e6054c058808703da00cc08194c3011a13041ae833e806700140038001001a092c0998011006206bc3b781d70292090c00e80ff024a04dc05081db015a03241aa801f0ac201bca9681a729620722018c0050266007498a8c73243e45c404180ad08d6351c9f081fc805f001400081d70292167c0de800d01fe007409281370496028452693a902fe039c1948011004a0a8c5c4865b005e1194094846d0c8100be00080050142076c0d7882f19e622046bb801f055610fc05680c70af900b60b6802d007204aa016c5c72b7e0e32011cde324c6076c00f88268043171c2e589e0803300041068284802b051c22e94950205004e0608a311676278458685cb0f4d003eaa280048013005c08140078a0a00160098007000a002458585e506de29dc4ef85c90db24d443f8866b219601440b886be8013000400780050012004c322800d002a0ccc185935d10061b4c0ba40158002003c0028009002600540ed81690c8a003417580192c42201440187a90da603fc0eb881f026a051423e82bf063e33ac36c899713cd0066000800f000a0024009801503b605a400089cf0b9256fc01e40158002197c322800d006613842e3924d129214ac9688a3f0ff21fc43d4830b0e32432c19988c3118e1ae44e782eb0b26179c40f96670029004e00280130c8a00ec36c87f90b9202d4088800f005a05b44c580bb0452076c9eb80f5030e018caf240158912122c9294013800e0432004c001000a0024030802d0342003c00981db0baa02e2009c001009a0026000816d001a003c00280330356030c0048179064605940be8249049a2e24270900302b2076a004c001001206f40b689cf017600ec0d580c308b60c8c726400980020684003800d000a003c00c83f500ce00244ef400b956a339c07b40078002002c00a832d000200140078015060e0c1400380a30522076c2708045002606048414013863e0052003c001002a0c14183800d000e0a4407f40078002001c277800d002a03fc12888691bfe490418f80e8800f000400a8305060e0034049801309de094400380212b51004e27581010025002e0058004802b1a7403c8001001a1a7407f804507920d8400a816903ae04ca00ac0010d3a0034b3080fe801700b403080b4800b000400680050182003c011801500160c2c5af8b1f0cbe121445c95cb0109008e0028b3b0002011455b8a790002003c06080451536165458f4015800a2cea009c001001e268c4d9829109dd002e0608b0d167616d458f400793fe024c640400594f20004002804513c22adc0608007100a4c7c586400780020304022800d0d52001c0fb832701fe002c54b813302da2c34010886e800f) (ReplayFast.packedGroup 3 0x6bc050801701fe00440bf80130002001428e8009000a076c00584cf000e02b400784c907a612c458f40138002001400680ff026e028400880b7004a025c0d78017020a004c00381db0016133c015852f10520b649d0824f12960f42008c001000a003407f8017035e004c08280a103b6002c26780070022005400c85550a3a00ac63382d9028e093c28f845f07a236c46ea85591b91006600280010016006c0d78007001a005c17280a103b603fc1fa801d02da2d7c4ef8b0b0b8e08a41cc8018803b179451c40158002001400a800a80230014000800b0022005606080a103b6136c06680f48023000400280a103b6)) (q (ReplayFast.packedGroup 2 0x64008800106ca0012004c011000a0064004800101f100660088001014e0012001c0030021005e00880050002006a00ac011000a00040a64011800e004c00680110016522453b40138042076c00280010141004600785e50019003e0038a6a801b001c05a400b800e29e2004c1af0009001e0008005001a) (q (ReplayFast.packedGroup 1 0x6400080890009000e001802b0009000e00d8015000e14f40038003001a002c0078013002e0024acf8c590cd6299a00dc00714e1002618580088033) (ReplayFast.packedGroup 0 0x30022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29389 : (runProg 6 (evenMask 217) (s29389,get4 s29389 0) p29389).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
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
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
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
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h29 h47 h64 h78 h94 h96 h103 h106 h116 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u78 Z1529 78) 94) 96)
  have u90 := (R u96 (R u94 (R u78 Z1538 78) 94) 96)
  have u86 := (R u96 (R u94 (R u78 Z1540 78) 94) 96)
  have u126 := (R u96 (R u94 (R u78 Z1542 78) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29389 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3881,(R (R Z7563 u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z969,(R (R Z5176 u86 86) u126 126),Z969,Z969⟩,⟨Z2052,(R (R Z5784 u106 106) u126 126),Z2052,Z2052⟩,⟨(R Z2883 u64 64),Z6921,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z170 68),(R Z4277 u90 90),(R (R Z7790 u64 64) u128 128),(R u68 Z170 68)⟩,⟨Z1198,(R (R (R Z5371 u90 90) u103 103) u126 126),Z1198,Z1198⟩,⟨Z2245,Z6082,Z2245,Z2245⟩,⟨(R u121 Z3039 121),Z7071,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4419 u29 29) u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1429,(R (R (R Z5534 u29 29) u93 93) u103 103),Z1429,Z1429⟩,⟨(R (R Z2452 u79 79) u103 103),Z6414,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3424,(R Z7235 u47 47),Z3424,Z3424⟩⟩,⟨⟨(R u94 (R u78 Z697 78) 94),Z4652,(R u94 (R u78 Z697 78) 94),(R u94 (R u78 Z697 78) 94)⟩,⟨(R u4 Z1833 4),(R Z5671 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2690,(R (R Z6730 u64 64) u128 128),Z2690,Z2690⟩,⟨Z3725,(R Z7408 u47 47),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4153 u86 86),(R (R (R Z7631 u47 47) u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u68 Z1010 68),(R (R (R Z5225 u29 29) u93 93) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2082,(R Z5830 u126 126),Z2082,Z2082⟩,⟨(R u57 Z2928 57),(R (R Z6945 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z214 65),Z4324,(R (R (R Z7831 u47 47) u64 64) u128 128),(R u65 Z214 65)⟩,⟨(R u121 Z1277 121),(R Z5414 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2289 u106 106),Z6170,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7141,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4508 u126 126),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R (R (R Z5550 u29 29) u93 93) u106 106),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨Z2489,(R Z6486 u116 116),Z2489,Z2489⟩,⟨Z3540,(R Z7269 u47 47),Z3540,Z3540⟩⟩,⟨⟨Z758,Z4692,Z758,Z758⟩,⟨(R u53 Z1891 53),Z5698,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2740 117),Z6787,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3760,(R Z7442 u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4206,(R (R Z7681 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1102 u30 30),(R Z5270 u106 106),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2157,(R Z5860 u126 126),Z2157,Z2157⟩,⟨(R u121 Z2945 121),(R (R Z6991 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R Z4376 u29 29) u93 93),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1355,(R Z5460 u103 103),Z1355,Z1355⟩,⟨Z2334,Z6266,Z2334,Z2334⟩,⟨(R Z3237 u47 47),Z7174,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4556 u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1712,(R (R Z5567 u29 29) u93 93),Z1712,Z1712⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6598 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3586,(R (R (R Z7292 u64 64) u116 116) u128 128),Z3586,Z3586⟩⟩,⟨⟨Z859,(R (R Z5071 u86 86) u126 126),Z859,Z859⟩,⟨Z1943,(R Z5733 u103 103),Z1943,Z1943⟩,⟨(R u53 Z2758 53),Z6850,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3799,Z7470,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z4240,Z7723,(R u4 Z151 4)⟩,⟨Z1163,(R Z5310 u126 126),Z1163,Z1163⟩,⟨Z2225,Z6002,Z2225,Z2225⟩,⟨(R u57 Z3001 57),Z7027,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4397 u29 29) u93 93),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1389,(R Z5501 u126 126),Z1389,Z1389⟩,⟨Z2362,(R (R Z6346 u64 64) u128 128),Z2362,Z2362⟩,⟨Z3355,Z7195,Z3355,Z3355⟩⟩,⟨⟨(R u78 Z679 78),Z4599,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1782,(R (R Z5585 u29 29) u93 93),Z1782,Z1782⟩,⟨Z2658,Z6674,Z2658,Z2658⟩,⟨Z3682,(R (R Z7342 u64 64) u128 128),Z3682,Z3682⟩⟩,⟨⟨Z935,(R (R (R (R Z5113 u29 29) u86 86) u93 93) u126 126),Z935,Z935⟩,⟨Z1973,(R Z5764 u106 106),Z1973,Z1973⟩,⟨(R u53 Z2818 53),Z6895,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3854,Z7493,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3885,(R Z7576 u116 116),(R u1 Z10 1)⟩,⟨(R u4 Z978 4),(R (R Z5190 u86 86) u126 126),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2067,Z5802,Z2067,Z2067⟩,⟨(R (R Z2907 u116 116) u128 128),Z6928,(R (R Z2907 u116 116) u128 128),(R (R Z2907 u116 116) u128 128)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4291 u90 90),(R Z7801 u116 116),(R u68 Z174 68)⟩,⟨(R u96 Z1213 96),(R (R Z5376 u90 90) u106 106),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2259,(R (R Z6100 u64 64) u128 128),Z2259,Z2259⟩,⟨Z3072,(R (R Z7081 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨Z436,(R Z4474 u106 106),Z436,Z436⟩,⟨(R Z1444 u90 90),(R (R (R Z5538 u29 29) u93 93) u103 103),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨Z2467,Z6426,Z2467,Z2467⟩,⟨Z3470,Z7244,Z3470,Z3470⟩⟩,⟨⟨(R u15 Z707 15),(R Z4668 u126 126),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u4 Z1838 4),Z5680,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2724 53),(R (R Z6747 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3732,(R Z7421 u116 116),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4167 u86 86),(R (R Z7642 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u53 Z1027 53),(R (R Z5229 u29 29) u93 93),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u57 Z2095 57),Z5838,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2932 121),Z6965,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z228,Z4333,(R Z7837 u47 47),Z228⟩,⟨Z1296,(R (R (R Z5421 u29 29) u93 93) u106 106),Z1296,Z1296⟩,⟨Z2293,Z6186,Z2293,Z2293⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7151 u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4524 u103 103),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u96 Z1640 96),(R (R Z5555 u29 29) u93 93),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2498,(R (R Z6492 u64 64) u128 128),Z2498,Z2498⟩,⟨Z3547,(R Z7275 u47 47),Z3547,Z3547⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4700,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u117 Z1914 117),(R Z5705 u126 126),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2744 117),(R (R Z6792 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3778,Z7457,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4213 u106 106),Z7697,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1134,Z5278,Z1134,Z1134⟩,⟨Z2189,(R Z5869 u126 126),Z2189,Z2189⟩,⟨(R u57 Z2949 57),(R Z7006 u47 47),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4380 u29 29) u93 93) u103 103),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1367,(R (R Z5471 u106 106) u126 126),Z1367,Z1367⟩,⟨Z2345,(R (R Z6290 u64 64) u128 128),Z2345,Z2345⟩,⟨(R Z3259 u128 128),Z7180,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4566 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1735,(R (R Z5571 u29 29) u93 93),Z1735,Z1735⟩,⟨Z2582,Z6630,Z2582,Z2582⟩,⟨Z3635,Z7299,Z3635,Z3635⟩⟩,⟨⟨Z877,(R (R (R Z5088 u29 29) u86 86) u93 93),Z877,Z877⟩,⟨Z1949,(R (R Z5745 u103 103) u126 126),Z1949,Z1949⟩,⟨(R u53 Z2762 53),(R Z6866 u47 47),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3808,Z7475,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4245 u126 126),(R (R Z7729 u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z1174,(R (R (R Z5328 u29 29) u90 90) u93 93),Z1174,Z1174⟩,⟨Z2232,(R Z6022 u116 116),Z2232,Z2232⟩,⟨(R u57 Z3011 57),(R (R Z7033 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4404 u29 29) u93 93),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1393,(R (R (R Z5522 u29 29) u93 93) u106 106),Z1393,Z1393⟩,⟨(R u78 Z2378 78),Z6358,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3373,(R Z7199 u47 47),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z683 78),Z4606,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1805,(R Z5659 u103 103),Z1805,Z1805⟩,⟨(R Z2662 u116 116),(R (R Z6686 u64 64) u128 128),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3690,Z7366,Z3690,Z3690⟩⟩,⟨⟨Z945,(R Z5137 u86 86),Z945,Z945⟩,⟨Z1984,(R Z5768 u106 106),Z1984,Z1984⟩,⟨(R u53 Z2822 53),Z6902,(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3861,Z7506,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4126 u86 86) u90 90),Z7601,(R u1 Z15 1)⟩,⟨(R u4 Z986 4),(R (R Z5198 u90 90) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2072,(R Z5814 u126 126),Z2072,Z2072⟩,⟨(R (R Z2911 u116 116) u128 128),Z6935,(R (R Z2911 u116 116) u128 128),(R (R Z2911 u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4303 u90 90),(R Z7812 u47 47),(R u1 Z181 1)⟩,⟨Z1218,(R Z5383 u90 90),Z1218,Z1218⟩,⟨Z2268,Z6136,Z2268,Z2268⟩,⟨Z3088,Z7120,Z3088,Z3088⟩⟩,⟨⟨(R Z462 u14 14),Z4490,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u15 Z1572 15),(R (R (R Z5542 u29 29) u93 93) u106 106),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R (R Z2477 u47 47) u64 64),(R (R Z6446 u64 64) u128 128),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3491,Z7259,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z713 15),Z4682,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u68 Z1857 68),Z5687,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2728 53),(R Z6761 u47 47),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3738,Z7426,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4182 u86 86) u126 126),Z7660,(R u65 Z34 65)⟩,⟨(R u117 Z1065 117),(R (R (R Z5233 u29 29) u93 93) u126 126),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u121 Z2126 121),Z5843,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2936 121),Z6973,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z254 u14 14),Z4346,(R Z7843 u47 47),(R Z254 u14 14)⟩,⟨Z1312,(R (R Z5426 u29 29) u93 93),Z1312,Z1312⟩,⟨(R Z2318 u47 47),Z6217,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7162 u64 64) u128 128),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4540 u103 103),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1649 96),(R (R Z5559 u29 29) u93 93),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2504 u128 128),Z6509,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3566,(R Z7280 u47 47),Z3566,Z3566⟩⟩,⟨⟨(R u96 Z803 96),(R Z4716 u126 126),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1928,(R (R Z5709 u103 103) u106 106),Z1928,Z1928⟩,⟨(R u117 Z2749 117),(R Z6815 u47 47),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3784,Z7461,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4218,(R (R Z7704 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1151,Z5285,Z1151,Z1151⟩,⟨(R Z2212 u47 47),Z5958,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2953 57),(R Z7013 u47 47),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4386 u29 29) u93 93),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1375,Z5478,Z1375,Z1375⟩,⟨Z2349,Z6306,Z2349,Z2349⟩,⟨Z3317,(R Z7185 u47 47),Z3317,Z3317⟩⟩,⟨⟨(R u68 Z592 68),(R Z4576 u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1744,(R (R Z5577 u29 29) u93 93),Z1744,Z1744⟩,⟨(R Z2608 u116 116),(R Z6646 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3644,(R Z7304 u47 47),Z3644,Z3644⟩⟩,⟨⟨Z894,(R (R (R (R Z5105 u29 29) u86 86) u93 93) u106 106),Z894,Z894⟩,⟨Z1962,(R (R Z5752 u103 103) u126 126),Z1962,Z1962⟩,⟨(R u117 Z2785 117),(R (R Z6877 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3827,(R (R Z7482 u64 64) u128 128),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z4257 u29 29) u90 90) u93 93),Z7772,(R u68 Z162 68)⟩,⟨Z1178,(R (R (R Z5332 u29 29) u90 90) u93 93),Z1178,Z1178⟩,⟨Z2236,Z6034,Z2236,Z2236⟩,⟨(R u57 Z3015 57),Z7037,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4410 u29 29) u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1410,(R (R Z5526 u29 29) u93 93),Z1410,Z1410⟩,⟨Z2428,Z6377,Z2428,Z2428⟩,⟨Z3382,Z7220,Z3382,Z3382⟩⟩,⟨⟨(R u78 Z687 78),(R Z4613 u126 126),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R Z1816 u103 103),(R Z5663 u106 106),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2668,(R (R (R Z6706 u47 47) u64 64) u128 128),Z2668,Z2668⟩,⟨Z3707,(R Z7385 u47 47),Z3707,Z3707⟩⟩,⟨⟨Z954,(R (R (R Z5155 u86 86) u106 106) u126 126),Z954,Z954⟩,⟨(R Z2002 u47 47),(R Z5774 u106 106),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u117 Z2843 117),Z6908,(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3873,(R (R Z7521 u64 64) u128 128),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4142 u86 86),(R (R Z7617 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u68 Z999 68),(R Z5207 u90 90),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2078 u103 103),Z5819,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u57 Z2918 57),Z6941,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4311 u90 90),(R (R Z7822 u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1235,(R Z5399 u90 90),Z1235,Z1235⟩,⟨Z2276,Z6150,Z2276,Z2276⟩,⟨(R Z3101 u128 128),(R Z7126 u116 116),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u15 Z512 15),Z4499,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u96 Z1588 96),(R (R (R Z5546 u29 29) u93 93) u106 106),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2482,Z6471,Z2482,Z2482⟩,⟨Z3531,(R Z7263 u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u15 Z722 15),(R Z4686 u126 126),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u53 Z1874 53),Z5692,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2736 53),(R (R Z6778 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3746,(R (R Z7433 u64 64) u128 128),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4190 u90 90),(R Z7671 u116 116),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1097 u30 30),(R Z5265 u103 103),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2147,(R Z5852 u126 126),Z2147,Z2147⟩,⟨(R u121 Z2940 121),(R Z6980 u116 116),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z281,(R Z4362 u126 126),(R (R (R Z7850 u47 47) u64 64) u128 128),Z281⟩,⟨Z1346,(R (R Z5430 u29 29) u93 93),Z1346,Z1346⟩,⟨Z2322,(R Z6226 u116 116),Z2322,Z2322⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7169 u64 64) u128 128),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4546 u103 103) u126 126),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u65 Z1694 65),(R (R Z5563 u29 29) u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6530 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3579,(R Z7287 u47 47),Z3579,Z3579⟩⟩,⟨⟨(R u65 Z843 65),(R Z4729 u126 126),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1935,(R Z5722 u103 103),Z1935,Z1935⟩,⟨(R u53 Z2754 53),(R (R Z6828 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3791,(R Z7465 u47 47),Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4230,(R Z7715 u47 47),(R u4 Z146 4)⟩,⟨Z1156,(R Z5296 u126 126),Z1156,Z1156⟩,⟨Z2219,Z5978,Z2219,Z2219⟩,⟨(R u121 Z2974 121),(R (R Z7021 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4393 u29 29) u93 93),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1384,Z5489,Z1384,Z1384⟩,⟨Z2354,Z6330,Z2354,Z2354⟩,⟨Z3341,Z7190,Z3341,Z3341⟩⟩,⟨⟨(R u15 Z614 15),(R (R Z4581 u106 106) u126 126),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R Z1762 u106 106),(R (R Z5581 u29 29) u93 93),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2623,(R Z6662 u47 47),Z2623,Z2623⟩,⟨Z3671,(R (R Z7331 u64 64) u128 128),Z3671,Z3671⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R (R (R Z5109 u29 29) u86 86) u93 93),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1968,(R (R Z5759 u106 106) u126 126),Z1968,Z1968⟩,⟨(R u53 Z2808 53),(R (R (R Z6883 u64 64) u116 116) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3835,(R (R Z7486 u47 47) u116 116),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4270 u90 90) u103 103),(R Z7784 u47 47),(R u68 Z166 68)⟩,⟨Z1182,(R (R (R (R Z5338 u29 29) u90 90) u93 93) u126 126),Z1182,Z1182⟩,⟨Z2240,Z6054,Z2240,Z2240⟩,⟨(R u121 Z3029 121),(R Z7050 u47 47),(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4415 u29 29) u93 93) u126 126),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1420 u32 32),(R (R (R Z5530 u29 29) u93 93) u126 126),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2448 u103 103),(R Z6394 u116 116),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3417,Z7227,Z3417,Z3417⟩⟩,⟨⟨(R u94 (R u78 Z692 78) 94),Z4624,(R u94 (R u78 Z692 78) 94),(R u94 (R u78 Z692 78) 94)⟩,⟨(R u4 Z1825 4),(R Z5667 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2677,Z6719,Z2677,Z2677⟩,⟨Z3718,(R (R Z7394 u64 64) u128 128),Z3718,Z3718⟩⟩,⟨⟨Z964,(R (R Z5170 u86 86) u126 126),Z964,Z964⟩,⟨Z2033,(R Z5780 u106 106),Z2033,Z2033⟩,⟨Z2866,(R Z6914 u47 47),Z2866,Z2866⟩,⟨Z3877,(R (R Z7551 u64 64) u128 128),Z3877,Z3877⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3882,(R (R (R Z7565 u47 47) u64 64) u128 128),(R u1 Z7 1)⟩,⟨Z970,(R Z5179 u86 86),Z970,Z970⟩,⟨Z2053,(R Z5785 u106 106),Z2053,Z2053⟩,⟨Z2895,Z6923,Z2895,Z2895⟩⟩,⟨⟨(R u68 Z171 68),(R Z4278 u90 90),(R (R Z7793 u64 64) u128 128),(R u68 Z171 68)⟩,⟨(R Z1203 u32 32),(R (R Z5372 u90 90) u103 103),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2248,(R Z6092 u47 47),Z2248,Z2248⟩,⟨(R u121 Z3040 121),Z7077,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4420 u29 29) u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1430,(R (R (R Z5535 u29 29) u93 93) u103 103),Z1430,Z1430⟩,⟨(R (R Z2453 u79 79) u103 103),Z6418,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3430,(R (R Z7237 u64 64) u128 128),Z3430,Z3430⟩⟩,⟨⟨(R u94 (R u78 Z698 78) 94),Z4656,(R u94 (R u78 Z698 78) 94),(R u94 (R u78 Z698 78) 94)⟩,⟨(R u4 Z1834 4),Z5673,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2692,Z6734,Z2692,Z2692⟩,⟨Z3726,(R (R Z7410 u64 64) u128 128),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4160 u86 86),(R (R (R Z7632 u64 64) u116 116) u128 128),(R u65 Z27 65)⟩,⟨(R u68 Z1013 68),(R (R Z5226 u29 29) u93 93),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2083,Z5831,Z2083,Z2083⟩,⟨(R u57 Z2929 57),Z6953,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4328 u103 103),(R (R (R Z7832 u64 64) u116 116) u128 128),(R u65 Z218 65)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5417 u90 90) u126 126),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R Z2290 u106 106),Z6174,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7142 u47 47),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z541 u79 79),Z4510,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u96 (R u94 Z1635 94) 96),(R (R Z5551 u29 29) u93 93),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨Z2491,(R (R Z6489 u64 64) u128 128),Z2491,Z2491⟩,⟨Z3542,(R (R Z7271 u64 64) u128 128),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z765 15),Z4694,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u117 Z1903 117),Z5699,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2741 117),Z6788,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3762,(R (R Z7443 u64 64) u128 128),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z88,Z4208,(R (R Z7684 u64 64) u128 128),Z88⟩,⟨Z1129,(R Z5274 u106 106),Z1129,Z1129⟩,⟨Z2159,(R Z5862 u126 126),Z2159,Z2159⟩,⟨Z2946,Z7003,Z2946,Z2946⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R (R (R Z4377 u29 29) u93 93) u103 103),(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨Z1358,(R Z5461 u103 103),Z1358,Z1358⟩,⟨Z2336,Z6270,Z2336,Z2336⟩,⟨Z3256,Z7176,Z3256,Z3256⟩⟩,⟨⟨(R u68 Z577 68),(R Z4560 u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1720,(R (R Z5568 u29 29) u93 93),Z1720,Z1720⟩,⟨Z2560,(R (R Z6600 u64 64) u128 128),Z2560,Z2560⟩,⟨Z3613,Z7295,Z3613,Z3613⟩⟩,⟨⟨Z864,(R Z5072 u86 86),Z864,Z864⟩,⟨Z1944,(R Z5734 u103 103),Z1944,Z1944⟩,⟨(R u53 Z2759 53),(R Z6853 u47 47),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3801,(R Z7471 u47 47),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4242,(R Z7724 u47 47),(R u4 Z152 4)⟩,⟨Z1165,(R Z5312 u126 126),Z1165,Z1165⟩,⟨Z2226,Z6006,Z2226,Z2226⟩,⟨(R u57 Z3002 57),(R Z7028 u47 47),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4398 u29 29) u93 93),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1390,(R Z5504 u126 126),Z1390,Z1390⟩,⟨Z2365,(R (R Z6348 u64 64) u128 128),Z2365,Z2365⟩,⟨Z3357,Z7196,Z3357,Z3357⟩⟩,⟨⟨(R u78 Z680 78),Z4600,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1787,(R (R (R Z5586 u29 29) u93 93) u126 126),Z1787,Z1787⟩,⟨Z2659,(R Z6678 u47 47),Z2659,Z2659⟩,⟨Z3683,(R (R Z7352 u64 64) u128 128),Z3683,Z3683⟩⟩,⟨⟨Z938,(R (R (R Z5114 u29 29) u86 86) u93 93),Z938,Z938⟩,⟨Z1974,(R Z5765 u106 106),Z1974,Z1974⟩,⟨(R u53 Z2819 53),(R Z6899 u116 116),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3858,(R (R Z7500 u64 64) u128 128),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3914,(R (R Z7577 u64 64) u128 128),(R u1 Z11 1)⟩,⟨(R u4 Z980 4),(R (R Z5192 u86 86) u126 126),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2068,Z5807,Z2068,Z2068⟩,⟨(R Z2908 u116 116),(R Z6929 u47 47),(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨Z175,(R Z4294 u90 90),(R (R Z7802 u64 64) u128 128),Z175⟩,⟨Z1215,(R (R Z5379 u90 90) u106 106),Z1215,Z1215⟩,⟨Z2261,Z6106,Z2261,Z2261⟩,⟨(R Z3073 u64 64),Z7107,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z440,(R Z4476 u106 106),Z440,Z440⟩,⟨Z1553,(R (R (R Z5539 u29 29) u93 93) u103 103),Z1553,Z1553⟩,⟨Z2469,Z6430,Z2469,Z2469⟩,⟨Z3471,(R Z7245 u47 47),Z3471,Z3471⟩⟩,⟨⟨(R u15 Z708 15),Z4674,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u68 Z1848 68),Z5681,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2725 53),Z6749,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3733,(R (R Z7422 u64 64) u128 128),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4174 u86 86),Z7656,(R u65 Z31 65)⟩,⟨(R u53 Z1030 53),(R (R Z5230 u29 29) u93 93),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u121 Z2121 121),Z5839,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2933 121),Z6967,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z244,Z4336,(R (R Z7839 u64 64) u128 128),Z244⟩,⟨Z1302,(R (R Z5422 u29 29) u93 93),Z1302,Z1302⟩,⟨(R Z2294 u106 106),Z6190,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R Z3179 u64 64),(R Z7155 u47 47),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z546,(R Z4528 u103 103),Z546,Z546⟩,⟨(R u96 (R u94 Z1643 94) 96),(R (R Z5556 u29 29) u93 93),(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨(R Z2501 u128 128),Z6498,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3548,(R Z7276 u116 116),Z3548,Z3548⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z4702 u126 126),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u117 Z1917 117),Z5706,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2745 117),Z6798,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3780,(R Z7458 u47 47),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4214 u106 106),Z7701,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1135,Z5281,Z1135,Z1135⟩,⟨Z2191,(R Z5871 u126 126),Z2191,Z2191⟩,⟨(R u57 Z2950 57),(R Z7007 u116 116),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z339 4),(R (R (R Z4382 u29 29) u93 93) u106 106),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1370,(R Z5472 u106 106),Z1370,Z1370⟩,⟨Z2346,Z6294,Z2346,Z2346⟩,⟨(R Z3260 u128 128),Z7182,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4567 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1736,(R (R Z5573 u29 29) u93 93),Z1736,Z1736⟩,⟨Z2585,Z6634,Z2585,Z2585⟩,⟨Z3637,Z7301,Z3637,Z3637⟩⟩,⟨⟨Z879,(R Z5095 u86 86),Z879,Z879⟩,⟨Z1952,(R Z5746 u103 103),Z1952,Z1952⟩,⟨(R u53 Z2763 53),(R (R Z6868 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3809,(R Z7476 u47 47),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4246 u126 126),(R (R (R Z7731 u47 47) u64 64) u128 128),(R u68 Z159 68)⟩,⟨Z1175,(R (R (R (R Z5329 u29 29) u90 90) u93 93) u103 103),Z1175,Z1175⟩,⟨Z2233,(R (R Z6026 u64 64) u128 128),Z2233,Z2233⟩,⟨(R u57 Z3012 57),(R (R Z7034 u47 47) u116 116),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4406 u29 29) u93 93),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1394,(R (R Z5523 u29 29) u93 93),Z1394,Z1394⟩,⟨(R u78 Z2383 78),Z6366,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3375,(R Z7200 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u94 (R u78 Z684 78) 94),Z4608,(R u94 (R u78 Z684 78) 94),(R u94 (R u78 Z684 78) 94)⟩,⟨(R Z1813 u103 103),(R Z5660 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2663 u116 116),(R Z6690 u47 47),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3691,(R Z7367 u47 47),Z3691,Z3691⟩⟩,⟨⟨Z948,(R (R (R Z5146 u86 86) u103 103) u126 126),Z948,Z948⟩,⟨(R Z1998 u47 47),(R Z5769 u106 106),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2833 117),Z6903,(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3863,(R (R Z7511 u64 64) u128 128),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4130 u86 86),(R (R Z7604 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u4 Z987 4),(R Z5201 u90 90),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2073,(R Z5816 u126 126),Z2073,Z2073⟩,⟨(R u57 Z2914 57),Z6937,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z182 1),(R (R Z4305 u90 90) u126 126),(R (R Z7814 u64 64) u128 128),(R u1 Z182 1)⟩,⟨(R u96 Z1226 96),(R Z5390 u90 90),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2273,Z6142,Z2273,Z2273⟩,⟨Z3094,Z7122,Z3094,Z3094⟩⟩,⟨⟨(R Z466 u14 14),Z4491,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u15 Z1573 15),(R (R (R Z5543 u29 29) u93 93) u106 106),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R (R Z2478 u47 47) u64 64),Z6450,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3505,Z7260,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z716 15),Z4683,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u68 Z1859 68),Z5688,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2729 53),(R (R Z6763 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3739,Z7428,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4185 u86 86),(R Z7665 u116 116),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R Z5234 u29 29) u93 93),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u121 Z2128 121),(R Z5845 u126 126),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2937 121),Z6976,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z263 78),Z4352,(R (R Z7845 u64 64) u128 128),(R u78 Z263 78)⟩,⟨(R Z1313 u30 30),(R (R Z5427 u29 29) u93 93),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R Z2319 u47 47),Z6218,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R Z3183 u30 30),(R Z7164 u47 47),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4542 u103 103),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z5560 u29 29) u93 93),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R Z2505 u128 128),Z6510,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3574,(R (R Z7282 u64 64) u128 128),Z3574,Z3574⟩⟩,⟨⟨(R u96 Z804 96),Z4719,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1929,(R (R Z5714 u103 103) u106 106),Z1929,Z1929⟩,⟨(R u117 Z2751 117),(R (R Z6817 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3786,Z7462,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4220,Z7707,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1152,Z5289,Z1152,Z1152⟩,⟨(R Z2214 u47 47),Z5962,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u57 Z2954 57),(R (R Z7015 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4388 u29 29) u93 93),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1377,(R Z5479 u126 126),Z1377,Z1377⟩,⟨Z2350,Z6318,Z2350,Z2350⟩,⟨Z3331,(R Z7186 u116 116),Z3331,Z3331⟩⟩,⟨⟨Z595,(R Z4578 u106 106),Z595,Z595⟩,⟨Z1750,(R (R Z5578 u29 29) u93 93),Z1750,Z1750⟩,⟨(R Z2609 u116 116),(R (R Z6650 u64 64) u128 128),(R Z2609 u116 116),(R Z2609 u116 116)⟩,⟨Z3647,(R Z7305 u116 116),Z3647,Z3647⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R (R (R Z5106 u29 29) u86 86) u93 93),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1963,(R Z5753 u106 106),Z1963,Z1963⟩,⟨(R (R Z2805 u86 86) u126 126),(R (R Z6880 u64 64) u128 128),(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩,⟨Z3829,(R Z7483 u47 47),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z4258 u29 29) u90 90) u93 93),(R (R Z7775 u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z1179,(R (R (R Z5333 u29 29) u90 90) u93 93),Z1179,Z1179⟩,⟨Z2237,Z6038,Z2237,Z2237⟩,⟨(R u121 Z3026 121),Z7038,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4412 u29 29) u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1415 u32 32),(R (R Z5527 u29 29) u93 93),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2430,Z6378,Z2430,Z2430⟩,⟨Z3412,Z7223,Z3412,Z3412⟩⟩,⟨⟨(R u94 (R u78 Z688 78) 94),(R Z4614 u126 126),(R u94 (R u78 Z688 78) 94),(R u94 (R u78 Z688 78) 94)⟩,⟨(R Z1817 u103 103),(R Z5664 u106 106),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2671,(R (R (R Z6708 u47 47) u64 64) u128 128),Z2671,Z2671⟩,⟨Z3710,(R (R Z7387 u64 64) u128 128),Z3710,Z3710⟩⟩,⟨⟨Z956,(R (R Z5156 u86 86) u106 106),Z956,Z956⟩,⟨(R Z2003 u47 47),(R Z5775 u106 106),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2845 117),Z6909,(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨Z3874,(R Z7536 u47 47),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4144 u86 86),(R (R Z7622 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u68 Z1002 68),(R (R Z5208 u29 29) u93 93),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z2079 u103 103),(R Z5821 u126 126),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u57 Z2920 57),Z6942,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4314 u29 29) u93 93),(R (R Z7826 u64 64) u128 128),(R u65 Z208 65)⟩,⟨(R u57 Z1239 57),(R Z5404 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2278,(R Z6158 u47 47),Z2278,Z2278⟩,⟨(R Z3102 u116 116),(R (R Z7127 u64 64) u128 128),(R Z3102 u116 116),(R Z3102 u116 116)⟩⟩,⟨⟨Z517,Z4500,Z517,Z517⟩,⟨Z1597,(R (R (R Z5547 u29 29) u93 93) u106 106),Z1597,Z1597⟩,⟨Z2484,Z6474,Z2484,Z2484⟩,⟨Z3534,(R (R Z7264 u64 64) u128 128),Z3534,Z3534⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R Z4688 u126 126),(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨(R u53 Z1879 53),Z5693,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2737 117),Z6779,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3756,Z7439,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4196,(R (R Z7672 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1098 u30 30),(R (R Z5266 u103 103) u126 126),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2149,Z5853,Z2149,Z2149⟩,⟨(R u121 Z2942 121),(R (R Z6981 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z301 15),(R Z4364 u126 126),(R (R (R Z7851 u64 64) u116 116) u128 128),(R u15 Z301 15)⟩,⟨Z1347,Z5453,Z1347,Z1347⟩,⟨Z2323,(R (R Z6230 u64 64) u128 128),Z2323,Z2323⟩,⟨(R Z3233 u64 64),(R (R (R Z7171 u47 47) u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4548 u103 103) u126 126),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u65 Z1698 65),(R (R (R Z5564 u29 29) u93 93) u126 126),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6577,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3581,(R (R Z7289 u64 64) u128 128),Z3581,Z3581⟩⟩,⟨⟨(R u65 Z845 65),(R Z4730 u126 126),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1937,(R Z5725 u103 103),Z1937,Z1937⟩,⟨(R u53 Z2755 53),Z6833,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3792,(R Z7466 u116 116),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4234,(R (R Z7717 u64 64) u128 128),(R u4 Z147 4)⟩,⟨Z1158,Z5302,Z1158,Z1158⟩,⟨Z2220,Z5982,Z2220,Z2220⟩,⟨(R (R (R Z2998 u90 90) u106 106) u126 126),Z7023,(R (R (R Z2998 u90 90) u106 106) u126 126),(R (R (R Z2998 u90 90) u106 106) u126 126)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4394 u29 29) u93 93),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1386,Z5490,Z1386,Z1386⟩,⟨Z2356,(R Z6338 u47 47),Z2356,Z2356⟩,⟨Z3351,Z7191,Z3351,Z3351⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4584 u106 106) u126 126),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1763 u106 106),(R (R (R Z5582 u29 29) u93 93) u126 126),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2634,(R Z6666 u116 116),Z2634,Z2634⟩,⟨Z3675,Z7334,Z3675,Z3675⟩⟩,⟨⟨(R (R Z916 u86 86) u90 90),(R (R (R Z5110 u29 29) u86 86) u93 93),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨Z1969,(R Z5760 u106 106),Z1969,Z1969⟩,⟨(R u53 Z2809 53),Z6884,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3837,(R (R (R Z7487 u47 47) u64 64) u128 128),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4272 u90 90) u103 103),(R (R Z7786 u64 64) u128 128),(R u68 Z167 68)⟩,⟨Z1185,(R (R (R Z5339 u29 29) u90 90) u93 93),Z1185,Z1185⟩,⟨Z2241,Z6074,Z2241,Z2241⟩,⟨(R u121 Z3036 121),(R (R Z7052 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4416 u29 29) u93 93) u126 126),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1425 96),(R (R Z5531 u29 29) u93 93),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R (R Z2449 u79 79) u103 103),(R (R Z6398 u64 64) u128 128),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3418,Z7229,Z3418,Z3418⟩⟩,⟨⟨(R u78 Z693 78),Z4632,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u4 Z1827 4),(R Z5668 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2678,Z6725,Z2678,Z2678⟩,⟨Z3719,(R (R (R Z7396 u47 47) u64 64) u128 128),Z3719,Z3719⟩⟩,⟨⟨Z966,(R Z5171 u86 86),Z966,Z966⟩,⟨Z2038,(R (R Z5781 u106 106) u126 126),Z2038,Z2038⟩,⟨Z2878,(R (R Z6916 u64 64) u128 128),Z2878,Z2878⟩,⟨Z3878,(R (R Z7556 u64 64) u128 128),Z3878,Z3878⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3883,(R (R (R Z7566 u64 64) u116 116) u128 128),(R u1 Z8 1)⟩,⟨(R u4 Z973 4),(R Z5186 u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2055,(R (R Z5786 u106 106) u126 126),Z2055,Z2055⟩,⟨Z2901,Z6924,Z2901,Z2901⟩⟩,⟨⟨(R u68 Z172 68),(R Z4284 u90 90),(R (R (R Z7795 u47 47) u64 64) u128 128),(R u68 Z172 68)⟩,⟨(R Z1207 u32 32),(R (R Z5373 u90 90) u106 106),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2254,(R Z6094 u116 116),Z2254,Z2254⟩,⟨(R u121 Z3041 121),Z7078,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4472 u103 103),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1438 96),(R (R (R Z5536 u29 29) u93 93) u103 103),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2454,Z6422,Z2454,Z2454⟩,⟨Z3465,Z7242,Z3465,Z3465⟩⟩,⟨⟨(R u78 Z700 78),Z4658,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u4 Z1836 4),Z5675,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2721 53),Z6740,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3729,Z7412,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4164 u86 86),Z7639,(R u65 Z28 65)⟩,⟨(R Z1018 u116 116),(R (R Z5227 u29 29) u93 93),(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨(R u57 Z2086 57),Z5834,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2930 121),(R Z6957 u116 116),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4329 u106 106),(R Z7834 u47 47),(R u65 Z219 65)⟩,⟨Z1290,(R (R Z5419 u29 29) u93 93),Z1290,Z1290⟩,⟨(R Z2291 u106 106),Z6178,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7143 u116 116),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z543,(R (R Z4516 u103 103) u106 106),Z543,Z543⟩,⟨(R u96 Z1637 96),(R (R Z5552 u29 29) u93 93),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2493,(R (R Z6490 u64 64) u128 128),Z2493,Z2493⟩,⟨Z3543,Z7273,Z3543,Z3543⟩⟩,⟨⟨(R u15 Z767 15),Z4696,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u117 Z1905 117),Z5702,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2742 117),Z6789,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3763,Z7455,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4210 u103 103),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1130,(R (R Z5275 u106 106) u126 126),Z1130,Z1130⟩,⟨Z2160,(R Z5864 u126 126),Z2160,Z2160⟩,⟨(R u57 Z2947 57),Z7004,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R (R (R Z4378 u29 29) u93 93) u103 103),(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨Z1363,(R (R Z5462 u103 103) u126 126),Z1363,Z1363⟩,⟨Z2342,Z6274,Z2342,Z2342⟩,⟨Z3257,Z7177,Z3257,Z3257⟩⟩,⟨⟨(R u68 Z580 68),(R Z4563 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1729,(R (R Z5569 u29 29) u93 93),Z1729,Z1729⟩,⟨Z2576,Z6602,Z2576,Z2576⟩,⟨Z3620,Z7296,Z3620,Z3620⟩⟩,⟨⟨Z869,(R (R (R (R Z5074 u29 29) u86 86) u90 90) u93 93),Z869,Z869⟩,⟨Z1945,(R (R Z5736 u103 103) u126 126),Z1945,Z1945⟩,⟨(R u53 Z2760 53),(R (R Z6855 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3803,(R Z7472 u116 116),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4243,(R (R Z7726 u64 64) u128 128),(R u4 Z153 4)⟩,⟨Z1167,(R (R (R Z5313 u29 29) u90 90) u93 93),Z1167,Z1167⟩,⟨Z2228,Z6010,Z2228,Z2228⟩,⟨(R u57 Z3003 57),(R (R Z7030 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4400 u29 29) u93 93),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1391,(R Z5506 u126 126),Z1391,Z1391⟩,⟨(R Z2370 u14 14),Z6350,(R Z2370 u14 14),(R Z2370 u14 14)⟩,⟨Z3359,Z7197,Z3359,Z3359⟩⟩,⟨⟨(R u94 (R u78 Z681 78) 94),Z4604,(R u94 (R u78 Z681 78) 94),(R u94 (R u78 Z681 78) 94)⟩,⟨Z1788,(R Z5656 u103 103),Z1788,Z1788⟩,⟨(R Z2660 u116 116),(R Z6682 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3684,Z7364,Z3684,Z3684⟩⟩,⟨⟨Z941,(R Z5130 u86 86),Z941,Z941⟩,⟨Z1975,(R (R Z5766 u106 106) u126 126),Z1975,Z1975⟩,⟨(R u53 Z2820 53),(R (R Z6900 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3859,Z7501,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3934 u106 106),Z7584,(R u1 Z12 1)⟩,⟨(R u4 Z982 4),(R (R (R Z5194 u29 29) u90 90) u93 93),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2070,Z5808,Z2070,Z2070⟩,⟨(R Z2909 u128 128),(R (R Z6931 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4298 u90 90),(R (R Z7807 u64 64) u128 128),(R u1 Z176 1)⟩,⟨(R u96 Z1216 96),(R (R (R Z5380 u90 90) u106 106) u126 126),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2264,Z6110,Z2264,Z2264⟩,⟨(R Z3074 u64 64),Z7112,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z450,Z4480,Z450,Z450⟩,⟨(R u15 Z1570 15),(R (R (R (R Z5540 u29 29) u93 93) u103 103) u126 126),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2472,Z6434,Z2472,Z2472⟩,⟨Z3472,(R Z7246 u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u15 Z710 15),Z4676,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u68 Z1851 68),Z5683,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2726 53),Z6752,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3735,Z7423,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4175 u86 86),(R Z7657 u47 47),(R u65 Z32 65)⟩,⟨(R u53 Z1033 53),(R (R Z5231 u29 29) u93 93),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u121 Z2123 121),Z5840,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2934 121),(R Z6969 u116 116),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z249 u14 14),Z4340,(R (R (R Z7841 u47 47) u64 64) u128 128),(R Z249 u14 14)⟩,⟨Z1308,(R (R Z5423 u29 29) u93 93),Z1308,Z1308⟩,⟨Z2295,Z6206,Z2295,Z2295⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7157 u64 64) u128 128),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4532 u103 103),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R (R (R Z5557 u29 29) u93 93) u126 126),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨Z2502,Z6500,Z2502,Z2502⟩,⟨Z3550,(R (R Z7277 u64 64) u128 128),Z3550,Z3550⟩⟩,⟨⟨(R u78 Z799 78),(R Z4704 u126 126),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R Z1919 u103 103),(R Z5707 u126 126),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u117 Z2747 117),Z6800,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3782,(R Z7459 u116 116),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4216 u106 106),(R Z7702 u47 47),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1137,Z5282,Z1137,Z1137⟩,⟨Z2198,(R Z5872 u126 126),Z2198,Z2198⟩,⟨(R u57 Z2951 57),(R (R Z7008 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R Z4384 u29 29) u93 93) u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1372,Z5473,Z1372,Z1372⟩,⟨Z2347,Z6298,Z2347,Z2347⟩,⟨(R Z3261 u128 128),Z7183,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4568 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1738,(R (R (R Z5575 u29 29) u93 93) u126 126),Z1738,Z1738⟩,⟨Z2606,Z6638,Z2606,Z2606⟩,⟨Z3641,Z7302,Z3641,Z3641⟩⟩,⟨⟨Z882,(R (R (R Z5103 u29 29) u86 86) u93 93),Z882,Z882⟩,⟨Z1954,(R Z5749 u103 103),Z1954,Z1954⟩,⟨(R u117 Z2780 117),(R (R Z6873 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3823,(R (R Z7478 u64 64) u128 128),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4248 u126 126),(R (R (R Z7732 u64 64) u116 116) u128 128),(R u68 Z160 68)⟩,⟨Z1176,(R (R (R (R Z5330 u29 29) u90 90) u93 93) u106 106),Z1176,Z1176⟩,⟨Z2234,Z6030,Z2234,Z2234⟩,⟨(R u57 Z3013 57),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z384,(R (R Z4408 u29 29) u93 93),Z384,Z384⟩,⟨Z1398,(R (R Z5524 u29 29) u93 93),Z1398,Z1398⟩,⟨(R u78 Z2389 78),Z6368,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3376,(R (R Z7201 u64 64) u128 128),Z3376,Z3376⟩⟩,⟨⟨(R u78 Z685 78),Z4610,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z1814 u103 103),(R (R Z5661 u103 103) u126 126),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2665,(R Z6694 u116 116),Z2665,Z2665⟩,⟨Z3692,(R Z7368 u116 116),Z3692,Z3692⟩⟩,⟨⟨Z950,(R (R Z5149 u86 86) u106 106),Z950,Z950⟩,⟨Z2000,(R Z5770 u106 106),Z2000,Z2000⟩,⟨(R u117 Z2834 117),Z6905,(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨Z3866,Z7518,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4134 u29 29) u86 86) u93 93),(R (R Z7611 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u4 Z989 4),(R Z5203 u90 90),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2076,Z5817,Z2076,Z2076⟩,⟨(R u57 Z2916 57),Z6938,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4309 u90 90),(R (R (R Z7816 u47 47) u64 64) u128 128),(R u65 Z202 65)⟩,⟨(R u96 Z1228 96),(R Z5396 u90 90),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2274,Z6145,Z2274,Z2274⟩,⟨(R (R Z3099 u116 116) u128 128),Z7123,(R (R Z3099 u116 116) u128 128),(R (R Z3099 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4494,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u96 Z1584 96),(R (R (R Z5544 u29 29) u93 93) u106 106),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6466,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3527,Z7261,Z3527,Z3527⟩⟩,⟨⟨(R u15 Z717 15),Z4684,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u68 Z1862 68),Z5689,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2731 53),Z6767,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3741,Z7430,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4186 u86 86),(R (R Z7666 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1079,Z5257,Z1079,Z1079⟩,⟨(R Z2131 u106 106),(R Z5848 u126 126),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2938 121),Z6978,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z269 78),Z4358,(R (R (R Z7847 u47 47) u64 64) u128 128),(R u78 Z269 78)⟩,⟨Z1341,(R (R Z5428 u29 29) u93 93),Z1341,Z1341⟩,⟨Z2320,(R Z6222 u47 47),Z2320,Z2320⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z7166 u64 64) u128 128),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4544 u103 103),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u1 Z1663 1),(R (R Z5561 u29 29) u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2506 u128 128),Z6514,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3575,Z7283,Z3575,Z3575⟩⟩,⟨⟨(R u1 Z825 1),(R Z4724 u126 126),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1931,(R (R (R Z5715 u103 103) u106 106) u126 126),Z1931,Z1931⟩,⟨(R u117 Z2752 117),Z6823,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3787,Z7463,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4224,Z7708,(R u4 Z144 4)⟩,⟨Z1153,(R Z5290 u126 126),Z1153,Z1153⟩,⟨(R Z2215 u47 47),Z5966,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z2955 57),Z7018,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4390 u29 29) u93 93),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1379,Z5480,Z1379,Z1379⟩,⟨Z2351,Z6322,Z2351,Z2351⟩,⟨Z3337,(R (R Z7187 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨Z599,(R Z4579 u106 106),Z599,Z599⟩,⟨(R Z1760 u106 106),(R (R (R Z5579 u29 29) u93 93) u126 126),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2610 u116 116),Z6654,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3649,(R (R Z7306 u64 64) u128 128),Z3649,Z3649⟩⟩,⟨⟨(R Z913 u86 86),(R (R (R Z5107 u29 29) u86 86) u93 93),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1965,(R Z5757 u106 106),Z1965,Z1965⟩,⟨Z2806,(R (R Z6881 u47 47) u116 116),Z2806,Z2806⟩,⟨Z3830,(R Z7484 u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z4259 u29 29) u90 90) u93 93),Z7777,(R u68 Z164 68)⟩,⟨Z1180,(R (R (R Z5336 u29 29) u90 90) u93 93),Z1180,Z1180⟩,⟨Z2238,Z6042,Z2238,Z2238⟩,⟨(R u121 Z3027 121),Z7042,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4413 u29 29) u93 93) u126 126),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1417 u32 32),(R (R Z5528 u29 29) u93 93),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2433,Z6382,Z2433,Z2433⟩,⟨Z3413,(R Z7224 u47 47),Z3413,Z3413⟩⟩,⟨⟨(R u94 (R u78 Z690 78) 94),(R Z4616 u126 126),(R u94 (R u78 Z690 78) 94),(R u94 (R u78 Z690 78) 94)⟩,⟨Z1818,(R Z5665 u106 106),Z1818,Z1818⟩,⟨Z2672,(R (R (R Z6710 u64 64) u116 116) u128 128),Z2672,Z2672⟩,⟨Z3712,(R (R Z7391 u64 64) u128 128),Z3712,Z3712⟩⟩,⟨⟨Z958,(R Z5158 u86 86),Z958,Z958⟩,⟨Z2030,(R Z5776 u106 106),Z2030,Z2030⟩,⟨(R u117 Z2847 117),Z6910,(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨Z3875,(R (R Z7538 u64 64) u128 128),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4148 u86 86) u103 103),(R (R Z7626 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u68 Z1004 68),(R (R Z5223 u29 29) u93 93),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z2080 u103 103),Z5827,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u57 Z2921 57),(R Z6943 u47 47),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4316 u29 29) u93 93),(R Z7827 u47 47),(R u65 Z212 65)⟩,⟨(R u57 Z1244 57),(R Z5405 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2285,(R (R Z6166 u64 64) u128 128),Z2285,Z2285⟩,⟨(R (R Z3103 u116 116) u128 128),Z7137,(R (R Z3103 u116 116) u128 128),(R (R Z3103 u116 116) u128 128)⟩⟩,⟨⟨Z529,Z4504,Z529,Z529⟩,⟨(R (R Z1605 u79 79) u93 93),(R (R (R Z5548 u29 29) u93 93) u106 106),(R (R Z1605 u79 79) u93 93),(R (R Z1605 u79 79) u93 93)⟩,⟨Z2485,Z6478,Z2485,Z2485⟩,⟨Z3536,Z7266,Z3536,Z3536⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),Z4689,(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R u53 Z1885 53),Z5694,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2738 117),Z6781,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3758,Z7440,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4198 u29 29) u93 93),(R (R Z7677 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1100 u30 30),(R Z5268 u106 106),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2151,(R Z5855 u126 126),Z2151,Z2151⟩,⟨(R u121 Z2943 121),(R Z6989 u47 47),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z304,Z4365,(R (R (R (R Z7852 u47 47) u64 64) u116 116) u128 128),Z304⟩,⟨Z1349,(R Z5457 u103 103),Z1349,Z1349⟩,⟨Z2325,Z6234,Z2325,Z2325⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R (R Z7172 u64 64) u116 116) u128 128),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4552 u103 103),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u65 Z1700 65),(R (R Z5565 u29 29) u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6592 u47 47),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3583,(R (R Z7290 u47 47) u116 116),Z3583,Z3583⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5059 u29 29) u86 86) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1939,(R Z5731 u103 103),Z1939,Z1939⟩,⟨(R u53 Z2756 53),Z6835,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3794,(R (R Z7467 u64 64) u128 128),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z4236,(R Z7720 u47 47),(R u4 Z149 4)⟩,⟨Z1160,(R Z5305 u126 126),Z1160,Z1160⟩,⟨Z2222,Z5986,Z2222,Z2222⟩,⟨Z2999,(R Z7024 u47 47),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4395 u29 29) u93 93),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1387,Z5496,Z1387,Z1387⟩,⟨Z2359,(R Z6340 u47 47),Z2359,Z2359⟩,⟨Z3352,Z7193,Z3352,Z3352⟩⟩,⟨⟨(R u78 Z634 78),(R Z4585 u106 106),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1764 u106 106),(R (R Z5583 u29 29) u93 93),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2635,(R (R Z6670 u64 64) u128 128),Z2635,Z2635⟩,⟨Z3677,Z7339,Z3677,Z3677⟩⟩,⟨⟨Z917,(R (R (R Z5111 u29 29) u86 86) u93 93),Z917,Z917⟩,⟨Z1971,(R Z5761 u106 106),Z1971,Z1971⟩,⟨(R u53 Z2810 53),Z6885,(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3839,(R (R (R Z7488 u64 64) u116 116) u128 128),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4274 u90 90) u106 106),Z7787,(R u68 Z168 68)⟩,⟨Z1186,(R Z5362 u90 90),Z1186,Z1186⟩,⟨Z2242,Z6077,Z2242,Z2242⟩,⟨(R u121 Z3037 121),Z7053,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4417 u29 29) u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1426 96),(R (R (R (R Z5532 u29 29) u93 93) u103 103) u106 106),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R Z2450 u79 79),Z6402,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3420,Z7231,Z3420,Z3420⟩⟩,⟨⟨(R u94 (R u78 Z694 78) 94),Z4634,(R u94 (R u78 Z694 78) 94),(R u94 (R u78 Z694 78) 94)⟩,⟨(R u4 Z1828 4),(R Z5669 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2679,Z6727,Z2679,Z2679⟩,⟨Z3721,(R (R (R Z7397 u64 64) u116 116) u128 128),Z3721,Z3721⟩⟩,⟨⟨Z967,(R Z5173 u86 86),Z967,Z967⟩,⟨Z2044,(R Z5782 u106 106),Z2044,Z2044⟩,⟨(R Z2880 u64 64),Z6917,(R Z2880 u64 64),(R Z2880 u64 64)⟩,⟨Z3879,(R Z7558 u47 47),Z3879,Z3879⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3884,Z7574,(R u1 Z9 1)⟩,⟨(R u4 Z976 4),(R Z5189 u86 86),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2056,(R (R Z5788 u106 106) u126 126),Z2056,Z2056⟩,⟨(R (R Z2906 u116 116) u128 128),Z6926,(R (R Z2906 u116 116) u128 128),(R (R Z2906 u116 116) u128 128)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4286 u90 90),(R (R (R Z7796 u64 64) u116 116) u128 128),(R u68 Z173 68)⟩,⟨(R Z1208 u32 32),(R (R Z5374 u90 90) u106 106),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2258,(R (R Z6098 u64 64) u128 128),Z2258,Z2258⟩,⟨Z3052,(R Z7079 u47 47),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z431 65),(R Z4473 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1439 96),(R (R (R Z5537 u29 29) u93 93) u103 103),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2465,Z6425,Z2465,Z2465⟩,⟨Z3467,Z7243,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z706 15),Z4660,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u4 Z1837 4),Z5677,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2722 53),Z6742,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3730,Z7416,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4166 u86 86),(R Z7641 u116 116),(R u65 Z29 65)⟩,⟨Z1023,(R (R Z5228 u29 29) u93 93),Z1023,Z1023⟩,⟨(R u57 Z2089 57),(R Z5837 u126 126),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2931 121),(R (R Z6958 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z225,(R Z4332 u106 106),(R (R Z7836 u64 64) u128 128),Z225⟩,⟨Z1291,(R (R (R Z5420 u29 29) u93 93) u103 103),Z1291,Z1291⟩,⟨(R Z2292 u106 106),Z6182,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7144 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4520 u103 103),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u96 Z1638 96),(R (R Z5554 u29 29) u93 93),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2495,(R (R Z6491 u64 64) u128 128),Z2495,Z2495⟩,⟨Z3546,Z7274,Z3546,Z3546⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4698,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u117 Z1907 117),(R Z5703 u126 126),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2743 117),(R Z6790 u47 47),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3775,Z7456,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4212 u103 103),(R (R (R Z7687 u64 64) u116 116) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1132,(R Z5276 u106 106),Z1132,Z1132⟩,⟨Z2161,(R Z5866 u126 126),Z2161,Z2161⟩,⟨(R u57 Z2948 57),Z7005,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z334,(R (R (R Z4379 u29 29) u93 93) u103 103),Z334,Z334⟩,⟨Z1364,(R Z5465 u106 106),Z1364,Z1364⟩,⟨Z2344,(R Z6284 u47 47),Z2344,Z2344⟩,⟨(R Z3258 u128 128),Z7179,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4564 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1734,(R (R (R Z5570 u29 29) u93 93) u126 126),Z1734,Z1734⟩,⟨Z2581,(R (R Z6626 u64 64) u128 128),Z2581,Z2581⟩,⟨Z3633,Z7298,Z3633,Z3633⟩⟩,⟨⟨Z875,(R (R Z5081 u86 86) u90 90),Z875,Z875⟩,⟨Z1948,(R Z5737 u103 103),Z1948,Z1948⟩,⟨(R u53 Z2761 53),(R (R Z6862 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3806,(R (R Z7473 u64 64) u128 128),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4244,(R Z7728 u116 116),(R u4 Z154 4)⟩,⟨Z1172,(R (R Z5317 u90 90) u106 106),Z1172,Z1172⟩,⟨Z2230,(R Z6018 u47 47),Z2230,Z2230⟩,⟨(R u57 Z3010 57),(R Z7031 u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4402 u29 29) u93 93),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1392,(R (R (R Z5521 u29 29) u93 93) u103 103),Z1392,Z1392⟩,⟨Z2376,Z6354,Z2376,Z2376⟩,⟨Z3372,Z7198,Z3372,Z3372⟩⟩,⟨⟨(R u78 Z682 78),Z4605,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1789,(R Z5658 u103 103),Z1789,Z1789⟩,⟨(R Z2661 u116 116),(R (R Z6685 u64 64) u128 128),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3686,Z7365,Z3686,Z3686⟩⟩,⟨⟨Z944,(R Z5134 u86 86),Z944,Z944⟩,⟨Z1976,(R Z5767 u106 106),Z1976,Z1976⟩,⟨(R u53 Z2821 53),Z6901,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3860,Z7504,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4122 u86 86),(R (R Z7587 u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R u4 Z984 4),(R Z5196 u90 90),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2071,Z5810,Z2071,Z2071⟩,⟨(R (R Z2910 u116 116) u128 128),Z6934,(R (R Z2910 u116 116) u128 128),(R (R Z2910 u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4302 u90 90),(R (R Z7811 u64 64) u128 128),(R u1 Z180 1)⟩,⟨(R u96 Z1217 96),(R (R Z5381 u90 90) u106 106),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2266,Z6122,Z2266,Z2266⟩,⟨(R Z3075 u64 64),(R (R Z7117 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z461 u14 14),Z4484,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1571,(R (R (R Z5541 u29 29) u93 93) u103 103),Z1571,Z1571⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z6442 u116 116),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3473,(R (R Z7247 u64 64) u128 128),Z3473,Z3473⟩⟩,⟨⟨(R u15 Z711 15),Z4680,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u68 Z1853 68),(R Z5685 u126 126),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2727 53),Z6760,(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3737,Z7425,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4178 u86 86),(R (R Z7659 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u117 Z1062 117),(R (R Z5232 u29 29) u93 93),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u121 Z2125 121),(R Z5841 u126 126),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2935 121),(R (R Z6970 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z250 u14 14),Z4344,(R (R (R Z7842 u64 64) u116 116) u128 128),(R Z250 u14 14)⟩,⟨(R Z1310 u30 30),(R (R Z5424 u29 29) u93 93),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2316 u47 47),Z6210,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7160 u47 47),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4536 u103 103),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R (R Z5558 u29 29) u93 93),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨(R Z2503 u128 128),Z6506,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3563,Z7279,Z3563,Z3563⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R Z4714 u126 126),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨Z1924,(R (R Z5708 u103 103) u106 106),Z1924,Z1924⟩,⟨(R u117 Z2748 117),Z6812,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3783,(R (R Z7460 u64 64) u128 128),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4217,(R Z7703 u116 116),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1146,(R Z5283 u126 126),Z1146,Z1146⟩,⟨(R Z2210 u47 47),Z5954,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2952 57),Z7010,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4385 u29 29) u93 93),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1373,Z5477,Z1373,Z1373⟩,⟨Z2348,Z6302,Z2348,Z2348⟩,⟨Z3263,Z7184,Z3263,Z3263⟩⟩,⟨⟨(R u68 Z590 68),(R Z4572 u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1741,(R (R Z5576 u29 29) u93 93),Z1741,Z1741⟩,⟨(R Z2607 u116 116),(R Z6642 u47 47),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3642,Z7303,Z3642,Z3642⟩⟩,⟨⟨Z885,(R (R (R (R Z5104 u29 29) u86 86) u93 93) u103 103),Z885,Z885⟩,⟨Z1961,(R (R Z5750 u103 103) u126 126),Z1961,Z1961⟩,⟨(R u117 Z2782 117),(R Z6875 u47 47),(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3826,(R Z7480 u47 47),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4254 u90 90),Z7771,(R u68 Z161 68)⟩,⟨Z1177,(R (R (R Z5331 u29 29) u90 90) u93 93),Z1177,Z1177⟩,⟨Z2235,Z6033,Z2235,Z2235⟩,⟨(R u57 Z3014 57),(R (R (R Z7036 u64 64) u116 116) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z387,(R (R Z4409 u29 29) u93 93),Z387,Z387⟩,⟨Z1409,(R (R Z5525 u29 29) u93 93),Z1409,Z1409⟩,⟨(R (R Z2395 u106 106) u126 126),Z6374,(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨Z3380,(R Z7212 u47 47),Z3380,Z3380⟩⟩,⟨⟨(R u94 (R u78 Z686 78) 94),Z4612,(R u94 (R u78 Z686 78) 94),(R u94 (R u78 Z686 78) 94)⟩,⟨Z1815,(R Z5662 u103 103),Z1815,Z1815⟩,⟨Z2667,(R (R Z6698 u64 64) u128 128),Z2667,Z2667⟩,⟨Z3696,(R (R Z7369 u64 64) u128 128),Z3696,Z3696⟩⟩,⟨⟨Z952,(R (R Z5150 u86 86) u106 106),Z952,Z952⟩,⟨(R Z2001 u47 47),(R (R Z5772 u106 106) u126 126),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2836 117),Z6906,(R u117 Z2836 117),(R u117 Z2836 117)⟩,⟨Z3868,(R Z7520 u116 116),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4136 u29 29) u86 86) u93 93),Z7613,(R u65 Z21 65)⟩,⟨(R u4 Z990 4),(R (R Z5206 u90 90) u126 126),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z2077 u103 103),Z5818,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u57 Z2917 57),Z6940,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4310 u90 90),(R (R (R Z7817 u64 64) u116 116) u128 128),(R u65 Z206 65)⟩,⟨(R Z1231 u86 86),(R Z5398 u90 90),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2275,Z6146,Z2275,Z2275⟩,⟨(R (R Z3100 u116 116) u128 128),Z7124,(R (R Z3100 u116 116) u128 128),(R (R Z3100 u116 116) u128 128)⟩⟩,⟨⟨Z493,Z4496,Z493,Z493⟩,⟨(R u96 Z1586 96),(R (R (R Z5545 u29 29) u93 93) u106 106),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2481,Z6469,Z2481,Z2481⟩,⟨Z3530,(R Z7262 u47 47),Z3530,Z3530⟩⟩,⟨⟨(R u15 Z719 15),(R Z4685 u126 126),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1871,(R Z5691 u126 126),Z1871,Z1871⟩,⟨(R u53 Z2735 53),Z6775,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3745,(R Z7431 u47 47),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4187 u86 86),(R Z7670 u47 47),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1088,(R Z5261 u103 103),Z1088,Z1088⟩,⟨Z2145,Z5849,Z2145,Z2145⟩,⟨(R u121 Z2939 121),(R Z6979 u47 47),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4361 u126 126),(R (R (R Z7848 u64 64) u116 116) u128 128),(R Z277 u86 86)⟩,⟨Z1343,(R (R (R Z5429 u29 29) u93 93) u126 126),Z1343,Z1343⟩,⟨(R Z2321 u47 47),(R Z6224 u47 47),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3211,(R Z7167 u47 47),Z3211,Z3211⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4545 u103 103) u126 126),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u65 Z1689 65),(R (R Z5562 u29 29) u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6526 u116 116),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3577,(R (R Z7286 u64 64) u128 128),Z3577,Z3577⟩⟩,⟨⟨(R u65 Z840 65),Z4727,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1933,(R (R Z5716 u103 103) u106 106),Z1933,Z1933⟩,⟨Z2753,Z6825,Z2753,Z2753⟩,⟨Z3789,Z7464,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4228,(R (R Z7711 u64 64) u128 128),(R u4 Z145 4)⟩,⟨Z1155,Z5291,Z1155,Z1155⟩,⟨Z2216,Z5974,Z2216,Z2216⟩,⟨(R u57 Z2956 57),(R Z7019 u47 47),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4392 u29 29) u93 93),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1381,Z5487,Z1381,Z1381⟩,⟨Z2353,Z6326,Z2353,Z2353⟩,⟨Z3339,Z7188,Z3339,Z3339⟩⟩,⟨⟨(R u15 Z612 15),(R Z4580 u106 106),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1761,(R (R Z5580 u29 29) u93 93),Z1761,Z1761⟩,⟨Z2611,Z6658,Z2611,Z2611⟩,⟨Z3651,(R (R Z7319 u64 64) u128 128),Z3651,Z3651⟩⟩,⟨⟨(R Z914 u90 90),(R (R (R Z5108 u29 29) u86 86) u93 93),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1966,(R Z5758 u106 106),Z1966,Z1966⟩,⟨(R u53 Z2807 53),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3833,(R (R Z7485 u64 64) u128 128),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4266 u90 90),(R (R Z7781 u64 64) u128 128),(R u68 Z165 68)⟩,⟨Z1181,(R (R (R Z5337 u29 29) u90 90) u93 93),Z1181,Z1181⟩,⟨Z2239,Z6050,Z2239,Z2239⟩,⟨(R u121 Z3028 121),Z7048,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4414 u29 29) u93 93) u126 126),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1419 u32 32),(R (R Z5529 u29 29) u93 93),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2439,(R Z6390 u47 47),Z2439,Z2439⟩,⟨Z3415,(R (R Z7226 u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨(R u78 Z691 78),Z4617,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u4 Z1822 4),(R Z5666 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2673,Z6716,Z2673,Z2673⟩,⟨Z3716,(R Z7392 u47 47),Z3716,Z3716⟩⟩,⟨⟨Z961,(R Z5165 u86 86),Z961,Z961⟩,⟨Z2032,(R Z5779 u106 106),Z2032,Z2032⟩,⟨Z2859,Z6913,Z2859,Z2859⟩,⟨Z3876,(R Z7549 u47 47),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4150 u86 86) u106 106),(R (R Z7629 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u68 Z1008 68),(R (R (R Z5224 u29 29) u93 93) u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z2081 u103 103),Z5829,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u57 Z2926 57),(R Z6944 u116 116),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z213 65),Z4321,(R (R Z7829 u64 64) u128 128),(R u65 Z213 65)⟩,⟨(R u121 Z1276 121),(R (R Z5410 u90 90) u126 126),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2287,(R (R Z6168 u64 64) u128 128),Z2287,Z2287⟩,⟨(R (R Z3104 u116 116) u128 128),Z7140,(R (R Z3104 u116 116) u128 128),(R (R Z3104 u116 116) u128 128)⟩⟩,⟨⟨Z535,(R Z4506 u126 126),Z535,Z535⟩,⟨(R u96 (R u94 Z1633 94) 96),(R (R (R (R Z5549 u29 29) u93 93) u106 106) u126 126),(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨Z2487,(R Z6482 u47 47),Z2487,Z2487⟩,⟨Z3539,Z7267,Z3539,Z3539⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),Z4690,(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨(R u53 Z1888 53),Z5695,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2739 117),Z6786,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3759,(R Z7441 u47 47),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4200 u29 29) u93 93),(R Z7679 u47 47),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1101 u30 30),(R Z5269 u106 106),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2154,(R Z5858 u126 126),Z2154,Z2154⟩,⟨(R u121 Z2944 121),(R Z6990 u116 116),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4374 u29 29) u93 93),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1353,(R Z5459 u103 103),Z1353,Z1353⟩,⟨Z2330,Z6242,Z2330,Z2330⟩,⟨(R (R Z3235 u47 47) u64 64),Z7173,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4553 u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1706,(R (R Z5566 u29 29) u93 93),Z1706,Z1706⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6594 u116 116),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3585,(R (R (R Z7291 u47 47) u64 64) u128 128),Z3585,Z3585⟩⟩,⟨⟨(R u65 Z851 65),(R Z5066 u86 86),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1942,(R Z5732 u103 103),Z1942,Z1942⟩,⟨(R u53 Z2757 53),(R (R Z6838 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3797,Z7469,Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z4238,(R (R Z7722 u64 64) u128 128),(R u4 Z150 4)⟩,⟨Z1161,(R Z5308 u126 126),Z1161,Z1161⟩,⟨Z2224,Z5994,Z2224,Z2224⟩,⟨(R u57 Z3000 57),(R (R Z7026 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4396 u29 29) u93 93),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1388,Z5500,Z1388,Z1388⟩,⟨Z2360,(R Z6342 u116 116),Z2360,Z2360⟩,⟨Z3353,Z7194,Z3353,Z3353⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z4586 u106 106),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1765,(R (R (R Z5584 u29 29) u93 93) u126 126),Z1765,Z1765⟩,⟨Z2639,(R (R Z6672 u64 64) u128 128),Z2639,Z2639⟩,⟨Z3680,(R Z7340 u47 47),Z3680,Z3680⟩⟩,⟨⟨Z930,(R (R (R Z5112 u29 29) u86 86) u93 93),Z930,Z930⟩,⟨Z1972,(R Z5763 u106 106),Z1972,Z1972⟩,⟨(R u53 Z2817 53),Z6886,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3840,Z7490,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4275 u90 90) u106 106),(R Z7788 u47 47),(R u68 Z169 68)⟩,⟨Z1189,(R (R Z5366 u90 90) u103 103),Z1189,Z1189⟩,⟨Z2243,Z6078,Z2243,Z2243⟩,⟨(R u121 Z3038 121),(R (R Z7067 u64 64) u128 128),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4418 u29 29) u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1427 96),(R (R (R Z5533 u29 29) u93 93) u103 103),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R (R Z2451 u79 79) u103 103),Z6406,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3422,Z7234,Z3422,Z3422⟩⟩,⟨⟨(R u94 (R u78 Z695 78) 94),(R Z4644 u126 126),(R u94 (R u78 Z695 78) 94),(R u94 (R u78 Z695 78) 94)⟩,⟨(R u4 Z1831 4),(R (R Z5670 u106 106) u126 126),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2683,(R Z6728 u47 47),Z2683,Z2683⟩,⟨Z3722,Z7407,Z3722,Z3722⟩⟩,⟨⟨Z968,(R Z5174 u86 86),Z968,Z968⟩,⟨Z2047,(R Z5783 u106 106),Z2047,Z2047⟩,⟨(R Z2881 u64 64),Z6920,(R Z2881 u64 64),(R Z2881 u64 64)⟩,⟨Z3880,(R Z7562 u116 116),Z3880,Z3880⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29389 ok29389)
